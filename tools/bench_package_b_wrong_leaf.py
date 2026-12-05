"""One frozen wrong-first-leaf diagnostic, gated by actual CLI and native A smoke.

Run with: lake env python tools/bench_package_b_wrong_leaf.py
Raw outputs remain under ignored verification/runs/package-b-wrong-leaf/.
"""
from __future__ import annotations

import argparse
import asyncio
from collections import Counter
from fractions import Fraction
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
import tempfile

import bench_package_b_native as bench
from package_b_local import ROOT, check_with_a, digest, reference, revision, save_json, tsv
from tree_budget_fast import Instance, decode_records, solve

METHODS = ('hybrid-retry', 'hybrid-fill-auto', 'hybrid-fill')
TARGET = dict(root=0, parents=[0,0,1,1,1], H=[0,2,4,1,6], s=[0,0,1,2,3], m=2, T=12)
# Two independent failing branches; leaf 2 is eligible for the explicit entrance.
WARM = Instance.read(dict(root=0, parents=[0,0,1,1,0,4,4],
    H=[0,2,4,1,2,4,1], s=[0,0,2,4,0,2,4], m=4, T=6)).wire()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_target(method, result):
    expected = 'leaf_fill' if method == 'hybrid-fill' else 'ordered'
    require(result['status'] == 'feasible' and result['path'] == expected, 'wrong target path')
    detail = result.get('leaf_fill')
    if method == 'hybrid-fill-auto':
        require(detail == dict(leaf=4, demand=6, capacity=5, base_patterns=2,
            reason='capacity_shortfall', attempts=1), 'incorrect automatic attempt')
    elif method == 'hybrid-fill':
        require(detail == dict(leaf=2, demand=4, capacity=4, base_patterns=2,
            reason='filled', result_patterns=2), 'incorrect explicit fill')
    else:
        require(detail is None, 'unexpected fill in baseline')


def worker(args):
    for i, line in enumerate(sys.stdin):
        x = line.rstrip('\r\n')
        raw = reference.read_instance(x)
        require(raw is not None and i < 2, 'expected warmup then one target')
        require(x == (WARM if i == 0 else Instance.read(TARGET).wire()), 'unexpected input')
        I = Instance.read(dict(root=raw.r, parents=raw.ps, H=raw.hs, m=raw.m,
            s=[str(Fraction(a,b)) for a,b in zip(raw.f.nums,raw.f.dens)], T=str(Fraction(raw.f.b,raw.f.q))))
        result = solve(I, args.worker, 5 if i == 0 else 2, 200000,
                       fill_leaf=2 if args.worker == 'hybrid-fill' else None)
        if i == 0:
            require(result['status'] == 'feasible' and result['path'] == 'ordered', 'MILP warmup required')
            if args.worker != 'hybrid-retry':
                expected = dict(leaf=2, reason='reduced_grouping_failed')
                if args.worker == 'hybrid-fill-auto':
                    expected['attempts'] = 1
                require(result.get('leaf_fill') == expected, 'warmup must fail its single fill attempt')
        print(result['status'], result['path'], result.get('y','-'), sep='\t', flush=True)
        if i == 1:
            save_json(args.details, dict(leaf_fill=result.get('leaf_fill'), patterns=result.get('patterns')))


def summarize(rows):
    index = {(r['rep'],r['method']):r for r in rows}
    wanted = {(i,m) for i in range(5) for m in METHODS}
    require(len(rows) == 15 and set(index) == wanted, 'missing, duplicate or unexpected query')
    complete = all(r['status'] == 'feasible' and r['phase'] == 'query' and r['exit_code'] == 0 for r in rows)
    result = dict(complete=complete, statuses=dict(Counter(r['status'] for r in rows)))
    if not complete:
        return result
    for r in rows:
        require(r['warmup_path'] == 'ordered', 'incomplete warmup')
        check_target(r['method'], dict(r, **r['details']))
    rounds = []
    for rep in range(5):
        a,b,c = (index[rep,m]['wall_ns'] for m in METHODS)
        rounds.append(dict(rep=rep+1, retry_ms=a/1e6, auto_ms=b/1e6, explicit_ms=c/1e6,
            auto_minus_retry_ms=(b-a)/1e6, auto_minus_explicit_ms=(b-c)/1e6))
    result['rounds'] = rounds
    result['differences'] = {}
    for key in ('auto_minus_retry_ms','auto_minus_explicit_ms'):
        values = [r[key] for r in rounds]
        result['differences'][key] = dict(median=median(values), minimum=min(values), maximum=max(values))
    return result


async def run(args):
    import numpy
    import scipy
    base = ROOT/'verification/runs/package-b-wrong-leaf'
    base.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix='run-', dir=base))
    print('Run directory:', out, flush=True)
    verifier = ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name == 'nt' else 'bWireVerify')
    I = Instance.read(TARGET)
    env = os.environ.copy()
    env.update(OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
    sources = {name:digest((ROOT/'tools'/name).read_bytes()) for name in (
        'bench_package_b_wrong_leaf.py','bench_package_b_native.py','package_b_local.py',
        'tree_budget_fast.py','tree_budget_leaf_fill.py','tree_budget_leaf_merge.py')}
    settings = dict(source_revision=revision(), source_sha256=sources,
        x_sha256=digest(I.wire().encode()), warmup_x_sha256=digest(WARM.encode()),
        verifier_sha256=digest(verifier.read_bytes()), python=sys.version, platform=platform.platform(),
        numpy=numpy.__version__, scipy=scipy.__version__, reps=5, wall=4, milp_seconds=2, max_vars=200000,
        thread_env={k:env[k] for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS')})
    save_json(out/'settings.json', settings)
    save_json(out/'target.json', TARGET)

    def accept(tag, pairs):
        require(bool(pairs), 'empty acceptance corpus')
        path = out/f'{tag}-verify.tsv'
        path.write_bytes(tsv((1,x,y) for x,y in sorted(pairs)))
        receipt = check_with_a([str(verifier)], path, len(pairs), 0, out/f'{tag}-a.log')
        return dict(distinct=len(pairs), corpus_sha256=digest(path.read_bytes()), receipt=receipt)

    # Execute the existing public CLI, rather than substituting an in-process smoke.
    smoke_pairs = set()
    smoke = []
    for method in METHODS:
        cmd = [sys.executable, str(ROOT/'tools/tree_budget_fast.py'), str(out/'target.json'), '--method', method]
        if method == 'hybrid-fill':
            cmd += ['--fill-leaf','2']
        p = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, timeout=60)
        (out/f'smoke-{method}.stdout').write_bytes(p.stdout)
        (out/f'smoke-{method}.stderr').write_bytes(p.stderr)
        require(p.returncode == 0, f'CLI failed: {method}, exit {p.returncode}')
        r = json.loads(p.stdout)
        check_target(method, r)
        require(r['x'] == I.wire() and bench.valid_witness(r['x'],r['y']), 'invalid original certificate')
        if method == 'hybrid-fill':
            decoded = decode_records(I.tree.n, r['y'])
            require(sorted((a,tuple(row)) for a,row in decoded) ==
                [(1,(0,1,1,1,3)), (1,(0,1,3,0,3))], 'unexpected explicit patterns')
        smoke_pairs.add((r['x'],r['y']))
        smoke.append(dict(method=method, path=r['path'], details=r.get('leaf_fill')))
        print('SMOKE', method, r['path'], r.get('leaf_fill'), flush=True)
    smoke_receipt = accept('smoke',smoke_pairs)
    save_json(out/'smoke.json', dict(result='complete', records=smoke, package_a=smoke_receipt))
    if args.smoke_only:
        return 0

    rows = []
    pairs = set()
    warm_pairs = set()
    with (out/'trials.jsonl').open('w') as stream:
        for rep in range(5):
            for j in range(3):
                method = METHODS[(rep+j)%3]
                details = out/f'{rep}-{method}.json'
                cmd = [sys.executable, str(Path(__file__).resolve()), '--worker',method,'--details',str(details)]
                r,y = await bench.trial(cmd,I.wire(),4,out/f'{rep}-{method}.log',env,
                                        warm=WARM,expected_warm_path='ordered')
                if 'warmup_y' in r:
                    wy = r.pop('warmup_y')
                    warm_pairs.add((WARM,wy))
                    r['warmup_y_sha256'] = digest(wy.encode())
                r.update(rep=rep, method=method, order=j, x_sha256=settings['x_sha256'])
                if r['status'] == 'feasible':
                    require(bench.valid_witness(I.wire(),y), 'invalid target certificate')
                    pairs.add((I.wire(),y))
                    r.update(y_sha256=digest(y.encode()), details=json.loads(details.read_text()))
                rows.append(r)
                stream.write(json.dumps(r)+'\n'); stream.flush()
                print(rep+1,method,r['status'],r.get('path'),flush=True)
    receipts = dict(smoke=smoke_receipt, target=accept('target',pairs), warmup=accept('warmup',warm_pairs))
    table = summarize(rows)
    settings.update(result='complete' if table['complete'] else 'incomplete', table=table, package_a=receipts,
                    distinct_union=len(smoke_pairs|pairs|warm_pairs), trials=len(rows))
    save_json(out/'summary.json',settings)
    print(json.dumps(table,indent=2),flush=True)
    print(settings['result'],out/'summary.json',flush=True)
    return int(not table['complete'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--worker',choices=METHODS)
    parser.add_argument('--details',type=Path)
    parser.add_argument('--smoke-only',action='store_true')
    args = parser.parse_args()
    if args.worker:
        require(args.details is not None, 'worker details path required')
        worker(args)
    else:
        raise SystemExit(asyncio.run(run(args)))
