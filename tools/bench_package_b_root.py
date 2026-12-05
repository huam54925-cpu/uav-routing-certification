"""Five paired rounds: whole-tree auto fill, root ordered, root plain.

Run: lake env python tools/bench_package_b_root.py
Raw evidence stays in ignored verification/runs/package-b-root-timing/.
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
from unittest.mock import patch

import bench_package_b_native as bench
from bench_package_b_branch_fill import WARM
from check_package_b_branch_fill import shortfall_control, require
from check_package_b_fill_auto import two_branch_control
from package_b_local import ROOT, check_with_a, digest, reference, revision, save_json, tsv
import tree_budget_fast as fast

MODES = ('A', 'B', 'C')


def cases():
    return [dict(name='two_branch_control', I=two_branch_control()),
            dict(name='shortfall_control', I=shortfall_control())]


def solve_mode(I, mode, seconds=2):
    require(mode in MODES, 'unknown mode')
    return fast.solve(I, 'hybrid-fill-auto' if mode == 'A' else 'hybrid-root',
                      seconds=seconds, max_vars=200000,
                      root_fallback='plain' if mode == 'C' else 'ordered')


def check_result(name, mode, r):
    require(r['status'] == 'feasible', 'target must be feasible')
    if mode == 'A':
        require(r['path'] == 'ordered' and 'root_split' not in r, 'whole-tree ordered required')
        return
    require(mode in ('B', 'C'), 'unknown mode')
    d = r['root_split']; branches = d['branches']
    fallback = 'ordered' if mode == 'B' else 'plain'
    require(d['fallback'] == fallback and r['path'] == 'root_split', 'wrong root fallback')
    require(r['patterns'] == 4, 'four global patterns required')
    if name == 'two_branch_control':
        require(d['milp_calls'] == d['fallback_calls'] == 0 and not d['milp_models'], 'unexpected MILP')
        require([b['path'] for b in branches] == ['leaf_fill', 'leaf_fill'], 'both branches must fill')
        require([b['fill_attempts'][0]['original_leaf'] for b in branches] == [3, 5], 'wrong fill leaves')
    else:
        require(name == 'shortfall_control', 'unknown target')
        require(d['milp_calls'] == d['fallback_calls'] == len(d['milp_models']) == 1, 'one local MILP required')
        require(d['milp_models'][0]['variables'] == 8 and d['milp_models'][0]['backend_called'], 'wrong local model')
        require([b['path'] for b in branches] == [fallback, 'leaf_fill'], 'wrong branch paths')
        a = branches[0]['fill_attempts'][0]
        require((a['original_leaf'], a['capacity'], a['demand'], a['reason']) ==
                (4, 5, 6, 'capacity_shortfall'), 'wrong shortfall')
        require(branches[1]['fill_attempts'][0]['original_leaf'] == 6, 'other branch must fill leaf 6')


def probe(I, mode):
    """Untimed: capture the modeling flag and actual SciPy input independently."""
    models = []; backends = []
    model = fast.solve_milp; backend = fast.milp

    def modeling(local, weights, ordered, seconds, max_vars, **kw):
        models.append(dict(ordered=ordered, vertices=local.tree.n, routes=local.m))
        return model(local, weights, ordered, seconds, max_vars, **kw)

    def scipy(c, **kw):
        backends.append(dict(variables=len(c), matrix_columns=kw['constraints'].A.shape[1],
                             constraints=kw['constraints'].A.shape[0], bounds=len(kw['bounds'].lb),
                             seconds=kw['options']['time_limit']))
        return backend(c, **kw)

    with patch.object(fast, 'solve_milp', side_effect=modeling), patch.object(fast, 'milp', side_effect=scipy):
        r = solve_mode(I, mode)
    require(all(m['ordered'] is (mode != 'C') for m in models), 'wrong actual modeling flag')
    require(len(models) == len(backends), 'model/backend count mismatch')
    return r, dict(models=models, backends=backends)


def worker(args):
    warm_result = None
    for i, line in enumerate(sys.stdin):
        x = line.rstrip('\r\n'); raw = reference.read_instance(x)
        require(raw is not None and i < 2, 'expected warmup then one target')
        I = fast.Instance.read(dict(root=raw.r, parents=raw.ps, H=raw.hs, m=raw.m,
            s=[str(Fraction(a, b)) for a, b in zip(raw.f.nums, raw.f.dens)], T=str(Fraction(raw.f.b, raw.f.q))))
        if i == 0:
            require(x == WARM, 'incorrect common warmup')
            r = solve_mode(I, args.worker, seconds=5)
            check_result('shortfall_control', args.worker, r)
            warm_result = r
        else:
            r = solve_mode(I, args.worker)
        # export() already encoded and exactly reread the certificate before this reply.
        print(r['status'], r['path'], r.get('y', '-'), sep='\t', flush=True)
        if i == 1:
            save_json(args.details, dict(r, warmup_result=warm_result))  # Outside measured interval.


def summarize(rows):
    index = {(r['case'], r['mode'], r['rep']): r for r in rows}
    wanted = {(c['name'], m, i) for c in cases() for m in MODES for i in range(5)}
    require(len(rows) == len(wanted) and set(index) == wanted, 'missing/duplicate/unexpected trial')
    table = {}
    for c in cases():
        name = c['name']; by = {m: [index[name, m, i] for i in range(5)] for m in MODES}
        complete = all(r['status'] == 'feasible' and r['phase'] == 'query' and r['exit_code'] == 0
                       for rr in by.values() for r in rr)
        entry = dict(complete=complete, statuses={m: dict(Counter(r['status'] for r in rr)) for m, rr in by.items()})
        if complete:
            for mode, rr in by.items():
                for r in rr:
                    require(r['warmup_path'] == ('ordered' if mode == 'A' else 'root_split'), 'wrong warmup path')
                    check_result(name, mode, r['details'])
                    check_result('shortfall_control', mode, r['details']['warmup_result'])
            entry['median_ms'] = {m: median(r['wall_ns'] for r in rr)/1e6 for m, rr in by.items()}
            entry['comparisons'] = {}
            for a, b in (('A', 'B'), ('B', 'C')):
                ds = [(index[name, b, i]['wall_ns']-index[name, a, i]['wall_ns'])/1e6 for i in range(5)]
                entry['comparisons'][b+'_minus_'+a] = dict(per_round_delta_ms=ds, median_delta_ms=median(ds))
        table[name] = entry
    return table


async def run():
    import numpy
    import scipy
    base = ROOT/'verification/runs/package-b-root-timing'; base.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix='run-', dir=base)); print('Run directory:', out, flush=True)
    verifier = ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name == 'nt' else 'bWireVerify')
    env = os.environ.copy(); env.update(OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
    selected = cases(); targets = tsv((c['name'], c['I'].wire()) for c in selected)
    require(digest(targets) == '712d2cf90b2ec58f5817597d6b6332121be9c4d82b5f4c352833f466d31ef0ee',
            'frozen target instances changed')
    (out/'targets.tsv').write_bytes(targets)
    settings = dict(source_revision=revision(), source_sha256={n: digest((ROOT/'tools'/n).read_bytes()) for n in (
        'tree_budget_fast.py', 'tree_budget_root.py', 'tree_budget_leaf_fill.py', 'tree_budget_leaf_merge.py',
        'bench_package_b_root.py', 'bench_package_b_native.py', 'bench_package_b_branch_fill.py',
        'check_package_b_branch_fill.py', 'check_package_b_fill_auto.py', 'package_b_local.py')},
        targets_sha256=digest(targets), warmup_x_sha256=digest(WARM.encode()), verifier_sha256=digest(verifier.read_bytes()),
        python=sys.version, platform=platform.platform(), processor=platform.processor(),
        numpy=numpy.__version__, scipy=scipy.__version__, reps=5, wall=4, milp_seconds=2, max_vars=200000,
        warmup_policy='same entry, common doubled-fee shortfall instance', warmup_wall=60, warmup_milp_seconds=5,
        threads={k: env[k] for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS')})
    save_json(out/'settings.json', settings)

    def accept(tag, pairs):
        require(bool(pairs), 'empty certificate corpus')
        path = out/f'{tag}-verify.tsv'; path.write_bytes(tsv((1, x, y) for x, y in sorted(pairs)))
        receipt = check_with_a([str(verifier)], path, len(pairs), 0, out/f'{tag}-a.log')
        return dict(distinct=len(pairs), sha256=digest(path.read_bytes()), receipt=receipt)

    smoke = []; smoke_pairs = set()
    for c in selected:
        I = c['I']; input_path = out/(c['name']+'.json')
        save_json(input_path, dict(root=I.tree.root, parents=I.tree.parent, H=I.H,
                                  s=[str(s) for s in I.s], m=I.m, T=str(I.T)))
        for mode in MODES:
            r, actual = probe(I, mode); check_result(c['name'], mode, r)
            expected = 1 if mode == 'A' or c['name'] == 'shortfall_control' else 0
            require(len(actual['backends']) == expected, 'unexpected actual backend count')
            for b in actual['backends']:
                require(b['variables'] == b['matrix_columns'] == b['bounds'] ==
                        (I.m*(I.tree.n-1) if mode == 'A' else 8), 'actual backend size mismatch')
            require(r['x'] == I.wire() and bench.valid_witness(r['x'], r['y']), 'invalid original certificate')
            smoke_pairs.add((r['x'], r['y']))
            command = [sys.executable, str(ROOT/'tools/tree_budget_fast.py'), str(input_path),
                '--method', 'hybrid-fill-auto' if mode == 'A' else 'hybrid-root', '--seconds', '2', '--max-vars', '200000']
            if mode == 'C': command += ['--root-fallback', 'plain']
            p = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, timeout=60)
            tag = c['name']+'-'+mode
            (out/f'smoke-{tag}.stdout').write_bytes(p.stdout); (out/f'smoke-{tag}.stderr').write_bytes(p.stderr)
            require(p.returncode == 0, 'CLI smoke failed: '+tag)
            cli = json.loads(p.stdout); check_result(c['name'], mode, cli)
            require(cli['x'] == I.wire() and bench.valid_witness(cli['x'], cli['y']), 'invalid CLI original certificate')
            smoke_pairs.add((cli['x'], cli['y']))
            smoke.append(dict(case=c['name'], mode=mode, result=r, actual=actual))
            print('PROBE', tag, actual, flush=True)
    smoke_a = accept('smoke', smoke_pairs)
    save_json(out/'smoke.json', dict(records=smoke, package_a=smoke_a))

    rows = []; pairs = set(); warm_pairs = set()
    with (out/'trials.jsonl').open('w', encoding='utf-8') as stream:
        for rep in range(5):
            for ci, c in enumerate(selected):
                for j in range(3):
                    mode = MODES[(rep+ci+j) % 3]; stem = f'{rep}-{ci}-{mode}'; details = out/(stem+'.json')
                    command = [sys.executable, str(Path(__file__).resolve()), '--worker', mode, '--details', str(details)]
                    r, y = await bench.trial(command, c['I'].wire(), 4, out/(stem+'.log'), env,
                                            warm=WARM, expected_warm_path='ordered' if mode == 'A' else 'root_split')
                    if 'warmup_y' in r:
                        wy = r.pop('warmup_y'); warm_pairs.add((WARM, wy)); r['warmup_y_sha256'] = digest(wy.encode())
                    r.update(case=c['name'], mode=mode, rep=rep, order=j, x=c['I'].wire(), y=y)
                    if details.exists(): r['details'] = json.loads(details.read_text(encoding='utf-8'))
                    if r['status'] == 'feasible':
                        pairs.add((c['I'].wire(), y))
                        if not bench.valid_witness(c['I'].wire(), y): r['status'] = 'python_rejected'
                    rows.append(r); stream.write(json.dumps(r)+'\n'); stream.flush()
                    print(rep+1, c['name'], mode, r['status'], r.get('path'), flush=True)
    receipts = dict(smoke=smoke_a, target=accept('target', pairs), warmup=accept('warmup', warm_pairs),
                    union=accept('union', smoke_pairs | pairs | warm_pairs))
    table = summarize(rows); complete = all(t['complete'] for t in table.values())
    settings.update(result='complete' if complete else 'incomplete', cases=table, trials=len(rows),
                    statuses=dict(Counter(r['status'] for r in rows)), package_a=receipts)
    save_json(out/'summary.json', settings); print(json.dumps(table, indent=2), flush=True)
    print(settings['result'], out/'summary.json', flush=True)
    return int(not complete)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--worker', choices=MODES)
    parser.add_argument('--details', type=Path)
    args = parser.parse_args()
    if args.worker:
        require(args.details is not None, 'worker requires details')
        worker(args)
    else:
        raise SystemExit(asyncio.run(run()))
