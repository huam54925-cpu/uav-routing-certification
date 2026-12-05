"""Six fixed MILP-fallback inputs, using the existing leaf-merge worker unchanged."""
from __future__ import annotations

import argparse
import asyncio
from collections import Counter
from dataclasses import replace
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
import tempfile

import bench_package_b_leaf_merge as previous
import bench_package_b_native as bench
from bench_package_b_retry import WARM
from package_b_local import ROOT, check_with_a, digest, revision, save_json, tsv
from tree_budget_fast import Instance, balanced_groups, export, sibling_leaf_order
from tree_budget_leaf_merge import merge_leaves

METHODS = ('original', 'merged')
REPS = 5
TARGET_SHA256 = 'c4c9f72189602b382e14800056a13bc1fa8a7fe2fd1193bb985a6d635c525e31'


def fixed_cases():
    for k in (1, 4):
        for d in (4, 16, 64):
            I = Instance.read(dict(root=0, parents=[0, 0] + [1]*(d+2),
                H=[0, 2*k, 4*k, k] + [2*k]*d, s=[0, 0, 1, 2] + [3]*d,
                m=2*k, T=3*d+3))
            leaves = tuple(range(4, d+4))
            witness = [((0, 1, 3, 0, *([1]*d)), k), ((0, 1, 1, 1, *([1]*d)), k)]
            merge = merge_leaves(I, leaves)
            for J in (I, merge.compressed):
                weights = [J.tree.linear_weight(J.s, v) for v in range(J.tree.n)]
                order = sibling_leaf_order(J, weights)
                if (balanced_groups(J, weights) is not None
                        or balanced_groups(replace(J, order=order), weights) is not None):
                    raise ValueError('fixed family must fail both grouping orders')
            known = export(I, witness, 'constructed')
            yield dict(name=f'k{k}_d{d}', I=I, leaves=leaves, k=k, d=d, known=known,
                       variables=dict(original=2*k*(d+3), merged=8*k))


def verify_smoke(path, verifier, cases):
    report = json.loads(path.read_text())
    if (report['result'] != 'complete'
            or report['verifier_sha256'] != digest(verifier.read_bytes())
            or report['corpus_sha256'] != digest((path.parent/'verify.tsv').read_bytes())
            or (path.parent/'native-a.log').read_text().strip() != report['package_a']
            or '0 rejected)' not in report['package_a']):
        raise ValueError('missing successful native smoke receipt')
    for name, fingerprint in report['source_sha256'].items():
        if digest((ROOT/'tools'/name).read_bytes()) != fingerprint:
            raise ValueError('smoke source changed')
    for method in METHODS:
        result = report['results'][method]
        if (result['status'], result['path'], result['x']) != (
                'feasible', 'ordered', cases[0]['I'].wire()):
            raise ValueError('both smoke queries must solve the original k1,d4 input via ordered')
    return report


def create_smoke(base, verifier):
    out = Path(tempfile.mkdtemp(prefix='smoke-',dir=base))
    data = dict(root=0,parents=[0,0,1,1,1,1,1,1],H=[0,2,4,1,2,2,2,2],
                s=[0,0,1,2,3,3,3,3],m=2,T=15)
    path=out/'k1-d4.json';save_json(path,data)
    results,pairs={},set()
    for variant,script,extra in [('original','tree_budget_fast.py',[]),
            ('merged','tree_budget_leaf_merge.py',['--leaves','4','5','6','7'])]:
        cmd=[sys.executable,str(ROOT/'tools'/script),str(path),*extra,
             '--method','hybrid-retry','--seconds','2']
        with (out/(variant+'.stdout.json')).open('w') as stdout, (out/(variant+'.stderr.log')).open('w') as stderr:
            subprocess.run(cmd,cwd=ROOT,stdout=stdout,stderr=stderr,check=True,timeout=60)
        r=json.loads((out/(variant+'.stdout.json')).read_text())
        if (r['status'],r['path'])!=('feasible','ordered') or r['x']!=Instance.read(data).wire():
            raise ValueError('smoke must return feasible/ordered for the original instance')
        results[variant]=r;pairs.add((r['x'],r['y']))
    wires=out/'verify.tsv';wires.write_bytes(tsv((1,x,y) for x,y in sorted(pairs)))
    receipt=check_with_a([str(verifier)],wires,len(pairs),0,out/'native-a.log')
    save_json(out/'summary.json',dict(result='complete',source_revision=revision(),results=results,
        package_a=receipt,corpus_sha256=digest(wires.read_bytes()),verifier_sha256=digest(verifier.read_bytes()),
        source_sha256={n:digest((ROOT/'tools'/n).read_bytes()) for n in
                       ('tree_budget_fast.py','tree_budget_leaf_merge.py')}))
    return out/'summary.json'


def summarize(cases, rows):
    index = {(r['case'], r['variant'], r['rep']): r for r in rows}
    expected = {(c['name'], v, i) for c in cases for v in METHODS for i in range(REPS)}
    if len(rows) != len(expected) or set(index) != expected:
        raise ValueError('missing, duplicate or unexpected trial')
    table = {}
    for c in cases:
        by = {v: [index[c['name'], v, i] for i in range(REPS)] for v in METHODS}
        entry = dict(variables=c['variables'], statuses={v: dict(Counter(r['status'] for r in rr))
                     for v, rr in by.items()}, paths={v: dict(Counter(r.get('path','unknown') for r in rr))
                     for v, rr in by.items()})
        complete = all(r['status'] == 'feasible' and r.get('path') == 'ordered'
                       and r['exit_code'] == 0 and r['phase'] == 'query'
                       for rr in by.values() for r in rr)
        entry['complete'] = complete
        if complete:
            a, b = (by[v] for v in METHODS)
            ds = [(y['wall_ns']-x['wall_ns'])/1e6 for x, y in zip(a, b)]
            entry.update(original_ms=median(r['wall_ns'] for r in a)/1e6,
                merged_ms=median(r['wall_ns'] for r in b)/1e6, delta_ms=median(ds),
                delta_range_ms=[min(ds),max(ds)],
                paired_ratio=median(x['wall_ns']/y['wall_ns'] for x, y in zip(a,b)),
                merged_stages_ms={k:median(r['stages'][k] for r in b)/1e6 for k in
                    ('compress_ns','solve_ns','restore_ns','export_ns')})
        table[c['name']] = entry
    return table


async def run(args):
    import numpy
    import scipy
    cases = list(fixed_cases())
    verifier = ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name == 'nt' else 'bWireVerify')
    gate = previous.require_acceptance(args.acceptance, verifier)
    base = ROOT/'verification/runs/package-b-merge-fallback'
    base.mkdir(parents=True, exist_ok=True)
    if args.smoke is None:
        args.smoke = create_smoke(base,verifier)
    smoke = verify_smoke(args.smoke, verifier, cases)
    if args.smoke_only:
        print('Smoke passed:',args.smoke,flush=True)
        return 0
    out = Path(tempfile.mkdtemp(prefix='bench-', dir=base));print('Run directory:',out,flush=True)
    targets = tsv((c['name'],c['I'].wire(),','.join(map(str,c['leaves']))) for c in cases)
    if digest(targets) != TARGET_SHA256:
        raise ValueError('fixed input family differs from the pre-timing freeze')
    (out/'targets.tsv').write_bytes(targets)
    print('Frozen target SHA256:', digest(targets), flush=True)
    sources = dict(gate['source_sha256'])
    for name in ('bench_package_b_merge_fallback.py','bench_package_b_leaf_merge.py',
                 'bench_package_b_native.py','bench_package_b_retry.py'):
        sources[name] = digest((ROOT/'tools'/name).read_bytes())
    env = os.environ.copy();env.update(OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
    settings = dict(source_revision=revision(),source_sha256=sources,
        acceptance=str(args.acceptance.resolve()),smoke=str(args.smoke.resolve()),
        smoke_corpus_sha256=smoke['corpus_sha256'],targets_sha256=digest(targets),
        verifier_sha256=digest(verifier.read_bytes()),python=sys.version,platform=platform.platform(),
        numpy=numpy.__version__,scipy=scipy.__version__,method='hybrid-retry',reps=REPS,
        wall=4,milp_seconds=2,max_vars=200000,warmup=dict(path='ordered',wall=60,milp_seconds=5),
        threads={k:env[k] for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS')})
    save_json(out/'settings.json',settings)
    known = {(c['known']['x'],c['known']['y']) for c in cases}
    path = out/'known-verify.tsv';path.write_bytes(tsv((1,x,y) for x,y in sorted(known)))
    receipts = dict(known=check_with_a([str(verifier)],path,len(known),0,out/'known-a.log'))
    rows, pairs, warm_pairs = [], set(), set()
    with (out/'trials.jsonl').open('w') as log:
        for rep in range(REPS):
            for ci,c in enumerate(cases):
                for j in range(2):
                    variant = METHODS[(rep+ci+j)%2]
                    stats = out/f'{rep}-{ci}-{variant}.json'
                    command = [sys.executable,str(ROOT/'tools/bench_package_b_leaf_merge.py'),
                               '--worker',variant,'--stats',str(stats),'--leaves',*map(str,c['leaves'])]
                    r,y = await bench.trial(command,c['I'].wire(),4,out/f'{rep}-{ci}-{variant}.log',env,
                                             warm=WARM,expected_warm_path='ordered')
                    if 'warmup_y' in r:
                        wy=r.pop('warmup_y');warm_pairs.add((WARM,wy));r['warmup_y_sha256']=digest(wy.encode())
                    r.update(case=c['name'],variant=variant,rep=rep,
                             variables=c['variables'][variant],x_sha256=digest(c['I'].wire().encode()))
                    if r['status']=='feasible':
                        if not bench.valid_witness(c['I'].wire(),y):
                            raise ValueError('original-instance witness rejected')
                        pairs.add((c['I'].wire(),y));r['y_sha256']=digest(y.encode())
                        r['stages']=json.loads(stats.read_text())
                    rows.append(r);log.write(json.dumps(r)+'\n');log.flush()
                    print(rep+1,c['name'],variant,r['status'],r.get('path'),flush=True)
    for tag,ps in [('target',pairs),('warmup',warm_pairs)]:
        path=out/f'{tag}-verify.tsv';path.write_bytes(tsv((1,x,y) for x,y in sorted(ps)))
        receipts[tag]=check_with_a([str(verifier)],path,len(ps),0,out/f'{tag}-a.log')
    table = summarize(cases,rows)
    errors = [r for r in rows if r['status'] not in ({'feasible'} | bench.LIMITS)
              or (r['status']=='feasible' and (r['path']!='ordered' or r['exit_code']!=0))]
    result = 'failed' if errors else ('complete' if all(c['complete'] for c in table.values()) else 'complete_with_limits')
    settings.update(result=result,trials=len(rows),errors=len(errors),cases=table,
        statuses=dict(Counter(r['status'] for r in rows)),known_distinct=len(known),
        target_distinct=len(pairs),warmup_distinct=len(warm_pairs),package_a=receipts)
    save_json(out/'summary.json',settings);print(result,out/'summary.json',flush=True)
    return int(bool(errors))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--acceptance',type=Path,required=True)
    ap.add_argument('--smoke',type=Path,help='reuse a verified smoke summary; otherwise run the two CLIs first')
    ap.add_argument('--smoke-only',action='store_true')
    return asyncio.run(run(ap.parse_args()))


if __name__ == '__main__':
    raise SystemExit(main())
