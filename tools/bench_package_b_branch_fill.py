"""Three frozen branch-fill configurations versus hybrid-retry, five paired rounds.

Run with lake env python tools/bench_package_b_branch_fill.py.
"""
from __future__ import annotations

import argparse
import asyncio
from collections import Counter
from dataclasses import replace
from fractions import Fraction
import json
import os
from pathlib import Path
import platform
from statistics import median
import sys
import tempfile

import bench_package_b_native as bench
from check_package_b_branch_fill import shortfall_control, require
from check_package_b_fill_auto import two_branch_control
from package_b_local import ROOT, check_with_a, digest, reference, revision, save_json, tsv
from tree_budget_fast import Instance, solve

METHODS = ('hybrid-retry','hybrid-fill-branches')
_SHORTFALL = shortfall_control()
WARM_INSTANCE = replace(_SHORTFALL,s=tuple(2*s for s in _SHORTFALL.s),T=2*_SHORTFALL.T)
WARM = WARM_INSTANCE.wire()


def cases():
    return [dict(name='control_3_5',I=two_branch_control(),leaves=(3,5)),
            dict(name='shortfall_4_6',I=shortfall_control(),leaves=(4,6)),
            dict(name='shortfall_6_4',I=shortfall_control(),leaves=(6,4))]


def check_result(name, method, r):
    require(r['status'] == 'feasible','configuration must be feasible')
    d = r.get('branch_fill')
    if method == METHODS[0]:
        require(r['path'] == 'ordered' and d is None,'baseline must use ordered')
        return
    require(method == METHODS[1],'unknown method')
    if name == 'control_3_5':
        expected = [(3,'filled',4,4),(5,'filled',4,4)]
        path,reason,leaves = 'branch_fill','filled',[3,5]
    elif name in ('shortfall_4_6','warmup'):
        expected = [(4,'capacity_shortfall',5,6)]
        path,reason,leaves = 'ordered','capacity_shortfall',[4,6]
    elif name == 'shortfall_6_4':
        expected = [(6,'filled',4,4),(4,'capacity_shortfall',5,6)]
        path,reason,leaves = 'ordered','capacity_shortfall',[6,4]
    else:
        raise ValueError('unknown configuration')
    require(r['path'] == path and d and d['reason'] == reason and d['leaves'] == leaves,'incorrect path or pair')
    require([(s['leaf'],s['reason'],s['capacity'],s['demand']) for s in d['steps']] == expected,
            'incorrect completion/failure stage')


def worker(args):
    warm_detail = None
    for i,line in enumerate(sys.stdin):
        x = line.rstrip('\r\n');raw = reference.read_instance(x)
        require(raw is not None and i < 2,'expected warmup and one target')
        require(i != 0 or x == WARM,'incorrect common warmup')
        I = Instance.read(dict(root=raw.r,parents=raw.ps,H=raw.hs,m=raw.m,
            s=[str(Fraction(a,b)) for a,b in zip(raw.f.nums,raw.f.dens)],T=str(Fraction(raw.f.b,raw.f.q))))
        leaves = (4,6) if i == 0 else tuple(args.leaves)
        r = solve(I,args.worker,5 if i == 0 else 2,200000,
                  fill_leaves=leaves if args.worker == METHODS[1] else None)
        if i == 0:
            check_result('warmup',args.worker,r)
            warm_detail = r.get('branch_fill')
        print(r['status'],r['path'],r.get('y','-'),sep='\t',flush=True)
        if i == 1:
            save_json(args.details,dict(branch_fill=r.get('branch_fill'),patterns=r.get('patterns'),
                                       warmup_branch_fill=warm_detail))


def summarize(selected, rows):
    index = {(r['case'],r['method'],r['rep']):r for r in rows}
    wanted = {(c['name'],m,i) for c in selected for m in METHODS for i in range(5)}
    require(len(rows) == len(wanted) and set(index) == wanted,'missing/duplicate/unexpected query')
    table = {}
    for c in selected:
        name = c['name'];by = {m:[index[name,m,i] for i in range(5)] for m in METHODS}
        complete = all(r['status'] == 'feasible' and r['phase'] == 'query' and r['exit_code'] == 0
                       for rr in by.values() for r in rr)
        entry = dict(complete=complete,statuses={m:dict(Counter(r['status'] for r in rr)) for m,rr in by.items()},
                     paths={m:dict(Counter(r.get('path','unknown') for r in rr)) for m,rr in by.items()})
        if complete:
            for m,rr in by.items():
                for r in rr:
                    require(r['warmup_path'] == 'ordered','ordered warmup missing')
                    check_result(name,m,dict(r,**r['details']))
                    check_result('warmup',m,dict(status='feasible',path=r['warmup_path'],
                                               branch_fill=r['details']['warmup_branch_fill']))
            ds = [(b['wall_ns']-a['wall_ns'])/1e6 for a,b in zip(by[METHODS[0]],by[METHODS[1]])]
            entry.update(median_ms={m:median(r['wall_ns'] for r in rr)/1e6 for m,rr in by.items()},
                paired_delta_ms=median(ds),delta_range_ms=[min(ds),max(ds)],per_round_delta_ms=ds)
        table[name] = entry
    return table


async def run():
    import numpy
    import scipy
    selected = cases()
    base = ROOT/'verification/runs/package-b-branch-fill'
    base.mkdir(parents=True,exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix='timing-',dir=base));print('Run directory:',out,flush=True)
    verifier = ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name == 'nt' else 'bWireVerify')
    env = os.environ.copy();env.update(OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
    targets = tsv((c['name'],c['I'].wire(),','.join(map(str,c['leaves']))) for c in selected)
    require(WARM not in {c['I'].wire() for c in selected},'warmup overlaps a target')
    (out/'targets.tsv').write_bytes(targets)
    settings = dict(source_revision=revision(),source_sha256={n:digest((ROOT/'tools'/n).read_bytes()) for n in (
        'tree_budget_fast.py','tree_budget_branch_fill.py','tree_budget_leaf_fill.py','tree_budget_leaf_merge.py',
        'bench_package_b_branch_fill.py','bench_package_b_native.py','package_b_local.py',
        'check_package_b_branch_fill.py','check_package_b_fill_auto.py')},
        targets_sha256=digest(targets),warmup_x_sha256=digest(WARM.encode()),
        verifier_sha256=digest(verifier.read_bytes()),python=sys.version,platform=platform.platform(),
        numpy=numpy.__version__,scipy=scipy.__version__,reps=5,wall=4,milp_seconds=2,max_vars=200000,
        threads={k:env[k] for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS')})
    save_json(out/'settings.json',settings)

    def accept(tag,pairs):
        require(bool(pairs),'empty acceptance corpus')
        path = out/f'{tag}-verify.tsv';path.write_bytes(tsv((1,x,y) for x,y in sorted(pairs)))
        receipt = check_with_a([str(verifier)],path,len(pairs),0,out/f'{tag}-a.log')
        return dict(distinct=len(pairs),sha256=digest(path.read_bytes()),receipt=receipt)

    # Untimed configuration and warmup gates; fresh timed workers do not inherit this state.
    smoke_pairs = set();smoke = []
    for c in selected+[dict(name='warmup',I=WARM_INSTANCE,leaves=(4,6))]:
        for method in METHODS:
            r = solve(c['I'],method,2,200000,fill_leaves=c['leaves'] if method == METHODS[1] else None)
            check_result(c['name'],method,r)
            require(r['x'] == c['I'].wire() and bench.valid_witness(r['x'],r['y']),'invalid original wire')
            smoke_pairs.add((r['x'],r['y']))
            smoke.append(dict(case=c['name'],method=method,path=r['path'],branch_fill=r.get('branch_fill')))
            print('SMOKE',c['name'],method,r['path'],flush=True)
    gate = accept('smoke',smoke_pairs)
    save_json(out/'smoke.json',dict(result='complete',records=smoke,package_a=gate))
    rows = [];pairs = set();warm_pairs = set()
    with (out/'trials.jsonl').open('w') as stream:
        for rep in range(5):
            for ci,c in enumerate(selected):
                for j in range(2):
                    method = METHODS[(rep+ci+j)%2];stem = f'{rep}-{ci}-{method}'
                    details = out/(stem+'.json')
                    command = [sys.executable,str(Path(__file__).resolve()),'--worker',method,
                        '--leaves',*(str(v) for v in c['leaves']),'--details',str(details)]
                    r,y = await bench.trial(command,c['I'].wire(),4,out/(stem+'.log'),env,
                                           warm=WARM,expected_warm_path='ordered')
                    if 'warmup_y' in r:
                        wy = r.pop('warmup_y');warm_pairs.add((WARM,wy));r['warmup_y_sha256'] = digest(wy.encode())
                    r.update(case=c['name'],method=method,rep=rep,order=j,leaves=c['leaves'],
                             x_sha256=digest(c['I'].wire().encode()))
                    if r['status'] == 'feasible':
                        require(bench.valid_witness(c['I'].wire(),y),'invalid target certificate')
                        pairs.add((c['I'].wire(),y))
                        r.update(y_sha256=digest(y.encode()),details=json.loads(details.read_text()))
                    rows.append(r);stream.write(json.dumps(r)+'\n');stream.flush()
                    print(rep+1,c['name'],method,r['status'],r.get('path'),flush=True)
    receipts = dict(smoke=gate,target=accept('target',pairs),warmup=accept('warmup',warm_pairs))
    table = summarize(selected,rows);complete = all(t['complete'] for t in table.values())
    settings.update(result='complete' if complete else 'incomplete',cases=table,trials=len(rows),
        statuses=dict(Counter(r['status'] for r in rows)),package_a=receipts,
        distinct_union=len(smoke_pairs|pairs|warm_pairs))
    save_json(out/'summary.json',settings)
    print(json.dumps(table,indent=2),flush=True);print(settings['result'],out/'summary.json',flush=True)
    return int(not complete)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--worker',choices=METHODS)
    parser.add_argument('--leaves',type=int,nargs=2)
    parser.add_argument('--details',type=Path)
    args = parser.parse_args()
    if args.worker:
        require(args.leaves is not None and args.details is not None,'worker requires pair and details')
        worker(args)
    else:
        raise SystemExit(asyncio.run(run()))
