"""Direct sequential versus prechecked branch fill on the same three configurations.

Run: lake env python tools/bench_package_b_branch_precheck.py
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
from bench_package_b_branch_fill import cases, WARM, WARM_INSTANCE, check_result as check_sequential
from check_package_b_branch_fill import require
from package_b_local import ROOT, check_with_a, digest, reference, revision, save_json, tsv
from tree_budget_fast import Instance, solve

MODES = ('sequential','precheck')


def check_result(name, mode, r):
    require(mode in MODES,'unknown mode')
    if mode == 'sequential':
        check_sequential(name,'hybrid-fill-branches',r)
        require('capacity_precheck' not in r['branch_fill'],'sequential mode changed')
        return
    d = r['branch_fill']
    success = name == 'control_3_5'
    leaves = [3,5] if success else [6,4] if name == 'shortfall_6_4' else [4,6]
    require(r['status'] == 'feasible' and r['path'] == ('branch_fill' if success else 'ordered'), 'incorrect result')
    require(d['leaves'] == leaves,'incorrect pair')
    expected = {3:(4,4),5:(4,4)} if success else {4:(5,6),6:(4,4)}
    require(len(d['capacity_precheck']) == 2 and
            {c['leaf']:(c['capacity'],c['demand']) for c in d['capacity_precheck']} == expected,'incorrect capacities')
    require(d['shortfall_leaves'] == ([] if success else [4]),'wrong deficit leaf')
    require(d['pattern_splits'] == 0,'these targets require zero completion splits')
    if success:
        check_sequential(name,'hybrid-fill-branches',r)
        require(d['construction_calls'] == 2 and r['patterns'] == 4,'successful construction missing')
    else:
        require(d['reason'] == 'capacity_shortfall' and d['steps'] == [] and d['construction_calls'] == 0,
                'precheck must fail before constructing completion patterns')


def worker(args):
    warm_details = None
    for i,line in enumerate(sys.stdin):
        x = line.rstrip('\r\n');raw = reference.read_instance(x)
        require(raw is not None and i < 2,'expected warmup then one target')
        require(i != 0 or x == WARM,'incorrect common warmup')
        I = Instance.read(dict(root=raw.r,parents=raw.ps,H=raw.hs,m=raw.m,
            s=[str(Fraction(a,b)) for a,b in zip(raw.f.nums,raw.f.dens)],T=str(Fraction(raw.f.b,raw.f.q))))
        r = solve(I,'hybrid-fill-branches',5 if i == 0 else 2,200000,
                  fill_leaves=(4,6) if i == 0 else tuple(args.leaves),branch_fill_precheck=args.worker == 'precheck')
        if i == 0:
            check_result('warmup',args.worker,r);warm_details = r['branch_fill']
        print(r['status'],r['path'],r.get('y','-'),sep='\t',flush=True)
        if i == 1:
            save_json(args.details,dict(branch_fill=r.get('branch_fill'),patterns=r.get('patterns'),
                                       warmup_branch_fill=warm_details))


def summarize(selected,rows):
    index = {(r['case'],r['mode'],r['rep']):r for r in rows}
    wanted = {(c['name'],m,i) for c in selected for m in MODES for i in range(5)}
    require(len(rows) == len(wanted) and set(index) == wanted,'missing/duplicate/unexpected trial')
    table = {}
    for c in selected:
        name = c['name'];by = {m:[index[name,m,i] for i in range(5)] for m in MODES}
        complete = all(r['status'] == 'feasible' and r['phase'] == 'query' and r['exit_code'] == 0
                       for rr in by.values() for r in rr)
        entry = dict(complete=complete,statuses={m:dict(Counter(r['status'] for r in rr)) for m,rr in by.items()},
                     paths={m:dict(Counter(r.get('path','unknown') for r in rr)) for m,rr in by.items()})
        if complete:
            for m,rr in by.items():
                for r in rr:
                    require(r['warmup_path'] == 'ordered','ordered warmup required')
                    check_result(name,m,dict(r,**r['details']))
                    check_result('warmup',m,dict(status='feasible',path='ordered',
                        branch_fill=r['details']['warmup_branch_fill']))
            ds = [(b['wall_ns']-a['wall_ns'])/1e6 for a,b in zip(by['sequential'],by['precheck'])]
            entry.update(median_ms={m:median(r['wall_ns'] for r in rr)/1e6 for m,rr in by.items()},
                         paired_delta_ms=median(ds),delta_range_ms=[min(ds),max(ds)],per_round_delta_ms=ds)
        table[name] = entry
    return table


async def run():
    import numpy
    import scipy
    selected = cases()
    base = ROOT/'verification/runs/package-b-branch-precheck';base.mkdir(parents=True,exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix='run-',dir=base));print('Run directory:',out,flush=True)
    verifier = ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name == 'nt' else 'bWireVerify')
    env = os.environ.copy();env.update(OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
    targets = tsv((c['name'],c['I'].wire(),','.join(map(str,c['leaves']))) for c in selected)
    require(digest(targets) == '79c40dbf2764cd89834652044fa65e8544d5b0a04036876f0f9f8daa986e6fa8','target configurations changed')
    (out/'targets.tsv').write_bytes(targets)
    settings = dict(source_revision=revision(),source_sha256={n:digest((ROOT/'tools'/n).read_bytes()) for n in (
        'tree_budget_fast.py','tree_budget_branch_fill.py','tree_budget_leaf_fill.py','tree_budget_leaf_merge.py',
        'bench_package_b_branch_precheck.py','bench_package_b_branch_fill.py','bench_package_b_native.py',
        'check_package_b_branch_fill.py','check_package_b_fill_auto.py','package_b_local.py')},
        targets_sha256=digest(targets),warmup_x_sha256=digest(WARM.encode()),verifier_sha256=digest(verifier.read_bytes()),
        python=sys.version,platform=platform.platform(),numpy=numpy.__version__,scipy=scipy.__version__,
        reps=5,wall=4,milp_seconds=2,max_vars=200000,
        threads={k:env[k] for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS')})
    save_json(out/'settings.json',settings)

    def accept(tag,pairs):
        require(bool(pairs),'empty certificate corpus')
        path = out/f'{tag}-verify.tsv';path.write_bytes(tsv((1,x,y) for x,y in sorted(pairs)))
        receipt = check_with_a([str(verifier)],path,len(pairs),0,out/f'{tag}-a.log')
        return dict(distinct=len(pairs),sha256=digest(path.read_bytes()),receipt=receipt)

    smoke = [];smoke_pairs = set()
    for c in selected+[dict(name='warmup',I=WARM_INSTANCE,leaves=(4,6))]:
        I = c['I'];input_path = out/(c['name']+'.json')
        save_json(input_path,dict(root=I.tree.root,parents=I.tree.parent,H=I.H,s=[str(s) for s in I.s],m=I.m,T=str(I.T)))
        for mode in MODES:
            command = [sys.executable,str(ROOT/'tools/tree_budget_fast.py'),str(input_path),
                       '--method','hybrid-fill-branches','--fill-leaves',*(str(v) for v in c['leaves']),'--seconds','2']
            if mode == 'precheck':command.append('--branch-fill-precheck')
            p = subprocess.run(command,cwd=ROOT,env=env,capture_output=True,timeout=60)
            tag = c['name']+'-'+mode
            (out/f'smoke-{tag}.stdout').write_bytes(p.stdout);(out/f'smoke-{tag}.stderr').write_bytes(p.stderr)
            require(p.returncode == 0,f'CLI smoke failed: {tag}, exit {p.returncode}')
            r = json.loads(p.stdout);check_result(c['name'],mode,r)
            require(r['x'] == I.wire() and bench.valid_witness(r['x'],r['y']),'invalid original certificate')
            smoke_pairs.add((r['x'],r['y']))
            smoke.append(dict(case=c['name'],mode=mode,path=r['path'],branch_fill=r['branch_fill']))
            print('SMOKE',c['name'],mode,r['path'],r['branch_fill'],flush=True)
    gate = accept('smoke',smoke_pairs)
    save_json(out/'smoke.json',dict(result='complete',records=smoke,package_a=gate))
    rows = [];pairs = set();warm_pairs = set()
    with (out/'trials.jsonl').open('w') as stream:
        for rep in range(5):
            for ci,c in enumerate(selected):
                for j in range(2):
                    mode = MODES[(rep+ci+j)%2];stem = f'{rep}-{ci}-{mode}';details = out/(stem+'.json')
                    command = [sys.executable,str(Path(__file__).resolve()),'--worker',mode,
                               '--leaves',*(str(v) for v in c['leaves']),'--details',str(details)]
                    r,y = await bench.trial(command,c['I'].wire(),4,out/(stem+'.log'),env,warm=WARM,expected_warm_path='ordered')
                    if 'warmup_y' in r:
                        wy = r.pop('warmup_y');warm_pairs.add((WARM,wy));r['warmup_y_sha256'] = digest(wy.encode())
                    r.update(case=c['name'],mode=mode,rep=rep,order=j,leaves=c['leaves'],x_sha256=digest(c['I'].wire().encode()))
                    if r['status'] == 'feasible':
                        require(bench.valid_witness(c['I'].wire(),y),'invalid target certificate')
                        pairs.add((c['I'].wire(),y));r.update(y_sha256=digest(y.encode()),details=json.loads(details.read_text()))
                    rows.append(r);stream.write(json.dumps(r)+'\n');stream.flush()
                    print(rep+1,c['name'],mode,r['status'],r.get('path'),flush=True)
    receipts = dict(smoke=gate,target=accept('target',pairs),warmup=accept('warmup',warm_pairs))
    table = summarize(selected,rows);complete = all(t['complete'] for t in table.values())
    settings.update(result='complete' if complete else 'incomplete',cases=table,trials=len(rows),
        statuses=dict(Counter(r['status'] for r in rows)),package_a=receipts,distinct_union=len(smoke_pairs|pairs|warm_pairs))
    save_json(out/'summary.json',settings);print(json.dumps(table,indent=2),flush=True)
    print(settings['result'],out/'summary.json',flush=True)
    return int(not complete)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--worker',choices=MODES)
    parser.add_argument('--leaves',type=int,nargs=2)
    parser.add_argument('--details',type=Path)
    args = parser.parse_args()
    if args.worker:
        require(args.leaves is not None and args.details is not None,'worker requires pair and details')
        worker(args)
    else:
        raise SystemExit(asyncio.run(run()))
