"""Three fixed cases, one versus two automatic attempts; native A gates timing.

Run: lake env python tools/bench_package_b_fill_two.py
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
from bench_package_b_retry import FIXTURE, FIXTURE_HASH
from bench_package_b_wrong_leaf import TARGET
from check_package_b_fill_auto import two_branch_control
from package_b_local import ROOT, check_with_a, digest, reference, revision, save_json, tsv
from tree_budget_fast import Instance, orbit, solve

LIMITS = (1, 2)
WARM = two_branch_control(2).wire()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cases():
    require(digest(FIXTURE.read_bytes()) == FIXTURE_HASH, 'frozen fixture changed')
    frozen = [c for c in json.loads(FIXTURE.read_text())['cases'] if c['name'] == 'uneven_deep']
    require(len(frozen) == 1, 'expected one frozen uneven_deep')
    c = frozen[0]
    I = Instance.read(c['data'])
    witness = [(tuple(row),a) for a,row in c['witness']]
    require(c['expected'] and orbit.check_certificate(I.tree,I.H,I.m,I.s,I.T,witness), 'invalid frozen witness')
    return [dict(name='wrong_first_leaf',I=Instance.read(TARGET),data=TARGET),
            dict(name='two_branch_control',I=two_branch_control(),data=dict(root=0,
                 parents=[0,0,0,1,1,2,2],H=[0,2,2,4,1,4,1],s=[0,0,0,1,2,1,2],m=4,T=3)),
            dict(name='uneven_deep',I=I,data=c['data'])]


def check_result(name, limit, result):
    if name == 'wrong_first_leaf':
        expected = [(4,'capacity_shortfall')] + ([(2,'filled')] if limit == 2 else [])
        path = 'leaf_fill' if limit == 2 else 'ordered'
    elif name == 'two_branch_control':
        expected = [(3,'reduced_grouping_failed'),(5,'reduced_grouping_failed')][:limit]
        path = 'ordered'
    elif name == 'uneven_deep':
        expected = [(3,'filled')]
        path = 'leaf_fill'
    else:
        raise ValueError('unexpected case')
    history = result['fill_attempts']
    require(result['status'] == 'feasible' and result['path'] == path, 'unexpected result/path')
    require([(a['leaf'],a['reason']) for a in history] == expected, 'unexpected attempt sequence')
    require(result['leaf_fill'] == dict(history[-1],attempts=len(history)), 'incorrect final summary')
    if name == 'wrong_first_leaf':
        require(history[0]['capacity'] == 5 and history[0]['demand'] == 6, 'wrong first capacity')
        if limit == 2:
            require(history[1]['capacity'] == history[1]['demand'] == 4, 'wrong second capacity')


def worker(args):
    for i,line in enumerate(sys.stdin):
        x = line.rstrip('\r\n')
        raw = reference.read_instance(x)
        require(raw is not None and i < 2, 'expected common warmup then target')
        require(i != 0 or x == WARM, 'incorrect warmup')
        I = Instance.read(dict(root=raw.r,parents=raw.ps,H=raw.hs,m=raw.m,
            s=[str(Fraction(a,b)) for a,b in zip(raw.f.nums,raw.f.dens)],T=str(Fraction(raw.f.b,raw.f.q))))
        r = solve(I,'hybrid-fill-auto',5 if i == 0 else 2,200000,max_fill_attempts=args.worker)
        if i == 0:
            check_result('two_branch_control',args.worker,r)
        print(r['status'],r['path'],r.get('y','-'),sep='\t',flush=True)
        if i == 1:
            save_json(args.details, {k:r.get(k) for k in ('leaf_fill','fill_attempts','patterns')})


def summarize(selected, rows):
    index = {(r['case'],r['limit'],r['rep']):r for r in rows}
    wanted = {(c['name'],n,i) for c in selected for n in LIMITS for i in range(5)}
    require(len(rows) == len(wanted) and set(index) == wanted, 'missing/duplicate/unexpected trial')
    table = {}
    for c in selected:
        name = c['name']
        by = {n:[index[name,n,i] for i in range(5)] for n in LIMITS}
        complete = all(r['status'] == 'feasible' and r['phase'] == 'query' and r['exit_code'] == 0
                       for rr in by.values() for r in rr)
        entry = dict(complete=complete, statuses={n:dict(Counter(r['status'] for r in rr)) for n,rr in by.items()},
            paths={n:dict(Counter(r.get('path','unknown') for r in rr)) for n,rr in by.items()})
        if complete:
            for n,rr in by.items():
                for r in rr:
                    require(r['warmup_path'] == 'ordered', 'MILP warmup missing')
                    check_result(name,n,dict(r,**r['details']))
            ds = [(b['wall_ns']-a['wall_ns'])/1e6 for a,b in zip(by[1],by[2])]
            entry.update(median_ms={n:median(r['wall_ns'] for r in rr)/1e6 for n,rr in by.items()},
                paired_delta_ms=median(ds), delta_range_ms=[min(ds),max(ds)], per_round_delta_ms=ds)
        table[name] = entry
    return table


async def run(args):
    import numpy
    import scipy
    selected = cases()
    base = ROOT/'verification/runs/package-b-fill-two'
    base.mkdir(parents=True,exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix='run-',dir=base))
    print('Run directory:',out,flush=True)
    verifier = ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name == 'nt' else 'bWireVerify')
    env = os.environ.copy()
    env.update(OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
    targets = tsv((c['name'],c['I'].wire()) for c in selected)
    (out/'targets.tsv').write_bytes(targets)
    settings = dict(source_revision=revision(),source_sha256={n:digest((ROOT/'tools'/n).read_bytes()) for n in (
        'tree_budget_fast.py','tree_budget_leaf_fill.py','tree_budget_leaf_merge.py','bench_package_b_fill_two.py',
        'bench_package_b_native.py','package_b_local.py','bench_package_b_retry.py',
        'bench_package_b_wrong_leaf.py','check_package_b_fill_auto.py')},fixture_sha256=FIXTURE_HASH,
        targets_sha256=digest(targets),warmup_x_sha256=digest(WARM.encode()),
        verifier_sha256=digest(verifier.read_bytes()),python=sys.version,platform=platform.platform(),
        numpy=numpy.__version__,scipy=scipy.__version__,reps=5,wall=4,milp_seconds=2,max_vars=200000,
        threads={k:env[k] for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS')})
    save_json(out/'settings.json',settings)

    def accept(tag,pairs):
        require(bool(pairs),'empty certificate corpus')
        path = out/f'{tag}-verify.tsv'
        path.write_bytes(tsv((1,x,y) for x,y in sorted(pairs)))
        receipt = check_with_a([str(verifier)],path,len(pairs),0,out/f'{tag}-a.log')
        return dict(distinct=len(pairs),sha256=digest(path.read_bytes()),receipt=receipt)

    smoke = []; smoke_pairs = set()
    for c in selected:
        input_path = out/(c['name']+'.json')
        save_json(input_path,c['data'])
        for n in LIMITS:
            command = [sys.executable,str(ROOT/'tools/tree_budget_fast.py'),str(input_path),
                       '--method','hybrid-fill-auto','--max-fill-attempts',str(n),'--seconds','2']
            p = subprocess.run(command,cwd=ROOT,env=env,capture_output=True,timeout=60)
            (out/f'smoke-{c["name"]}-{n}.stdout').write_bytes(p.stdout)
            (out/f'smoke-{c["name"]}-{n}.stderr').write_bytes(p.stderr)
            require(p.returncode == 0,f'CLI smoke failed: {c["name"]}/{n}, exit {p.returncode}')
            r = json.loads(p.stdout)
            check_result(c['name'],n,r)
            require(r['x'] == c['I'].wire() and bench.valid_witness(r['x'],r['y']), 'invalid original certificate')
            smoke_pairs.add((r['x'],r['y']))
            smoke.append(dict(case=c['name'],limit=n,path=r['path'],history=r['fill_attempts']))
            print('SMOKE',c['name'],n,r['path'],r['fill_attempts'],flush=True)
    gate = accept('smoke',smoke_pairs)
    save_json(out/'smoke.json',dict(result='complete',records=smoke,package_a=gate))
    if args.smoke_only:
        return 0

    rows = []; pairs = set(); warm_pairs = set()
    with (out/'trials.jsonl').open('w') as stream:
        for rep in range(5):
            for ci,c in enumerate(selected):
                for j in range(2):
                    n = LIMITS[(rep+ci+j)%2]
                    stem = f'{rep}-{ci}-{n}'
                    details = out/(stem+'.json')
                    command = [sys.executable,str(Path(__file__).resolve()),'--worker',str(n),'--details',str(details)]
                    r,y = await bench.trial(command,c['I'].wire(),4,out/(stem+'.log'),env,
                                           warm=WARM,expected_warm_path='ordered')
                    if 'warmup_y' in r:
                        wy = r.pop('warmup_y');warm_pairs.add((WARM,wy))
                        r['warmup_y_sha256'] = digest(wy.encode())
                    r.update(case=c['name'],rep=rep,limit=n,order=j,x_sha256=digest(c['I'].wire().encode()))
                    if r['status'] == 'feasible':
                        require(bench.valid_witness(c['I'].wire(),y),'target certificate invalid')
                        pairs.add((c['I'].wire(),y))
                        r.update(y_sha256=digest(y.encode()),details=json.loads(details.read_text()))
                    rows.append(r);stream.write(json.dumps(r)+'\n');stream.flush()
                    print(rep+1,c['name'],n,r['status'],r.get('path'),flush=True)
    receipts = dict(smoke=gate,target=accept('target',pairs),warmup=accept('warmup',warm_pairs))
    table = summarize(selected,rows)
    complete = all(t['complete'] for t in table.values())
    settings.update(result='complete' if complete else 'incomplete',cases=table,trials=len(rows),
        statuses=dict(Counter(r['status'] for r in rows)),package_a=receipts,
        distinct_union=len(smoke_pairs|pairs|warm_pairs))
    save_json(out/'summary.json',settings)
    print(json.dumps(table,indent=2),flush=True)
    print(settings['result'],out/'summary.json',flush=True)
    return int(not complete)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--worker',type=int,choices=LIMITS)
    parser.add_argument('--details',type=Path)
    parser.add_argument('--smoke-only',action='store_true')
    args = parser.parse_args()
    if args.worker:
        require(args.details is not None,'worker details path required')
        worker(args)
    else:
        raise SystemExit(asyncio.run(run(args)))
