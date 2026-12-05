"""Paired total times for the same solver with/without one-group compression.

Requires a successful native correctness receipt for the current source first.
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
import sys
import tempfile
from time import perf_counter_ns

import bench_package_b_native as bench
from bench_package_b_retry import WARM
from check_package_b_leaf_merge import fixed_cases, source_hashes
from package_b_local import ROOT, check_with_a, digest, reference, revision, save_json, tsv
from tree_budget_fast import Instance, solve
from tree_budget_leaf_merge import solve_merged


def worker(args):
    for i,line in enumerate(sys.stdin):
        x=line.rstrip('\r\n');raw=reference.read_instance(x)
        if raw is None:
            raise ValueError('invalid instance wire')
        I=Instance.read(dict(root=raw.r,parents=raw.ps,H=raw.hs,m=raw.m,
            s=[str(Fraction(a,b)) for a,b in zip(raw.f.nums,raw.f.dens)],T=str(Fraction(raw.f.b,raw.f.q))))
        if i==0:
            if x!=WARM:
                raise ValueError('expected forced-MILP warmup')
            result=solve(I,'hybrid-retry',5,200000)
        elif i==1:
            start=perf_counter_ns()
            if args.worker=='merged':
                result=solve_merged(I,args.leaves,'hybrid-retry',2,200000)
            else:
                result=solve(I,'hybrid-retry',2,200000)
            stats=dict(result.get('merge_stats',{}),internal_total_ns=perf_counter_ns()-start)
        else:
            raise ValueError('only warmup and one target are permitted')
        print(result['status'],result['path'],result.get('y','-'),sep='\t',flush=True)
        if i==1:
            save_json(args.stats,stats)  # after the timed complete reply


def require_acceptance(path,verifier):
    s=json.loads(path.read_text())
    if (s['result']!='complete' or s['small_cases']!=1944 or s['source_sha256']!=source_hashes()
            or s['verifier_sha256']!=digest(verifier.read_bytes())
            or s['corpus_sha256']!=digest((path.parent/'original-verify.tsv').read_bytes())
            or (path.parent/'native-a.log').read_text().strip()!=s['package_a']
            or f"({s['distinct_original_pairs']} accepted, 0 rejected)" not in s['package_a']):
        raise ValueError('current source lacks a complete matching native correctness receipt')
    return s


async def run(args):
    import numpy
    import scipy
    verifier=ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name=='nt' else 'bWireVerify')
    gate=require_acceptance(args.acceptance,verifier)
    base=ROOT/'verification/runs/package-b-merge';base.mkdir(parents=True,exist_ok=True)
    out=Path(tempfile.mkdtemp(prefix='bench-',dir=base));print('Run directory:',out,flush=True)
    cases=list(fixed_cases())
    targets=tsv((name,I.wire(),','.join(map(str,leaves))) for name,I,leaves in cases)
    (out/'targets.tsv').write_bytes(targets)
    settings=dict(source_revision=revision(),source_sha256=dict(source_hashes(),
        **{'bench_package_b_leaf_merge.py':digest(Path(__file__).read_bytes()),
           'bench_package_b_native.py':digest((ROOT/'tools/bench_package_b_native.py').read_bytes())}),
        acceptance=str(args.acceptance.resolve()),acceptance_corpus_sha256=gate['corpus_sha256'],
        targets_sha256=digest(targets),verifier_sha256=digest(verifier.read_bytes()),
        python=sys.version,platform=platform.platform(),numpy=numpy.__version__,scipy=scipy.__version__,
        method='hybrid-retry',reps=5,wall=4,milp_seconds=2,max_vars=200000)
    save_json(out/'settings.json',settings)
    env=os.environ.copy();env.update(OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
    rows=[];pairs=set();warm_pairs=set()
    with (out/'trials.jsonl').open('w') as log:
        for rep in range(5):
            for ci,(name,I,leaves) in enumerate(cases):
                for j in range(2):
                    variant=('original','merged')[(rep+ci+j)%2]
                    stats=out/f'{rep}-{ci}-{variant}.json'
                    cmd=[sys.executable,str(Path(__file__).resolve()),'--worker',variant,
                         '--stats',str(stats),'--leaves',*map(str,leaves)]
                    r,y=await bench.trial(cmd,I.wire(),4,out/f'{rep}-{ci}-{variant}.log',env,
                                          warm=WARM,expected_warm_path='ordered')
                    if 'warmup_y' in r:
                        wy=r.pop('warmup_y');warm_pairs.add((WARM,wy));r['warmup_y_sha256']=digest(wy.encode())
                    r.update(case=name,variant=variant,rep=rep,x_sha256=digest(I.wire().encode()))
                    if r['status']=='feasible':
                        if not bench.valid_witness(I.wire(),y):
                            raise ValueError('original-instance exact verification failed')
                        pairs.add((I.wire(),y));r['y_sha256']=digest(y.encode())
                        r['stages']=json.loads(stats.read_text())
                    rows.append(r);log.write(json.dumps(r)+'\n');log.flush()
                    print(rep+1,name,variant,r['status'],r.get('path'),flush=True)
    receipts={}
    for tag,ps in [('target',pairs),('warmup',warm_pairs)]:
        path=out/f'{tag}-verify.tsv';path.write_bytes(tsv((1,x,y) for x,y in sorted(ps)))
        receipts[tag]=check_with_a([str(verifier)],path,len(ps),0,out/f'{tag}-a.log')
    if len(rows)!=80 or len({(r['case'],r['variant'],r['rep']) for r in rows})!=80:
        raise ValueError('incomplete or duplicated trial grid')
    table={}
    for name,I,leaves in cases:
        by={v:sorted([r for r in rows if r['case']==name and r['variant']==v],key=lambda r:r['rep'])
            for v in ('original','merged')}
        if not all(r['status']=='feasible' and r['exit_code']==0 and r['phase']=='query'
                   for group in by.values() for r in group):
            table[name]=dict(complete=False);continue
        a,b=by['original'],by['merged'];ds=[(y['wall_ns']-x['wall_ns'])/1e6 for x,y in zip(a,b)]
        table[name]=dict(complete=True,original_ms=median(r['wall_ns'] for r in a)/1e6,
            merged_ms=median(r['wall_ns'] for r in b)/1e6,delta_ms=median(ds),delta_range_ms=[min(ds),max(ds)],
            paired_ratio=median(x['wall_ns']/y['wall_ns'] for x,y in zip(a,b)),
            merged_stages_ms={k:median(r['stages'][k] for r in b)/1e6 for k in
                ('compress_ns','solve_ns','restore_ns','export_ns')},
            paths={v:dict(Counter(r['path'] for r in rr)) for v,rr in by.items()})
    complete=all(c['complete'] for c in table.values())
    settings.update(result='complete' if complete else 'incomplete',trials=len(rows),
        statuses=dict(Counter(r['status'] for r in rows)),target_distinct=len(pairs),warmup_distinct=len(warm_pairs),
        package_a=receipts,cases=table)
    save_json(out/'summary.json',settings);print(settings['result'],out/'summary.json',flush=True)
    return int(not complete)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--acceptance',type=Path)
    ap.add_argument('--worker',choices=['original','merged'])
    ap.add_argument('--stats',type=Path)
    ap.add_argument('--leaves',type=int,nargs='+')
    args=ap.parse_args()
    if args.worker:
        if args.stats is None or args.leaves is None:ap.error('worker requires stats and leaves')
        worker(args);return 0
    if args.acceptance is None:ap.error('supply the completed correctness summary via --acceptance')
    return asyncio.run(run(args))


if __name__=='__main__':
    raise SystemExit(main())
