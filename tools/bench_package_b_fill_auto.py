"""Twelve frozen feasible transfer inputs: hybrid-retry versus one-candidate auto fill."""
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

import bench_package_b_native as bench
from bench_package_b_retry import FIXTURE_HASH, cases as retry_cases
from check_package_b_fill_auto import source_hashes, two_branch_control
from package_b_local import ROOT, check_with_a, digest, reference, revision, save_json, tsv
from tree_budget_fast import Instance, solve

METHODS=('hybrid-retry','hybrid-fill-auto')
TRANSFER_SHA256='eb56eed17c7ecdfad3525cfa06d7bb944514b32b2ee30086fd4de2269e2280f4'
WARM=two_branch_control(2).wire()


def worker(args):
    for i,line in enumerate(sys.stdin):
        x=line.rstrip('\r\n');raw=reference.read_instance(x)
        if raw is None or i>1:raise ValueError('expected common warmup and one target')
        I=Instance.read(dict(root=raw.r,parents=raw.ps,H=raw.hs,m=raw.m,
            s=[str(Fraction(a,b)) for a,b in zip(raw.f.nums,raw.f.dens)],T=str(Fraction(raw.f.b,raw.f.q))))
        if i==0 and x!=WARM:raise ValueError('incorrect common warmup')
        result=solve(I,args.worker,5 if i==0 else 2,200000)
        if i==0 and args.worker=='hybrid-fill-auto':
            if result.get('leaf_fill')!=dict(leaf=3,reason='reduced_grouping_failed',attempts=1):
                raise ValueError('auto warmup must try one leaf, fail and call ordered')
        print(result['status'],result['path'],result.get('y','-'),sep='\t',flush=True)
        if i==1:
            save_json(args.details,dict(leaf_fill=result.get('leaf_fill'),patterns=result.get('patterns')))


def require_acceptance(path,verifier):
    s=json.loads(path.read_text())
    if (s['result']!='complete' or s['source_sha256']!=source_hashes() or s['distinct']!=7
            or len(s['records'])!=7 or sum(r['path']=='leaf_fill' and r['details']['leaf']==2 for r in s['records'])!=6
            or s['records'][-1]['case']!='two_branch_control' or s['records'][-1]['path']!='ordered'
            or len(s['control_all_leaves'])!=4
            or any(r['reason']!='reduced_grouping_failed' for r in s['control_all_leaves'])
            or s['verifier_sha256']!=digest(verifier.read_bytes())
            or s['corpus_sha256']!=digest((path.parent/'original-verify.tsv').read_bytes())
            or (path.parent/'native-a.log').read_text().strip()!=s['package_a']
            or '(7 accepted, 0 rejected)' not in s['package_a']):
        raise ValueError('require complete native mechanism/control acceptance for current source')
    return s


def classify(old,new):
    op={r['path'] for r in old};np={r['path'] for r in new}
    details=[r['details']['leaf_fill'] for r in new]
    if op<= {'groups','groups_retry'} and np==op and all(d is None for d in details):
        return 'existing_group_success'
    if op=={'ordered'}:
        if np=={'leaf_fill'} and all(d and d['attempts']==1 and d['reason']=='filled' for d in details):
            return 'added_fill_success'
        if np=={'ordered'}:
            if all(d and d['attempts']==1 for d in details):return 'attempt_then_fallback'
            if all(d==dict(leaf=None,reason='no_candidate',attempts=0) for d in details):return 'no_candidate_fallback'
    raise ValueError('unexpected or inconsistent transfer path')


def summarize(cases,records):
    index={(r['case'],r['method'],r['rep']):r for r in records}
    wanted={(c['name'],m,i) for c in cases for m in METHODS for i in range(5)}
    if len(records)!=len(wanted) or set(index)!=wanted:raise ValueError('missing/duplicate/unexpected trial')
    table={}
    for c in cases:
        by={m:[index[c['name'],m,i] for i in range(5)] for m in METHODS}
        entry=dict(statuses={m:dict(Counter(r['status'] for r in rr)) for m,rr in by.items()},
                   paths={m:dict(Counter(r.get('path','unknown') for r in rr)) for m,rr in by.items()})
        complete=all(r['status']=='feasible' and r['phase']=='query' and r['exit_code']==0
                     for rr in by.values() for r in rr)
        entry.update(complete=complete,category='incomplete')
        if complete:
            a,b=(by[m] for m in METHODS);category=classify(a,b)
            ds=[(y['wall_ns']-x['wall_ns'])/1e6 for x,y in zip(a,b)]
            ds_meta=[r['details']['leaf_fill'] for r in b]
            if any(d!=ds_meta[0] for d in ds_meta):raise ValueError('auto selection changed between rounds')
            entry.update(category=category,auto_details=ds_meta[0],old_ms=median(r['wall_ns'] for r in a)/1e6,
                new_ms=median(r['wall_ns'] for r in b)/1e6,delta_ms=median(ds),delta_range_ms=[min(ds),max(ds)],
                paired_ratio=median(x['wall_ns']/y['wall_ns'] for x,y in zip(a,b)))
        table[c['name']]=entry
    return table


async def run(args):
    import numpy
    import scipy
    verifier=ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name=='nt' else 'bWireVerify')
    gate=require_acceptance(args.acceptance,verifier)
    base=ROOT/'verification/runs/package-b-fill-auto';base.mkdir(parents=True,exist_ok=True)
    out=Path(tempfile.mkdtemp(prefix='transfer-',dir=base));print('Run directory:',out,flush=True)
    cases=retry_cases(out,'new')
    targets=tsv((c['name'],int(c['expected']),c['x']) for c in cases)
    if digest(targets)!=TRANSFER_SHA256 or WARM in {c['x'] for c in cases}:raise ValueError('transfer inputs changed')
    (out/'targets.tsv').write_bytes(targets)
    sources=dict(source_hashes())
    for name in ('bench_package_b_fill_auto.py','bench_package_b_native.py','bench_package_b_retry.py'):
        sources[name]=digest((ROOT/'tools'/name).read_bytes())
    env=os.environ.copy();env.update(OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
    settings=dict(source_revision=revision(),source_sha256=sources,acceptance=str(args.acceptance.resolve()),
        acceptance_corpus_sha256=gate['corpus_sha256'],fixture='package_b_retry_v1.json',fixture_sha256=FIXTURE_HASH,
        targets_sha256=digest(targets),verifier_sha256=digest(verifier.read_bytes()),python=sys.version,
        platform=platform.platform(),numpy=numpy.__version__,scipy=scipy.__version__,reps=5,wall=4,
        milp_seconds=2,max_vars=200000,warmup=dict(x_sha256=digest(WARM.encode()),wall=60,milp_seconds=5),
        threads={k:env[k] for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS')})
    save_json(out/'settings.json',settings)
    records=[];pairs=set();warm_pairs=set()
    with (out/'trials.jsonl').open('w') as stream:
        for rep in range(5):
            for ci,c in enumerate(cases):
                for j in range(2):
                    method=METHODS[(rep+ci+j)%2];details=out/f'{rep}-{ci}-{method}.json'
                    command=[sys.executable,str(Path(__file__).resolve()),'--worker',method,'--details',str(details)]
                    r,y=await bench.trial(command,c['x'],4,out/f'{rep}-{ci}-{method}.log',env,
                                         warm=WARM,expected_warm_path='ordered')
                    if 'warmup_y' in r:
                        wy=r.pop('warmup_y');warm_pairs.add((WARM,wy));r['warmup_y_sha256']=digest(wy.encode())
                    r.update(case=c['name'],method=method,rep=rep,x_sha256=digest(c['x'].encode()))
                    if r['status']=='feasible':
                        if not bench.valid_witness(c['x'],y):raise ValueError('invalid original-instance witness')
                        pairs.add((c['x'],y));r['y_sha256']=digest(y.encode());r['details']=json.loads(details.read_text())
                    records.append(r);stream.write(json.dumps(r)+'\n');stream.flush()
                    print(rep+1,c['name'],method,r['status'],r.get('path'),flush=True)
    receipts={}
    for tag,ps in [('target',pairs),('warmup',warm_pairs)]:
        path=out/f'{tag}-verify.tsv';path.write_bytes(tsv((1,x,y) for x,y in sorted(ps)))
        receipts[tag]=check_with_a([str(verifier)],path,len(ps),0,out/f'{tag}-a.log')
    table=summarize(cases,records)
    errors=[r for r in records if r['status'] not in ({'feasible'}|bench.LIMITS) or
            (r['status']=='feasible' and r['exit_code']!=0)]
    result='failed' if errors else ('complete' if all(c['complete'] for c in table.values()) else 'complete_with_limits')
    settings.update(result=result,trials=len(records),errors=len(errors),cases=table,
        categories=dict(Counter(c['category'] for c in table.values())),
        statuses=dict(Counter(r['status'] for r in records)),target_distinct=len(pairs),
        warmup_distinct=len(warm_pairs),package_a=receipts)
    save_json(out/'summary.json',settings);print(result,out/'summary.json',flush=True)
    return int(bool(errors))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--acceptance',type=Path)
    ap.add_argument('--worker',choices=METHODS)
    ap.add_argument('--details',type=Path)
    args=ap.parse_args()
    if args.worker:
        if args.details is None:ap.error('worker needs details path')
        worker(args);return 0
    if args.acceptance is None:ap.error('pass the completed native mechanism/control summary')
    return asyncio.run(run(args))


if __name__=='__main__':
    raise SystemExit(main())
