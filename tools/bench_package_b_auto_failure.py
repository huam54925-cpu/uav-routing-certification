"""Separate five-pair diagnostic on the supplied two-branch failure control.

This is not a thirteenth member of the frozen twelve-input transfer suite.
"""
import argparse
import asyncio
from collections import Counter
import json
import os
from pathlib import Path
import sys
import tempfile

import bench_package_b_fill_auto as auto
import bench_package_b_native as bench
from check_package_b_fill_auto import source_hashes, two_branch_control
from package_b_local import ROOT, check_with_a, digest, revision, save_json, tsv


async def run(acceptance):
    verifier=ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name=='nt' else 'bWireVerify')
    gate=auto.require_acceptance(acceptance,verifier)
    base=ROOT/'verification/runs/package-b-fill-auto'
    out=Path(tempfile.mkdtemp(prefix='failure-control-',dir=base));print('Run directory:',out,flush=True)
    I=two_branch_control();cases=[dict(name='two_branch_control',x=I.wire())]
    env=os.environ.copy();env.update(OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
    sources=dict(source_hashes())
    for n in ('bench_package_b_auto_failure.py','bench_package_b_fill_auto.py','bench_package_b_native.py'):
        sources[n]=digest((ROOT/'tools'/n).read_bytes())
    settings=dict(source_revision=revision(),source_sha256=sources,acceptance=str(acceptance.resolve()),
        acceptance_corpus_sha256=gate['corpus_sha256'],x_sha256=digest(I.wire().encode()),
        warmup_x_sha256=digest(auto.WARM.encode()),verifier_sha256=digest(verifier.read_bytes()),
        reps=5,wall=4,milp_seconds=2,max_vars=200000)
    save_json(out/'settings.json',settings)
    rows=[];pairs=set();warm_pairs=set()
    with (out/'trials.jsonl').open('w') as stream:
        for rep in range(5):
            for j in range(2):
                method=auto.METHODS[(rep+j)%2];details=out/f'{rep}-{method}.json'
                cmd=[sys.executable,str(ROOT/'tools/bench_package_b_fill_auto.py'),'--worker',method,
                     '--details',str(details)]
                r,y=await bench.trial(cmd,I.wire(),4,out/f'{rep}-{method}.log',env,
                                     warm=auto.WARM,expected_warm_path='ordered')
                if 'warmup_y' in r:
                    wy=r.pop('warmup_y');warm_pairs.add((auto.WARM,wy));r['warmup_y_sha256']=digest(wy.encode())
                r.update(case='two_branch_control',method=method,rep=rep,x_sha256=digest(I.wire().encode()))
                if r['status']=='feasible':
                    if not bench.valid_witness(I.wire(),y):raise ValueError('original-instance certificate rejected')
                    pairs.add((I.wire(),y));r['y_sha256']=digest(y.encode());r['details']=json.loads(details.read_text())
                rows.append(r);stream.write(json.dumps(r)+'\n');stream.flush()
                print(rep+1,method,r['status'],r.get('path'),flush=True)
    receipts={}
    for tag,ps in [('target',pairs),('warmup',warm_pairs)]:
        path=out/f'{tag}-verify.tsv';path.write_bytes(tsv((1,x,y) for x,y in sorted(ps)))
        receipts[tag]=check_with_a([str(verifier)],path,len(ps),0,out/f'{tag}-a.log')
    table=auto.summarize(cases,rows)
    complete=table['two_branch_control']['complete']
    if complete and table['two_branch_control']['category']!='attempt_then_fallback':
        raise ValueError('control must preserve actual failed-attempt fallback')
    settings.update(result='complete' if complete else 'incomplete',trials=len(rows),cases=table,
        statuses=dict(Counter(r['status'] for r in rows)),target_distinct=len(pairs),
        warmup_distinct=len(warm_pairs),package_a=receipts)
    save_json(out/'summary.json',settings);print(settings['result'],out/'summary.json',flush=True)
    return int(not complete)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--acceptance',type=Path,required=True)
    raise SystemExit(asyncio.run(run(parser.parse_args().acceptance)))
