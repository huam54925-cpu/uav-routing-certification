"""Untimed auto-selection mechanism checks and the two-branch single-leaf failure control."""
import os
from pathlib import Path
import tempfile
from unittest.mock import patch

from bench_package_b_merge_fallback import TARGET_SHA256, fixed_cases
from package_b_local import ROOT, check_with_a, digest, executable, revision, save_json, tsv
import tree_budget_fast as fast
import tree_budget_leaf_fill as fill


def two_branch_control(scale=1):
    return fast.Instance.read(dict(root=0,parents=[0,0,0,1,1,2,2],H=[0,2,2,4,1,4,1],
                                   s=[0,0,0,scale,2*scale,scale,2*scale],m=4,T=3*scale))


def source_hashes():
    return {name:digest((ROOT/'tools'/name).read_bytes()) for name in (
        'tree_budget_fast.py','tree_budget_leaf_fill.py','tree_budget_leaf_merge.py',
        'bench_package_b_merge_fallback.py','check_package_b_fill_auto.py')}


def main():
    base=ROOT/'verification/runs/package-b-fill-auto';base.mkdir(parents=True,exist_ok=True)
    out=Path(tempfile.mkdtemp(prefix='accept-',dir=base));print('Run directory:',out,flush=True)
    cases=list(fixed_cases())
    targets=tsv((c['name'],c['I'].wire(),','.join(map(str,c['leaves']))) for c in cases)
    if digest(targets)!=TARGET_SHA256:raise ValueError('mechanism inputs changed')
    (out/'mechanism-targets.tsv').write_bytes(targets)
    records=[];pairs=set()
    for c in cases:
        I=c['I']
        with patch.object(fast,'solve_milp',side_effect=AssertionError('mechanism must skip MILP')), \
             patch.object(fill,'try_leaf_fill',wraps=fill.try_leaf_fill) as attempt:
            r=fast.solve(I,'hybrid-fill-auto',2,200000)
            assert attempt.call_count==1 and attempt.call_args.args[1]==2
        assert (r['status'],r['path'],r['x'])==('feasible','leaf_fill',I.wire())
        assert r['leaf_fill']['leaf']==2 and r['leaf_fill']['attempts']==1
        assert r['leaf_fill']['capacity']==r['leaf_fill']['demand']==4*c['k']
        assert r['patterns']==2
        decoded=fast.decode_records(I.tree.n,r['y'])
        assert sorted((row[2],row[3],a) for a,row in decoded)==[(1,1,c['k']),(3,0,c['k'])]
        pairs.add((r['x'],r['y']));records.append(dict(case=c['name'],path=r['path'],details=r['leaf_fill']))
        print(c['name'],r['path'],r['leaf_fill'],flush=True)
    I=two_branch_control()
    witness=[((0,1,0,3,0,0,0),1),((0,1,0,1,1,0,0),1),
             ((0,0,1,0,0,3,0),1),((0,0,1,0,0,1,1),1)]
    assert fast.orbit.check_certificate(I.tree,I.H,I.m,I.s,I.T,witness)
    # This separate diagnostic checks all leaves; the production entrance still tries one only.
    controls=[]
    for leaf in (3,4,5,6):
        cert,details=fill.try_leaf_fill(I,leaf)
        assert cert is None and details['reason']=='reduced_grouping_failed'
        controls.append(details)
    with patch.object(fast,'solve_milp',wraps=fast.solve_milp) as fallback, \
         patch.object(fill,'try_leaf_fill',wraps=fill.try_leaf_fill) as attempt:
        r=fast.solve(I,'hybrid-fill-auto',2,200000)
        assert attempt.call_count==1 and attempt.call_args.args[1]==3
        assert fallback.call_count==1 and fallback.call_args.args[0] is I and fallback.call_args.args[2] is True
    assert (r['status'],r['path'],r['x'])==('feasible','ordered',I.wire())
    assert r['leaf_fill']==dict(leaf=3,reason='reduced_grouping_failed',attempts=1)
    pairs.add((r['x'],r['y']));records.append(dict(case='two_branch_control',path=r['path'],details=r['leaf_fill']))
    print('two_branch_control',r['path'],r['leaf_fill'],flush=True)
    path=out/'original-verify.tsv';path.write_bytes(tsv((1,x,y) for x,y in sorted(pairs)))
    verifier=ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name=='nt' else 'bWireVerify')
    receipt=check_with_a([executable('lake'),'env',str(verifier)],path,len(pairs),0,out/'native-a.log')
    save_json(out/'summary.json',dict(result='complete',source_revision=revision(),source_sha256=source_hashes(),
        mechanism_sha256=digest(targets),records=records,control_all_leaves=controls,distinct=len(pairs),
        corpus_sha256=digest(path.read_bytes()),verifier_sha256=digest(verifier.read_bytes()),package_a=receipt))
    print('PASS',out/'summary.json',flush=True)


if __name__=='__main__':
    main()
