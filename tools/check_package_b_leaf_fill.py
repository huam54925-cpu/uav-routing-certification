"""Untimed six-case residual-leaf acceptance and a feasible capacity-shortfall control."""
from collections import Counter
from dataclasses import replace
import os
from pathlib import Path
import tempfile
from unittest.mock import patch

from bench_package_b_merge_fallback import TARGET_SHA256, fixed_cases
from package_b_local import ROOT, check_with_a, digest, executable, revision, save_json, tsv
import tree_budget_fast as fast
from tree_budget_leaf_fill import without_leaf_demand


def counterexample(scale=1):
    return fast.Instance.read(dict(root=0,parents=[0,0,1,1],H=[0,2,1,4],
                                   s=[0,0,2*scale,scale],m=2,T=3*scale))


def source_hashes():
    return {n:digest((ROOT/'tools'/n).read_bytes()) for n in (
        'tree_budget_fast.py','tree_budget_leaf_fill.py','tree_budget_leaf_merge.py',
        'bench_package_b_merge_fallback.py','check_package_b_leaf_fill.py')}


def main():
    base=ROOT/'verification/runs/package-b-leaf-fill';base.mkdir(parents=True,exist_ok=True)
    out=Path(tempfile.mkdtemp(prefix='accept-',dir=base));print('Run directory:',out,flush=True)
    cc=list(fixed_cases())
    targets=tsv((c['name'],c['I'].wire(),','.join(map(str,c['leaves']))) for c in cc)
    if digest(targets)!=TARGET_SHA256:raise ValueError('six fixed inputs changed')
    (out/'targets.tsv').write_bytes(targets)
    pairs=set();records=[]
    for c in cc:
        I=c['I'];J=without_leaf_demand(I,2)
        w=[I.tree.linear_weight(I.s,v) for v in range(I.tree.n)]
        base_patterns=fast.balanced_groups(J,w)
        caps=Counter()
        for row,a in base_patterns:
            assert row[1]>0 and row[2]==0
            caps[(I.T-I.tree.row_cost(I.s,row))//w[2]]+=a
        assert dict(caps)=={3:c['k'],1:c['k']}
        with patch.object(fast,'solve_milp',side_effect=AssertionError('unexpected MILP')):
            result=fast.solve(I,'hybrid-fill',2,200000,fill_leaf=2)
        assert (result['status'],result['path'],result['x'])==('feasible','leaf_fill',I.wire())
        assert result['leaf_fill']['capacity']==4*c['k']==I.H[2]
        assert result['patterns']==2
        decoded=fast.decode_records(I.tree.n,result['y'])
        assert sorted((row[2],row[3],a) for a,row in decoded)==[(1,1,c['k']),(3,0,c['k'])]
        assert all(I.tree.row_cost(I.s,row)==I.T for _,row in decoded)
        pairs.add((result['x'],result['y']))
        records.append(dict(case=c['name'],path=result['path'],capacities=dict(caps),details=result['leaf_fill']))
        print(c['name'],result['path'],dict(caps),'capacity',result['leaf_fill']['capacity'],flush=True)
    I=counterexample()
    with patch.object(fast,'solve_milp',wraps=fast.solve_milp) as fallback:
        result=fast.solve(I,'hybrid-fill',2,200000,fill_leaf=2)
        assert fallback.call_count==1 and fallback.call_args.args[0] is I and fallback.call_args.args[2] is True
    assert (result['status'],result['path'],result['x'])==('feasible','ordered',I.wire())
    assert result['leaf_fill']['reason']=='capacity_shortfall'
    assert result['leaf_fill']['capacity']==0<I.H[2]
    pairs.add((result['x'],result['y']))
    records.append(dict(case='capacity_shortfall',path=result['path'],details=result['leaf_fill']))
    print('capacity_shortfall',result['path'],result['leaf_fill'],flush=True)
    path=out/'original-verify.tsv';path.write_bytes(tsv((1,x,y) for x,y in sorted(pairs)))
    verifier=ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name=='nt' else 'bWireVerify')
    receipt=check_with_a([executable('lake'),'env',str(verifier)],path,len(pairs),0,out/'native-a.log')
    save_json(out/'summary.json',dict(result='complete',source_revision=revision(),source_sha256=source_hashes(),
        targets_sha256=digest(targets),corpus_sha256=digest(path.read_bytes()),
        verifier_sha256=digest(verifier.read_bytes()),records=records,distinct=len(pairs),package_a=receipt))
    print('PASS',out/'summary.json',flush=True)


if __name__=='__main__':
    main()
