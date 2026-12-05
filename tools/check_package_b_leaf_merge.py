"""Exhaustive correctness gate and original-instance native A replay for leaf merging."""
from __future__ import annotations

from collections import Counter
from dataclasses import replace
from fractions import Fraction
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile

from package_b_local import ROOT, check_with_a, digest, executable, revision, run_cmd, save_json, tsv
from tree_budget_fast import Instance, decode_records, export, orbit, solve
from tree_budget_leaf_merge import merge_leaves, solve_merged


def hub(demands, m, fee, budget):
    return Instance.read(dict(root=0, parents=[0,0]+[1]*len(demands),
        H=[0,m,*demands], s=[0,0]+[str(fee)]*len(demands), m=m,T=str(budget)))


def fixed_cases():
    # Deterministic inputs fixed before measuring; deliberately include both overhead and scale.
    for d in (4,16,64):
        yield f'tight_d{d}', hub([1]*d,d,1,1), tuple(range(2,d+2))
    a = 2**80
    yield 'large_multiplicity', hub([a+1,2*a-1,0,a],a,1,4), (2,3,4,5)
    yield 'mixed_capacities', hub([1,7,10],7,1,3), (2,3,4)
    yield 'negative_fee', hub([1,2,3],3,Fraction(-2,3),-1), (2,3,4)
    yield 'zero_demand', hub([0,0,0],3,0,0), (2,3,4)
    # A deeper parent, a separate root branch, and a selected representative after removed IDs.
    I = Instance.read(dict(root=0,parents=[0,0,1,2,2,0],H=[0,2,2,1,3,1],
                          s=[99,0,'1/3','2/3','2/3',0],m=3,T=3))
    yield 'deep_other_branch', I, (4,3)


def small_families():
    for perm, m, hub_h, hx, hy, fee in itertools.product(
            ((0,1,2,3),(2,0,3,1)), range(3), range(3), range(3), range(3),
            (Fraction(-1,2), Fraction(0), Fraction(2,3))):
        parents,H,s=[0]*4,[0]*4,[Fraction(0)]*4
        for old,p in enumerate((0,0,1,1)):
            parents[perm[old]]=perm[p]
        for old,h in enumerate((2**70,hub_h,hx,hy)):
            H[perm[old]]=h
        for old,w in enumerate((Fraction(99),Fraction(1,3),fee-Fraction(1,3),fee-Fraction(1,3))):
            s[perm[old]]=str(w)
        I=Instance.read(dict(root=perm[0],parents=parents,H=H,s=s,m=m,T=0))
        yield I,(perm[2],perm[3])


def decoded(I, result):
    return [(tuple(row), a) for a,row in decode_records(I.tree.n,result['y'])]


def audit_lift(merge, compressed, lifted):
    """Independent checks: original margins, per-row projection/cost, mass and sparse bound."""
    I,J=merge.original,merge.compressed
    assert len(lifted)<=len(compressed)+len(merge.leaves)-1
    assert sum(a for _,a in lifted)==I.m
    for v in range(I.tree.n):
        if v!=I.tree.root:
            assert sum(a*row[v] for row,a in lifted)==I.H[v]
    projected=Counter()
    source=dict(compressed)
    for row,a in lifted:
        p=merge.project_row(row)
        assert p in source
        assert I.tree.row_cost(I.s,row)==J.tree.row_cost(J.s,p)
        assert row[I.tree.root]==0 and I.tree.root_count(row)==1 and I.tree.ancestor_closed(row)
        projected[p]+=a
    assert dict(projected)==source


def source_hashes():
    return {n:digest((ROOT/'tools'/n).read_bytes()) for n in (
        'tree_budget_fast.py','tree_budget_leaf_merge.py','check_package_b_leaf_merge.py')}


def main():
    base=ROOT/'verification/runs/package-b-merge';base.mkdir(parents=True,exist_ok=True)
    out=Path(tempfile.mkdtemp(prefix='accept-',dir=base));print('Run directory:',out,flush=True)
    pairs=set(); records=[]; states=Counter()
    def keep(I,cert):
        r=export(I,cert,'merge_acceptance');pairs.add((r['x'],r['y']))
    for I,leaves in small_families():
        base_merge=merge_leaves(I,leaves);J=base_merge.compressed
        before=orbit.oracle_region(I.tree,I.H,I.s,I.m)
        after=orbit.oracle_region(J.tree,J.H,J.s,J.m)
        assert before==after
        for T in map(Fraction,(-1,0,1,2)):
            orig=replace(I,T=T);merge=merge_leaves(orig,leaves);comp=merge.compressed
            expected=before.holds(T);states['feasible' if expected else 'infeasible']+=1
            # Existing independent labeled matrix oracle decides both sides; two solver calls
            # produce witnesses independently, never using the lifting construction as an oracle.
            a=solve(orig,'hybrid-retry',2);b=solve(comp,'hybrid-retry',2)
            assert (a['status']=='feasible')==expected and (b['status']=='feasible')==expected
            assert a['status'] in ('feasible','infeasible_exact','solver_infeasible')
            assert b['status'] in ('feasible','infeasible_exact','solver_infeasible')
            if expected:
                original=decoded(orig,a);keep(orig,original)
                projected=merge.project(original)
                roundtrip=merge.restore(projected);audit_lift(merge,projected,roundtrip);keep(orig,roundtrip)
                compressed=decoded(comp,b)
                lifted=merge.restore(compressed);audit_lift(merge,compressed,lifted);keep(orig,lifted)
            records.append(dict(x_sha256=digest(orig.wire().encode()),expected=expected))
    fixed=[]
    for name,I,leaves in fixed_cases():
        merge=merge_leaves(I,leaves);r=solve(merge.compressed,'hybrid-retry',2)
        assert r['status']=='feasible'
        source=decoded(merge.compressed,r);lifted=merge.restore(source)
        audit_lift(merge,source,lifted);keep(I,lifted)
        direct=solve(I,'hybrid-retry',2);assert direct['status']=='feasible'
        original=decoded(I,direct);keep(I,original)
        projected=merge.project(original);back=merge.restore(projected)
        audit_lift(merge,projected,back);keep(I,back)
        if name.startswith('tight_'):
            assert len(source)==1 and len(lifted)==len(leaves)
        if name=='mixed_capacities':
            source=[((0,1,2),3),((0,1,3),4)]
            lifted=merge.restore(source);audit_lift(merge,source,lifted);keep(I,lifted)
        wrapped=solve_merged(I,leaves)
        assert wrapped['status']=='feasible' and wrapped['x']==I.wire()
        pairs.add((wrapped['x'],wrapped['y']))
        fixed.append(dict(name=name,m=I.m,n=I.tree.n,compressed_n=merge.compressed.tree.n,
                          source_patterns=len(source),lifted_patterns=len(lifted),bound=len(source)+len(leaves)-1))
        print(name, fixed[-1],flush=True)
    assert len(records)==1944 and len({r['x_sha256'] for r in records})==1944
    path=out/'original-verify.tsv';path.write_bytes(tsv((1,x,y) for x,y in sorted(pairs)))
    lake=executable('lake')
    with (out/'build.log').open('wb') as log:
        run_cmd([lake,'build','bWireVerify'],stdout=log,stderr=subprocess.STDOUT)
    verifier=ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name=='nt' else 'bWireVerify')
    receipt=check_with_a([lake,'env',str(verifier)],path,len(pairs),0,out/'native-a.log')
    save_json(out/'summary.json',dict(result='complete',source_revision=revision(),source_sha256=source_hashes(),
        verifier_sha256=digest(verifier.read_bytes()),corpus_sha256=digest(path.read_bytes()),
        small_cases=len(records),states=dict(states),fixed=fixed,
        distinct_original_pairs=len(pairs),package_a=receipt,records=records))
    print('PASS',dict(states),receipt,out/'summary.json',flush=True)


if __name__=='__main__':
    main()
