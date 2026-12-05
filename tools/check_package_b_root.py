"""Untimed root-factorization acceptance against independent labeled matrices and A."""
from collections import Counter
from fractions import Fraction
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest.mock import patch

import tree_budget_fast as fast
from check_package_b_branch_fill import shortfall_control, require
from check_package_b_fill_auto import two_branch_control
from package_b_local import ROOT, check_with_a, digest, revision, save_json, tsv


def relabel(I, permutation):
    n = I.tree.n
    parents = [0]*n;H = [0]*n;s = [0]*n
    for v,p in enumerate(permutation):
        parents[p] = permutation[I.tree.parent[v]];H[p] = I.H[v];s[p] = str(I.s[v])
    return fast.Instance.read(dict(root=permutation[I.tree.root],parents=parents,H=H,s=s,m=I.m,T=str(I.T)))


def small_inputs():
    # Exhaustive H in {0,1,2}, six budgets and three fixed signed fee vectors.
    # Monotone and reversed numbering; oracle enumerates full labeled matrices.
    shapes = ((0,), (0,0,1), (0,0,0), (0,0,0,1), (0,0,1,2))
    for ps in shapes:
        n = len(ps)
        for hs in itertools.product(range(3),repeat=n-1):
            H = (2**70,)+hs
            m = sum(H[v] for v in range(1,n) if ps[v] == 0)
            if m > 3:
                continue
            for fees,T in itertools.product((tuple([0]*n),tuple(range(n)),
                    tuple(str(Fraction((-1)**v*(v+1),2)) for v in range(n))),
                    ('-3','-1/2','0','1/2','2','5')):
                I = fast.Instance.read(dict(root=0,parents=ps,H=H,s=fees,m=m,T=T))
                yield I
                if n > 1:
                    yield relabel(I,tuple(reversed(range(n))))


def boundary_inputs():
    data = [
        dict(root=2,parents=[2,0,2,2],H=[0,1,9,1],s=[0,1,99,-2],m=1,T=-1),
        dict(root=2,parents=[2,0,2,2],H=[0,0,9,1],s=[0,1,99,-2],m=1,T=-1),
        dict(root=1,parents=[1,1,0],H=[1,9,3],s=['-3/2',100,1],m=1,T=-3),
        dict(root=1,parents=[1,1,0],H=[1,9,3],s=['-3/2',100,1],m=1,T='-301/100'),
        dict(root=1,parents=[1,1,0],H=[0,9,1],s=[0,0,0],m=0,T=-1),
        dict(root=1,parents=[1,1,0],H=[0,9,0],s=[0,0,0],m=0,T=-1),
        dict(root=0,parents=[0,0],H=[0,1],s=[0,0],m=2,T=0),
    ]
    return [fast.Instance.read(d) for d in data]


def two_hard_branches():
    return fast.Instance.read(dict(root=0,parents=[0,0,1,1,1,0,5,5,5],
        H=[0,2,4,1,6,2,4,1,6],s=[0,0,1,2,3,0,1,2,3],m=4,T=12))


def check_targets():
    results = []
    for name,I in (('two_branch_control',two_branch_control()),('shortfall_control',shortfall_control())):
        actual = []
        backend = fast.milp
        def traced(c, **kwargs):
            actual.append(dict(variables=len(c),matrix_columns=kwargs['constraints'].A.shape[1],
                               bounds=len(kwargs['bounds'].lb),seconds=kwargs['options']['time_limit']))
            return backend(c,**kwargs)
        with patch.object(fast,'milp',side_effect=traced):
            r = fast.solve(I,'hybrid-root',seconds=2)
        d = r['root_split'];bs = d['branches']
        require(r['status'] == 'feasible' and r['patterns'] == 4,'expected four global modes')
        if name == 'two_branch_control':
            require(actual == [] and d['fallback_calls'] == d['milp_calls'] == 0,'control entered MILP')
            require([b['path'] for b in bs] == ['leaf_fill','leaf_fill'],'independent leaf fill required')
            require([b['fill_attempts'][0]['original_leaf'] for b in bs] == [3,5],'wrong original leaves')
        else:
            require(len(actual) == d['milp_calls'] == d['fallback_calls'] == 1,'one local MILP required')
            require(actual[0]['variables'] == actual[0]['matrix_columns'] == actual[0]['bounds'] == 8,
                    'actual backend must have eight variables')
            require(d['milp_models'][0]['variables'] == 8 and d['whole_variables'] == 28,'model audit mismatch')
            require([b['path'] for b in bs] == ['ordered','leaf_fill'],'unexpected local paths')
            a = bs[0]['fill_attempts'][0]
            require((a['original_leaf'],a['capacity'],a['demand'],a['reason']) ==
                    (4,5,6,'capacity_shortfall'),'wrong first-candidate failure')
            require(bs[1]['fill_attempts'][0]['original_leaf'] == 6,'second branch must fill leaf 6')
        results.append((name,I,r,actual))
    return results


def main():
    base = ROOT/'verification/runs/package-b-root';base.mkdir(parents=True,exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix='accept-',dir=base));print('Run directory:',out,flush=True)
    pairs = set();records = [];statuses = Counter();count = 0
    def record(name,I,r,**extra):
        if r['status'] == 'feasible':
            require(r['x'] == I.wire(),'export must use original instance')
            rows = [(row,a) for a,row in fast.decode_records(I.tree.n,r['y'])]
            require(fast.orbit.check_certificate(I.tree,I.H,I.m,I.s,I.T,rows),'invalid original witness')
            pairs.add((r['x'],r['y']))
        records.append(dict(case=name,result=r,**extra))

    for name,I,r,actual in check_targets():
        record(name,I,r,actual_backend=actual)
        print(name,r['status'],'MILP',r['root_split']['milp_calls'],'models',actual,flush=True)
        path = out/(name+'.json')
        save_json(path,dict(root=I.tree.root,parents=I.tree.parent,H=I.H,s=[str(s) for s in I.s],m=I.m,T=str(I.T)))
        p = subprocess.run([sys.executable,str(ROOT/'tools/tree_budget_fast.py'),str(path),
                            '--method','hybrid-root','--seconds','2'],cwd=ROOT,capture_output=True,timeout=60)
        (out/(name+'.stdout')).write_bytes(p.stdout);(out/(name+'.stderr')).write_bytes(p.stderr)
        require(p.returncode == 0,'CLI failed')
        cli = json.loads(p.stdout)
        require((cli['status'],cli.get('patterns')) == ('feasible',4),'CLI must deliver four original modes')
        require(cli['root_split']['milp_calls'] == r['root_split']['milp_calls'],'CLI model path changed')
        require([b['path'] for b in cli['root_split']['branches']] ==
                [b['path'] for b in r['root_split']['branches']],'CLI local paths changed')
        record(name+'-cli',I,cli)
        J = relabel(I,tuple(reversed(range(I.tree.n))))
        other = fast.solve(J,'hybrid-root')
        require((other['status'],other.get('patterns')) == ('feasible',4),'relabeling lost original modes')
        require(other['root_split']['milp_calls'] == r['root_split']['milp_calls'],'relabeling changed MILP count')
        record(name+'-nonzero-root',J,other)
    I = two_hard_branches()
    r = fast.solve(I,'hybrid-root')
    require(r['status'] == 'feasible' and r['root_split']['milp_calls'] == 2,'two-backend regression failed')
    record('two-hard-branches',I,r)
    for i,I in enumerate(itertools.chain(small_inputs(),boundary_inputs())):
        expected = fast.orbit.oracle_region(I.tree,I.H,I.s,I.m).holds(I.T)
        r = fast.solve(I,'hybrid-root')
        require(r['status'] in ('feasible','infeasible_exact','solver_infeasible'),'small grid undecided')
        require((r['status'] == 'feasible') == expected,f'oracle mismatch {i}')
        record('oracle-'+str(i),I,r,expected=expected)
        statuses[r['status']] += 1;count += 1
    corpus = out/'original-verify.tsv';corpus.write_bytes(tsv((1,x,y) for x,y in sorted(pairs)))
    verifier = ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name == 'nt' else 'bWireVerify')
    receipt = check_with_a([str(verifier)],corpus,len(pairs),0,out/'native-a.log')
    save_json(out/'records.json',records)
    summary = dict(result='complete',source_revision=revision(),oracle_cases=count,statuses=dict(statuses),
        distinct=len(pairs),distinct_inputs=len({x for x,y in pairs}),package_a=receipt,
        source_sha256={n:digest((ROOT/'tools'/n).read_bytes()) for n in
            ('tree_budget_fast.py','tree_budget_root.py','check_package_b_root.py','tree_budget_leaf_fill.py')},
        corpus_sha256=digest(corpus.read_bytes()),verifier_sha256=digest(verifier.read_bytes()))
    save_json(out/'summary.json',summary);print(json.dumps(summary,indent=2),flush=True)


if __name__ == '__main__':
    main()
