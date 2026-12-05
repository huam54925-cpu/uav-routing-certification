"""Untimed two-root-branch fill acceptance, including native A on original wires."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest.mock import patch

from check_package_b_fill_auto import two_branch_control
from package_b_local import ROOT, check_with_a, digest, executable, revision, save_json, tsv
import tree_budget_fast as fast
import tree_budget_branch_fill as branch


def shortfall_control():
    # Feasible: branch 1 has (x,y,z)=(3,0,3),(1,1,3); branch 5 has (3,0),(1,1).
    return fast.Instance.read(dict(root=0,parents=[0,0,1,1,1,0,5,5],
        H=[0,2,4,1,6,2,4,1],s=[0,0,1,2,3,0,4,8],m=4,T=12))


def sparse_control(a=10**6):
    return fast.Instance.read(dict(root=0,parents=[0,0,0,1,2],
        H=[0,a,a,a+1,a+1],s=[0,0,0,1,1],m=2*a,T=2))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    base = ROOT/'verification/runs/package-b-branch-fill'
    base.mkdir(parents=True,exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix='accept-',dir=base))
    print('Run directory:',out,flush=True)
    pairs = set(); records = []

    def record(name,I,result,details):
        require(result['status'] == 'feasible' and result['x'] == I.wire(), 'original instance required')
        decoded = [(row,a) for a,row in fast.decode_records(I.tree.n,result['y'])]
        require(fast.orbit.check_certificate(I.tree,I.H,I.m,I.s,I.T,decoded),'certificate rejected')
        pairs.add((result['x'],result['y']))
        records.append(dict(case=name,path=result['path'],patterns=result['patterns'],details=details,
                            x_sha256=digest(result['x'].encode()),y_sha256=digest(result['y'].encode())))
        print(name,result['path'],details,flush=True)

    I = two_branch_control()
    for leaves in ((3,5),(5,3)):
        with patch.object(fast,'solve_milp',side_effect=AssertionError('control must avoid MILP')):
            r = fast.solve(I,'hybrid-fill-branches',fill_leaves=leaves)
        d = r['branch_fill']
        require(r['path'] == 'branch_fill' and r['patterns'] == 4,'expected four sparse modes')
        require([s['leaf'] for s in d['steps']] == list(leaves),'incorrect fill order')
        require(all(s['capacity'] == s['demand'] == 4 for s in d['steps']),'expected capacity 4 for each branch')
        require(r['patterns'] <= d['base_patterns']+2,'sparse bound failed')
        record('control-'+str(leaves),I,r,d)
    # Same branch must not run the reduced grouping rule; fallback uses the original object.
    with patch.object(branch,'balanced_groups',side_effect=AssertionError('same branch must skip')), \
         patch.object(fast,'solve_milp',wraps=fast.solve_milp) as fallback:
        r = fast.solve(I,'hybrid-fill-branches',fill_leaves=(3,4))
        require(fallback.call_count == 1 and fallback.call_args.args[0] is I and fallback.call_args.args[2] is True,
                'must fall back to original ordered MILP')
    require(r['path'] == 'ordered' and r['branch_fill']['reason'] == 'same_root_branch','missing same-branch skip')
    record('same-root-branch',I,r,r['branch_fill'])
    J = shortfall_control()
    for leaves in ((4,6),(6,4)):
        with patch.object(fast,'solve_milp',wraps=fast.solve_milp) as fallback:
            r = fast.solve(J,'hybrid-fill-branches',fill_leaves=leaves)
            require(fallback.call_count == 1 and fallback.call_args.args[0] is J and fallback.call_args.args[2] is True,
                    'shortfall must fall back to original ordered MILP')
        d = r['branch_fill']
        require(r['path'] == 'ordered' and d['reason'] == 'capacity_shortfall','shortfall treated as global infeasibility')
        require(d['steps'][-1]['leaf'] == 4 and d['steps'][-1]['capacity'] == 5 and d['steps'][-1]['demand'] == 6,
                'wrong shortfall capacity')
        require(len(d['steps']) == (1 if leaves[0] == 4 else 2),'incorrect partial-progress handling')
        record('shortfall-'+str(leaves),J,r,d)
    # Direct sparse constructor test: r=2, two partial splits, r+2=4 at two million routes.
    K = sparse_control()
    for leaves in ((3,4),(4,3)):
        cert,d = branch.try_branch_fill(K,leaves)
        require(cert is not None and d['base_patterns'] == 2 and len(cert) == 4,'expected tight r+2 bound')
        record('large-sparse-'+str(leaves),K,fast.export(K,cert,'branch_fill'),d)
    # The public CLI must deliver the same original-instance certificate too.
    data = dict(root=I.tree.root,parents=I.tree.parent,H=I.H,s=[str(s) for s in I.s],m=I.m,T=str(I.T))
    save_json(out/'control.json',data)
    for leaves in ((3,5),(5,3)):
        cmd = [sys.executable,str(ROOT/'tools/tree_budget_fast.py'),str(out/'control.json'),
               '--method','hybrid-fill-branches','--fill-leaves',*(str(v) for v in leaves)]
        p = subprocess.run(cmd,cwd=ROOT,capture_output=True,timeout=60)
        tag = '-'.join(map(str,leaves))
        (out/f'cli-{tag}.stdout').write_bytes(p.stdout);(out/f'cli-{tag}.stderr').write_bytes(p.stderr)
        require(p.returncode == 0,f'CLI failed: {p.returncode}')
        r = json.loads(p.stdout)
        require(r['path'] == 'branch_fill' and r['patterns'] == 4,'CLI must hit branch fill')
        record('cli-'+tag,I,r,r['branch_fill'])
    path = out/'original-verify.tsv'
    path.write_bytes(tsv((1,x,y) for x,y in sorted(pairs)))
    verifier = ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name == 'nt' else 'bWireVerify')
    receipt = check_with_a([executable('lake'),'env',str(verifier)],path,len(pairs),0,out/'native-a.log')
    save_json(out/'summary.json',dict(result='complete',source_revision=revision(),records=records,
        source_sha256={n:digest((ROOT/'tools'/n).read_bytes()) for n in ('tree_budget_fast.py',
            'tree_budget_branch_fill.py','tree_budget_leaf_fill.py','tree_budget_leaf_merge.py',
            'check_package_b_branch_fill.py','check_package_b_fill_auto.py')},
        distinct=len(pairs),distinct_inputs=len({x for x,y in pairs}),corpus_sha256=digest(path.read_bytes()),
        verifier_sha256=digest(verifier.read_bytes()),package_a=receipt))
    print('PASS',out/'summary.json',flush=True)


if __name__ == '__main__':
    main()
