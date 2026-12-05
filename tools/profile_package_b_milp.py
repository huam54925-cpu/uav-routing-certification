"""Instrument m=96 MILP stages and ablate root blocks vs pivot inequalities.

This is a separate diagnostic, not the end-to-end paired timing benchmark.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from time import perf_counter_ns

for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[key] = '1'

from bench_package_b_retry import WARM_DATA
from package_b_local import ROOT, check_with_a, materialize, save_json, tsv
import tree_budget_fast as fast

MODES = ('plain', 'root-only', 'pivot-only', 'ordered')


def instance():
    s = json.loads((ROOT/'verification/fixtures/package_b_holdout_v1.json').read_text())['scale_family']
    return fast.Instance.read(dict(root=s['root'], parents=s['parents'], H=[32*h for h in s['H']],
                                   s=s['s'], m=96, T=s['optimum']))


def profile(mode):
    I = instance()
    # Both solver paths really execute MILP before the measured diagnostic.
    fast.solve(fast.Instance.read(WARM_DATA), 'ordered' if mode != 'plain' else 'plain')
    original = fast.milp
    stages = {}
    start = perf_counter_ns()

    def wrapped(c, *, integrality, bounds, constraints, options):
        d = I.tree.n-1
        base_rows = d + I.m * (2 + sum(I.tree.parent[v] != I.tree.root for v in I.order[1:]))
        if mode == 'root-only':
            constraints = fast.LinearConstraint(constraints.A[:base_rows], constraints.lb[:base_rows],
                                                constraints.ub[:base_rows])
        elif mode == 'pivot-only':
            upper = fast.np.tile([min(I.H[v],1) if I.tree.parent[v] == I.tree.root else I.H[v]
                                  for v in I.order[1:]], I.m).astype(float)
            bounds = fast.Bounds(fast.np.zeros(I.m*d), upper)
        before = perf_counter_ns()
        result = original(c, integrality=integrality, bounds=bounds, constraints=constraints,
                          options=dict(options, disp=True))
        after = perf_counter_ns()
        stages.update(model_ms=(before-start)/1e6, solver_ms=(after-before)/1e6,
                      variables=len(c), rows=constraints.A.shape[0], nonzeros=constraints.A.nnz,
                      fixed_variables=int(fast.np.sum(bounds.lb == bounds.ub)),
                      mip_node_count=int(result.mip_node_count) if result.get('mip_node_count') is not None else None,
                      mip_gap=result.get('mip_gap'), solver_status=int(result.status))
        return result

    fast.milp = wrapped
    try:
        result = fast.solve(I, 'plain' if mode == 'plain' else 'ordered', seconds=2)
    finally:
        fast.milp = original
    total = (perf_counter_ns()-start)/1e6
    return dict(mode=mode, total_ms=total, export_ms=total-stages['model_ms']-stages['solver_ms'],
                **stages, result=result)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--worker', choices=MODES)
    ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    if args.worker:
        save_json(args.output, profile(args.worker)); return
    base = ROOT/'verification/runs/package-b-retry'; base.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix='milp-profile-', dir=base))
    print('Run directory:', out, flush=True)
    rows, pairs = [], set()
    for rep in range(5):
        for j in range(4):
            mode = MODES[(rep+j)%4]; target = out/f'{rep}-{mode}.json'
            with (out/f'{rep}-{mode}.log').open('wb') as log:
                subprocess.run([sys.executable, str(Path(__file__).resolve()), '--worker', mode,
                                '--output', str(target)], cwd=ROOT, stdout=log, stderr=subprocess.STDOUT,
                               check=True, timeout=60)
            r = json.loads(target.read_text()); r['rep'] = rep; rows.append(r)
            if r['result']['status'] != 'feasible':
                raise ValueError(f"{mode}: {r['result']['status']}")
            pairs.add((r['result']['x'],r['result']['y']))
            print(rep,mode,r['model_ms'],r['solver_ms'],r['mip_node_count'],flush=True)
    path = out/'verify.tsv'; path.write_bytes(tsv((1,x,y) for x,y in sorted(pairs)))
    verifier = ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name=='nt' else 'bWireVerify')
    receipt = check_with_a([str(verifier)],path,len(pairs),0,out/'native-a.log')
    save_json(out/'profile.json',dict(records=rows,package_a=receipt))
    print(out/'profile.json',flush=True)


if __name__ == '__main__':
    main()
