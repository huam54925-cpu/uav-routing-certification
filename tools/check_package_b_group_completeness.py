#!/usr/bin/env python3
"""Exact same-parent/equal-effective-fee acceptance; no timing experiments."""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import json
import os
from pathlib import Path
import tempfile

import bench_package_b_native as bench
from bench_tree_budget_fast import cases as old_cases
from package_b_local import ROOT, check_with_a, digest, revision, save_json, tsv
from tree_budget_fast import Instance, balanced_groups, export, orbit, solve


def require(condition, message):
    if not condition:
        raise ValueError(message)


def weights(I):
    return [I.tree.linear_weight(I.s, v) for v in range(I.tree.n)]


def star(q, hs, b, w):
    return Instance.read(dict(root=0, parents=[0, 0] + [1]*len(hs),
                              H=[0, q, *hs], s=['0', str(b)] + [str(w-b)]*len(hs),
                              m=q, T=str(b + w*((sum(hs)+q-1)//q))))


def inspect(I, cert, peak):
    require(cert is not None and bool(cert), 'missing certificate')
    require(all(k > 0 for _, k in cert), 'nonpositive multiplicity')
    require(sum(k for _, k in cert) == I.m, 'wrong total multiplicity')
    columns = [sum(k*row[v] for row, k in cert) for v in range(I.tree.n)]
    require(columns == list(I.H), 'wrong column sums')
    require(max(I.tree.row_cost(I.s, row) for row, _ in cert) == peak, 'wrong peak')
    require(orbit.check_certificate(I.tree, I.H, I.m, I.s, I.T, cert), 'invalid matrix')


def run(out, verifier):
    out.mkdir(parents=True, exist_ok=True)
    pairs, counts = set(), Counter()
    with (out/'correctness-outputs.jsonl').open('w', encoding='utf-8') as outputs, \
            (out/'oracle-points.jsonl').open('w', encoding='utf-8') as points:

        def capture(result, case, method):
            require(result['status'] == 'feasible', 'expected feasible output')
            x, y = result['x'], result['y']
            require(bench.valid_witness(x, y), 'independent wire replay failed')
            pairs.add((x, y)); counts['successful_outputs'] += 1
            outputs.write(json.dumps(dict(case=case, method=method, path=result['path'],
                                          x=x, y=y))+'\n')

        for q in (1, 2, 3):
            for d in (1, 2):
                for hs in product(range(4), repeat=d):
                    for b, w in product((F(-1, 2), F(1, 3)), (F(1), F(2, 3))):
                        I = star(q, hs, b, w)
                        optimum = I.T
                        # Exactly once per parameter tuple: independent labeled matrices,
                        # without groups, a closed-form oracle, or an orbit DP.
                        region = orbit.oracle_region(I.tree, I.H, I.s, q)
                        require(region == orbit.lower_q(optimum), 'oracle threshold mismatch')
                        counts['parameter_regions'] += 1
                        case = counts['parameter_regions']
                        for offset in (-w/2, F(0), w/2):
                            J = replace(I, T=optimum+offset)
                            cert = balanced_groups(J, weights(J))
                            expected = offset >= 0
                            require(region.holds(J.T) == expected, 'oracle budget mismatch')
                            require((cert is not None) == expected, 'group budget mismatch')
                            counts['budget_points'] += 1
                            counts['groups_success' if expected else 'groups_failure'] += 1
                            record = dict(case=case, q=q, d=d, h=hs, b=str(b), w=str(w),
                                          T=str(J.T), optimum=str(optimum),
                                          oracle=str(region.q), groups=expected)
                            if expected:
                                inspect(J, cert, optimum)
                                capture(export(J, cert, 'groups_direct'), case, 'balanced_groups')
                                result = solve(J, 'hybrid')
                                require(result['path'] == 'groups', 'public entry did not use groups')
                                # Check the actual public certificate independently too.
                                decoded = bench.reference.read_cert(result['y'], J.tree.n)
                                inspect(J, [(tuple(row), k) for k, row in decoded], optimum)
                                capture(result, case, 'hybrid')
                                counts['public_groups'] += 1
                                record.update(peak=str(optimum), mass=J.m, columns=list(J.H))
                            points.write(json.dumps(record)+'\n')

        require(counts['parameter_regions'] == 240 and counts['budget_points'] == 720,
                'wrong exhaustive coverage')
        # The third leaf has r=2 > ell=1 after the first two unit demands.
        I = star(3, (1, 1, 2), F(0), F(1))
        require(orbit.oracle_region(I.tree, I.H, I.s, I.m) == orbit.lower_q(F(2)),
                'directed oracle mismatch')
        prefix = replace(I, H=(0, 3, 1, 1, 0))
        cert = balanced_groups(prefix, weights(prefix))
        loads = [sum(row[2:]) for row, k in cert for _ in range(k)]
        ell = sum(v == min(loads) for v in loads)
        require(ell == 1 and 2 > ell, 'r > ell not exercised')
        for tag, J in [('forward', I), ('reverse', replace(I, order=(0, 1, 4, 3, 2)))]:
            cert = balanced_groups(J, weights(J)); inspect(J, cert, F(2))
            capture(export(J, cert, 'groups'), 'r_gt_ell_'+tag, 'balanced_groups')

        I = Instance.read(old_cases()['greedy_misses'])
        require(weights(I)[2:] == [F(1), F(1), F(2)], 'changed counterexample')
        require(orbit.oracle_region(I.tree, I.H, I.s, I.m) == orbit.lower_q(F(2)),
                'counterexample optimum mismatch')
        loose = replace(I, T=F(3))
        cert = balanced_groups(loose, weights(loose)); inspect(loose, cert, F(3))
        capture(export(loose, cert, 'groups'), 'unequal_fee_T3', 'balanced_groups')
        require(balanced_groups(I, weights(I)) is None, 'expected first-pass failure at T=2')
        result = solve(I, 'hybrid-retry')
        require(result['path'] == 'groups_retry', 'retry did not recover optimum')
        decoded = bench.reference.read_cert(result['y'], I.tree.n)
        inspect(I, [(tuple(row), k) for k, row in decoded], F(2))
        capture(result, 'unequal_fee_T2', 'hybrid-retry')

    corpus = out/'correctness-verify.tsv'
    corpus.write_bytes(tsv((1, x, y) for x, y in sorted(pairs)))
    receipt = check_with_a([str(verifier)], corpus, len(pairs), 0, out/'correctness-a.log')
    report = dict(result='passed', source_revision=revision(), **counts,
                  directed_regressions=2, r_gt_ell=dict(r=2, ell=ell, peaks=[2, 2]),
                  unequal_fee=dict(optimum=2, first_pass_peak=3, retry_path='groups_retry'),
                  distinct_pairs=len(pairs), accepted=len(pairs), rejected=0, package_a=receipt,
                  corpus_sha256=digest(corpus.read_bytes()),
                  source_sha256={str(p.relative_to(ROOT)): bench.file_hash(p) for p in
                                 (Path(__file__).resolve(), ROOT/'tools/tree_budget_fast.py',
                                  Path(orbit.__file__))},
                  verifier_sha256=bench.file_hash(verifier))
    save_json(out/'correctness.json', report)
    print(json.dumps(report, indent=2), flush=True)
    return report


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    base = ROOT/'verification/runs/package-b-group-grid'
    base.mkdir(parents=True, exist_ok=True)
    out = args.output or Path(tempfile.mkdtemp(prefix='correctness-', dir=base))
    out = out.resolve()
    if not out.is_relative_to((ROOT/'verification/runs').resolve()):
        ap.error('raw output must stay under verification/runs')
    if (out/'correctness.json').exists():
        ap.error('use a fresh output directory')
    verifier = ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name == 'nt' else 'bWireVerify')
    print('Correctness directory:', out, flush=True)
    run(out, verifier)


if __name__ == '__main__':
    main()
