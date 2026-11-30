"""Round 23 local cross-check for replayFilterVisits and replayPatternProbes.
Run beside check_package_c_oracle.py (or put it on PYTHONPATH).
Reads a fresh 10-line JSONL produced by the two measured Lean entries' stats mode.
"""
import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

import check_package_c_oracle as oracle
from run_c4_round18_bench import CASES


def run_one(fn, args, omit_root_active_filter=False, omit_final_merge=False):
    filter_visits = 0
    pattern_probes = 0
    replay_depth = 0
    orig_replay_source = oracle.replay_source_counted

    def counted_filter(pred, xs):
        nonlocal filter_visits
        out = []
        for x in xs:
            filter_visits += 1
            if pred(x):
                out.append(x)
        return out

    def counted_refine_transport(proj_l, proj_r, row_keys, col_keys, cells, left_q, right_q):
        left_slices = []
        for a in row_keys:
            l_a = counted_filter(lambda p: proj_l(p[0]) == a, left_q)
            c_a = [(t[0][1], t[1]) for t in counted_filter(lambda t: t[0][0] == a, cells)]
            s_a = oracle.zip_mass(l_a, c_a)
            if s_a is None:
                return None
            left_slices.extend([((a, x[0][1]), (x[0][0], x[1])) for x in s_a])

        right_slices = []
        for b in col_keys:
            c_b = [(t[0][0], t[1]) for t in counted_filter(lambda t: t[0][1] == b, cells)]
            r_b = counted_filter(lambda q: proj_r(q[0]) == b, right_q)
            s_b = oracle.zip_mass(c_b, r_b)
            if s_b is None:
                return None
            right_slices.extend([((x[0][0], b), (x[0][1], x[1])) for x in s_b])

        out = []
        for c in cells:
            l_ab = [s[1] for s in counted_filter(lambda s: s[0] == c[0], left_slices)]
            r_ab = [s[1] for s in counted_filter(lambda s: s[0] == c[0], right_slices)]
            w = oracle.zip_mass(l_ab, r_ab)
            if w is None:
                return None
            out.extend(w)
        return out

    def counted_add_pattern(p, k, acc, count=True):
        nonlocal pattern_probes
        out = list(acc)
        for i, (p_old, m_old) in enumerate(out):
            if count:
                pattern_probes += 1
            if p == p_old:
                out[i] = (p_old, m_old + k)
                return out
        if k == 0:
            return out
        out.append((p, k))
        return out

    def counted_merge_patterns(qs):
        is_final_merge = replay_depth == 0
        count = not (omit_final_merge and is_final_merge)
        acc = []
        for p, k in reversed(qs):
            acc = counted_add_pattern(p, k, acc, count=count)
        return acc

    def counted_replay_source(R, s, src, delta=0):
        nonlocal replay_depth, filter_visits
        replay_depth += 1
        try:
            q, raw_segs, seeds, joins = orig_replay_source(R, s, src, delta=delta)
        finally:
            replay_depth -= 1
        if delta == 0 and q is not None and not omit_root_active_filter:
            # Root-branch active-row filter visits every entry of q once.
            filter_visits += len(q)
        return q, raw_segs, seeds, joins

    with (
        patch.object(oracle, "refine_transport", counted_refine_transport),
        patch.object(oracle, "merge_patterns_lean", counted_merge_patterns),
        patch.object(oracle, "replay_source_counted", counted_replay_source),
    ):
        region, cert, _stats = fn(*args)
    return region, cert, filter_visits, pattern_probes


def load_lines(path):
    cases = {}
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        if not line.strip():
            continue
        obj = json.loads(line)
        name = obj["case"]
        if name in cases:
            raise ValueError(f"duplicate case {name}")
        cases[name] = obj
    if set(cases) != set(CASES):
        raise ValueError(f"case set differs: {set(cases) ^ set(CASES)}")
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_stats", type=Path)
    parser.add_argument("--omit-root-active-filter", action="store_true")
    parser.add_argument("--omit-final-merge", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O")
    data = load_lines(args.lean_stats)
    for name, (root, parents, H, s, m) in CASES.items():
        tree = oracle.RootedTree(len(parents), root, parents)
        inp = tree, H, list(map(Fraction, s)), m
        results = []
        for mode, fn in (
            ("one", oracle.solve_orbit_opt_cert_single_pass_counted),
            ("two", oracle.solve_orbit_opt_cert_counted),
        ):
            reg, cert, fvisits, pprobes = run_one(
                fn,
                inp,
                omit_root_active_filter=args.omit_root_active_filter,
                omit_final_merge=args.omit_final_merge,
            )
            results.append((reg, cert, fvisits, pprobes))
            for field, expected in (
                ("replayFilterVisits", fvisits),
                ("replayPatternProbes", pprobes),
            ):
                actual = data[name][mode].get(field)
                if type(actual) is not int or actual < 0 or actual != expected:
                    raise ValueError(f"{name}/{mode}/{field}: Lean={actual!r}, Python={expected}")
        (r1, c1, f1, p1), (r2, c2, f2, p2) = results
        compatible = sum(H[v] for v in tree.children(root)) == m
        if r1 != r2 or c1 != c2:
            raise ValueError(f"{name}: one/two results differ")
        if (not compatible or r1.kind == "emptyQ") and (f1 or f2 or p1 or p2):
            raise ValueError(f"{name}: expected zero replay counts on {r1.kind}")
        if f1 != f2 or p1 != p2:
            raise ValueError(f"{name}: expected (F, F), got filter=({f1},{f2}) probes=({p1},{p2})")
        print(f"{name}: filter=({f1},{f2}) probes=({p1},{p2})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
