"""Round 22 local cross-check. Run beside check_package_c_oracle.py (or put it on PYTHONPATH).
Read a fresh 10-line JSONL produced by the two measured Lean entries' stats mode.
"""
import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

import check_package_c_oracle as oracle
from run_c4_round18_bench import CASES


def comparison(left, right, omit_mismatch=False):
    pairs = 0
    for a, b in zip(left, right):
        if a != b:
            return False, pairs + int(not omit_mismatch)
        pairs += 1
    return len(left) == len(right), pairs


def run_one(fn, args, omit_mismatch=False):
    probes = entries = sum_min = 0

    def scan(key, seen):
        nonlocal probes, entries, sum_min
        for n, old in enumerate(seen, 1):
            probes += 1
            equal, count = comparison(key, old, omit_mismatch)
            entries += count
            sum_min += min(len(key), len(old))
            if equal:
                return True, n
        return False, len(seen)

    with patch.object(oracle, "seen_probe", scan):
        region, cert, stats = fn(*args)
    if stats.dedup_probes != probes or entries > sum_min:
        raise ValueError(f"scan totals disagree: probes={probes}, entries={entries}, sum_min={sum_min}")
    return region, cert, entries, probes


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
    parser.add_argument("--omit-first-mismatch", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O")
    data = load_lines(args.lean_stats)
    for name, (root, parents, H, s, m) in CASES.items():
        tree = oracle.RootedTree(len(parents), root, parents)
        inp = tree, H, list(map(Fraction, s)), m
        results = []
        for mode, fn in (("one", oracle.solve_orbit_opt_cert_single_pass_counted),
                         ("two", oracle.solve_orbit_opt_cert_counted)):
            reg, cert, entries, probes = run_one(fn, inp, args.omit_first_mismatch)
            results.append((reg, cert, entries))
            for field, expected in (("keyEntryPairs", entries), ("dedupProbes", probes)):
                actual = data[name][mode].get(field)
                if type(actual) is not int or actual < 0 or actual != expected:
                    raise ValueError(f"{name}/{mode}/{field}: Lean={actual!r}, Python={expected}")
        (r1, c1, e1), (r2, c2, e2) = results
        compatible = sum(H[v] for v in tree.children(root)) == m
        if r1 != r2 or c1 != c2 or (not compatible and (e1 or e2)):
            raise ValueError(f"{name}: result or early-return counts differ")
        if e2 != (e1 if r1.kind == "emptyQ" else 2 * e1):
            raise ValueError(f"{name}: one={e1} two={e2} region={r1.kind}")
        print(f"{name}: one={e1} two={e2}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

