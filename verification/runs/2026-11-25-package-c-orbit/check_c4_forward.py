#!/usr/bin/env python3
"""Check #26 forward counters and optional Round 20 bounds. No Lean build or timing run."""
import argparse
import hashlib
import json
import sys
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
from tempfile import NamedTemporaryFile

import check_package_c_oracle as oracle
from run_c4_round18_bench import CASES

# Only counters for work common to the direct and sourced forward passes.
FIELDS = {
    "seedsRaw": "seeds_raw", "seedsUnique": "seeds_unique",
    "pairCalls": "pair_calls", "tableCalls": "table_calls",
    "tableBranches": "table_branches", "rowEnumStarts": "row_enum_starts",
    "rowCalls": "row_calls", "rowBranches": "row_branches",
    "tablesEmitted": "tables_emitted", "rawA": "raw_a",
    "pairUniqueB": "pair_unique_b", "prefixUniqueD": "prefix_unique_d",
    "canonComps": "canon_comps", "dedupProbes": "dedup_probes",
}


def python_counts(tree, demands, fees, mass):
    region, _, two, one = oracle.assert_solver_k_and_b_laws(
        tree, demands, list(map(Fraction, fees)), mass)
    return region.kind, [{key: getattr(st, attr) for key, attr in FIELDS.items()}
                         for st in (two, one)]


def saved_counts(cases, name):
    case = cases[name]
    stats = case["stats"]
    if case["oracleMatch"] is not True or stats["case"] != name:
        raise ValueError("missing oracle confirmation or mismatched case name")
    return stats["result"]["region"]["kind"], [stats["two"], stats["one"]]


def check_counts(kind, mass_ok, two, one):
    if kind not in ("emptyQ", "allQ", "lower") or (not mass_ok and kind != "emptyQ"):
        raise ValueError(f"inconsistent region {kind!r} for mass_ok={mass_ok}")
    regime = "root_mismatch" if not mass_ok else (
        "compatible_empty" if kind == "emptyQ" else "feasible")
    errors = []
    for key in FIELDS:
        a, b = two[key], one[key]
        if any(type(value) is not int or value < 0 for value in (a, b)):
            raise ValueError(f"{key} must be a nonnegative integer in each mode")
        if regime == "root_mismatch":
            ok = a == b == 0
        elif regime == "compatible_empty":
            ok = a == b
        else:
            ok = a == 2 * b
        if not ok:
            errors.append(key)
    return {"region": kind, "regime": regime, "mismatched_fields": errors,
            "two": {k: two[k] for k in FIELDS}, "one": {k: one[k] for k in FIELDS}}


def write_report(path, report):
    path.parent.mkdir(parents=True, exist_ok=True)
    handle = NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent,
                                prefix=path.name + ".", delete=False)
    tmp = Path(handle.name)
    try:
        with handle:
            json.dump(report, handle, indent=2, ensure_ascii=False, allow_nan=False)
            handle.write("\n")
        tmp.replace(path)
    finally:
        tmp.unlink(missing_ok=True)


def search_levels(branch, depth):
    """Sum of branch**i for 0 <= i < depth, including branch=0 and depth=0."""
    return sum(branch ** i for i in range(depth))


def pair_search_bounds(mass, rows, columns):
    """Counts of recursive entries; rows/columns include zero-marginal axes."""
    leaves = (mass + 1) ** columns
    return (search_levels(leaves, rows + 1),
            search_levels(mass + 1, columns + 1) * search_levels(leaves, rows))


def search_bound_regressions():
    """Legal-table counts alone cannot bound intermediate recursion."""
    old, old_st = oracle.table_choices_counted(lambda a, b: True, [0], [(0, 1)], [1])
    new, new_st = oracle.table_choices_counted(lambda a, b: True, [0, 1], [(0, 1)], [0, 1])
    assert len(old) == len(new) == 1
    assert old_st.table_calls == new_st.table_calls == 2
    assert (old_st.row_calls, new_st.row_calls) == (3, 4)
    assert pair_search_bounds(1, 1, 1)[1] == 3
    assert pair_search_bounds(1, 1, 2)[1] == 7
    for demand in range(4):
        for allowed in (False, True):
            tail = [(True, 2), (False, 1)]
            assert oracle.row_search_calls(demand, [(allowed, 0)] + tail) == (
                1 + oracle.row_search_calls(demand, tail))
    # Exact at zero demand, even when every axis has zero capacity.
    for columns in range(9):
        assert oracle.row_search_calls(0, [(False, 0)] * columns) == columns + 1
    return {"zero_column_tables": [len(old), len(new)],
            "zero_column_row_calls": [old_st.row_calls, new_st.row_calls],
            "zero_column_row_bounds": [3, 7]}


def check_search_bounds(tree, demands, fees, mass, result):
    """Rebuild actual ordered prefixes and sum per-pair budgets over the full tree.

    The right-hand side uses only incoming histogram mass and axis lengths.
    Counted pair calls separately check the formulas, and the accumulated actual
    work must equal the solver report. This also supports the original archive.
    """
    prefixes = []

    def node(v):
        children = [(u, node(u)) for u in tree.children(v)]
        budget = [sum(data[1][i] for _, data in children) for i in range(2)]
        actual = [sum(data[2][i] for _, data in children) for i in range(2)]
        weight = tree.linear_weight(list(map(Fraction, fees)), v)
        raw = [oracle.dist_to_hist_entries_lean(weight, dist) for dist in
               oracle.direct_top_dists(mass, demands[v], tree.parent[v] == tree.root)]
        current = oracle.dedup_by_key(raw, oracle.canon)
        for index, (u, data) in enumerate(children, 1):
            step_budget, step_actual, next_raw = [0, 0], [0, 0], []
            pairs = 0
            for parent in current:
                for child in data[0]:
                    pairs += 1
                    bounds = pair_search_bounds(sum(n for _, n in parent), len(parent), len(child))
                    pkeys, ckeys = [t for t, _ in parent], [t for t, _ in child]
                    tables, stats = oracle.table_choices_counted(
                        oracle.k_in, ckeys, parent, [n for _, n in child])
                    counts = (stats.table_calls, stats.row_calls)
                    assert all(n <= b for n, b in zip(counts, bounds)), (v, index, counts, bounds)
                    for i in range(2):
                        step_budget[i] += bounds[i]
                        step_actual[i] += counts[i]
                    joined = [oracle.table_to_entries(pkeys, ckeys, t) for t in tables]
                    next_raw.extend(oracle.dedup_by_key(joined, oracle.canon))
            current = oracle.dedup_by_key(next_raw, oracle.canon)
            prefixes.append({"vertex": v, "child": u, "prefix": index, "pairs": pairs,
                             "actual": step_actual, "bounds": step_budget})
            for i in range(2):
                budget[i] += step_budget[i]
                actual[i] += step_actual[i]
        return current, budget, actual

    root_children = tree.children(tree.root)
    compatible = sum(demands[u] for u in root_children) == mass
    # Match the real early exit; no hypothetical pass is charged on mismatch.
    root_data = [node(u) for u in root_children] if compatible else []
    budget = [sum(data[1][i] for data in root_data) for i in range(2)]
    actual = [sum(data[2][i] for data in root_data) for i in range(2)]
    two_factor = 2 if result["regime"] == "feasible" else 1
    for i, field in enumerate(("tableCalls", "rowCalls")):
        assert result["one"][field] == actual[i], (field, "single-pass actual")
        assert result["two"][field] == two_factor * actual[i], (field, "two-pass actual")
        assert result["one"][field] <= budget[i], (field, "single-pass bound")
        assert result["two"][field] <= two_factor * budget[i], (field, "two-pass bound")
    return {"units": ["tableCalls", "rowCalls"], "one": budget,
            "two": [two_factor * b for b in budget], "prefixes": prefixes}



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paired-results", type=Path,
                        help="read a full Round 18 paired-results.json instead of running the Python oracle")
    parser.add_argument("--output", type=Path, required=True, help="local JSON report")
    parser.add_argument("--search-bounds", action="store_true",
                        help="also check Round 20 per-pair, prefix and solver call bounds")
    args = parser.parse_args()
    if args.paired_results and args.output.resolve() == args.paired_results.resolve():
        parser.error("choose a report path different from the input archive")
    if (not args.paired_results or args.search_bounds) and not __debug__:
        parser.error("Python oracle checks require assertions; run without -O")

    report = {"source": "round18_archive" if args.paired_results else "python_oracle",
              "utc": datetime.now(timezone.utc).isoformat(), "cases": {}, "errors": []}
    here = Path(__file__).resolve().parent
    report["source_sha256"] = {
        p: hashlib.sha256((here / p).read_bytes()).hexdigest()
        for p in ("check_c4_forward.py", "run_c4_round18_bench.py", "check_package_c_oracle.py")
    }
    if args.search_bounds:
        proof = here / "TreeBudgetC4EntryCalls.lean"
        report["source_sha256"][proof.name] = hashlib.sha256(proof.read_bytes()).hexdigest()
    try:
        if args.search_bounds:
            report["search_bound_regressions"] = search_bound_regressions()
        if args.paired_results:
            data = args.paired_results.read_bytes()
            report["archive_sha256"] = hashlib.sha256(data).hexdigest()
            saved = json.loads(data)["cases"]
        for name, (root, parents, demands, fees, mass) in CASES.items():
            try:
                tree = oracle.RootedTree(len(parents), root, parents)
                mass_ok = sum(demands[u] for u in tree.children(root)) == mass
                if args.paired_results:
                    kind, (two, one) = saved_counts(saved, name)
                else:
                    kind, (two, one) = python_counts(tree, demands, fees, mass)
                result = check_counts(kind, mass_ok, two, one)
                if args.search_bounds:
                    result["search_bounds"] = check_search_bounds(tree, demands, fees, mass, result)
                report["cases"][name] = result
                if result["mismatched_fields"]:
                    report["errors"].append(f"{name}: {', '.join(result['mismatched_fields'])}")
            except (AssertionError, KeyError, TypeError, ValueError) as exc:
                report["errors"].append(f"{name}: {type(exc).__name__}: {exc}")
    except (OSError, AssertionError, ValueError, KeyError, TypeError) as exc:
        report["errors"].append(str(exc))
    report["status"] = "FAIL" if report["errors"] else "PASS"
    write_report(args.output, report)
    print(f"{report['status']} | {len(report['cases'])}/{len(CASES)} cases | {args.output}")
    for error in report["errors"]:
        print(error, file=sys.stderr)
    return 1 if report["errors"] else 0


if __name__ == "__main__":
    sys.exit(main())
