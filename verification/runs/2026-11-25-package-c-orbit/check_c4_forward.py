#!/usr/bin/env python3
"""Check #26 forward counters, optional Round 20 search bounds, and Round 21 seedAuxCalls."""
import argparse
import hashlib
import json
import math
import subprocess
import sys
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
from tempfile import NamedTemporaryFile

import check_package_c_oracle as oracle
from run_c4_round18_bench import CASES

# Only counters for work common to the direct and sourced forward passes (Round 19).
FIELDS = {
    "seedsRaw": "seeds_raw", "seedsUnique": "seeds_unique",
    "pairCalls": "pair_calls", "tableCalls": "table_calls",
    "tableBranches": "table_branches", "rowEnumStarts": "row_enum_starts",
    "rowCalls": "row_calls", "rowBranches": "row_branches",
    "tablesEmitted": "tables_emitted", "rawA": "raw_a",
    "pairUniqueB": "pair_unique_b", "prefixUniqueD": "prefix_unique_d",
    "canonComps": "canon_comps", "dedupProbes": "dedup_probes",
}

# Round 21 expected (one_pass, two_pass) seedAuxCalls across the ten fixed inputs.
EXPECTED_SEED_AUX_CALLS = {
    "depot_only_m0": (0, 0),
    "two_leaves_neg_m2": (0, 0),
    "root_mismatch": (0, 0),
    "hub_order_10_3_m2": (7, 14),
    "hub_order_3_10_m2": (7, 14),
    "dup_rich_uniform_m4": (21, 42),
    "distinct_prime_m4": (21, 42),
    "signed_path_m2": (10, 20),
    "deep_infeasible_hub": (25, 25),
    "join_collision_m3": (27, 54),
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


def enum_top_dists_calls(j: int, r: int, b: int) -> int:
    """Exact Round 21 recurrence C(j, r, b) for enumTopDistsAux entries."""
    if j == 0:
        return 1
    hi = min(r, b // j)
    return 1 + sum(enum_top_dists_calls(j - 1, r - k, b - j * k) for k in range(hi + 1))


def call_with_seed_aux_hook(fn, *args, omit_failed_leaf: bool = False):
    """Count live entries into oracle.enum_top_dists_aux, restoring in finally."""
    orig = oracle.enum_top_dists_aux
    calls = 0

    def wrapped(j: int, r: int, b: int):
        nonlocal calls
        if not (omit_failed_leaf and j == 0 and b != 0):
            calls += 1
        return orig(j, r, b)

    oracle.enum_top_dists_aux = wrapped
    try:
        out = fn(*args)
    finally:
        oracle.enum_top_dists_aux = orig
    return out, calls


def seed_aux_regressions():
    """Round 21 Section 4 directed local regressions on directTopDistsCounted / enumTopDistsAuxCounted."""
    out_ok, c_ok = call_with_seed_aux_hook(lambda: oracle.enum_top_dists_aux(0, 3, 0))
    out_fail, c_fail = call_with_seed_aux_hook(lambda: oracle.enum_top_dists_aux(0, 3, 2))
    assert out_ok == [[(0, 3)]] and c_ok == 1
    assert out_fail == [] and c_fail == 1

    rc_00, c_rc00 = call_with_seed_aux_hook(oracle.direct_top_dists, 0, 0, True)
    assert rc_00 == [[]] and c_rc00 == 0

    rc_gt, c_rcgt = call_with_seed_aux_hook(oracle.direct_top_dists, 2, 5, True)
    assert rc_gt == [] and c_rcgt == 0

    for d in (1, 2, 5):
        dp_m0, c_dpm0 = call_with_seed_aux_hook(oracle.direct_top_dists, 0, d, False)
        assert dp_m0 == [] and c_dpm0 == d + 1 == enum_top_dists_calls(d, 0, d)

    for m in (0, 3):
        dp_d0, c_dpd0 = call_with_seed_aux_hook(oracle.direct_top_dists, m, 0, False)
        assert len(dp_d0) == 1 and c_dpd0 == 1 == enum_top_dists_calls(0, m, 0)

    dp_22, c_dp22 = call_with_seed_aux_hook(oracle.direct_top_dists, 2, 2, False)
    assert dp_22 == [[(1, 2)], [(2, 1), (0, 1)]]
    assert c_dp22 == 7 == enum_top_dists_calls(2, 2, 2)
    assert c_dp22 <= math.comb(2 + 2 + 1, 2) <= search_levels(2 + 1, 2 + 1)

    return {
        "terminal_j0_calls": [c_ok, c_fail],
        "root_child_0_0": {"dists": rc_00, "calls": c_rc00},
        "root_child_d_gt_m": {"dists": rc_gt, "calls": c_rcgt},
        "deep_m0_d5": {"dists": [], "calls": enum_top_dists_calls(5, 0, 5)},
        "deep_m2_d2": {"dists": dp_22, "calls": c_dp22, "binom_bound": math.comb(5, 2)},
    }


def load_lean_cases(raw):
    """Read native stats as JSONL, a single record, or a case-keyed JSON object."""
    text = raw.decode("utf-8-sig")
    try:
        doc = json.loads(text)
    except json.JSONDecodeError as exc:
        if exc.msg != "Extra data":
            raise
        cases = {}
        for line in text.splitlines():
            if not line.strip():
                continue
            record = json.loads(line)
            if not isinstance(record, dict) or not isinstance(record.get("case"), str):
                raise ValueError("Lean JSONL record needs a case name")
            name = record["case"]
            if name in cases:
                raise ValueError(f"duplicate Lean JSONL case: {name}")
            cases[name] = record
        return cases
    if not isinstance(doc, dict):
        raise ValueError("expected a Lean stats object")
    if "case" in doc:
        return {doc["case"]: doc}
    cases = doc.get("cases", doc)
    if not isinstance(cases, dict):
        raise ValueError("Lean cases must be a case-keyed object")
    return cases


def lean_seed_pair(cases, name):
    record = cases[name]
    if not isinstance(record, dict) or record.get("case", name) != name:
        raise ValueError("invalid or mislabeled Lean case record")
    pair = {}
    for mode in ("one", "two"):
        stats = record.get(mode)
        value = stats.get("seedAuxCalls") if isinstance(stats, dict) else None
        if type(value) is not int or value < 0:
            raise ValueError(f"Lean {mode}.seedAuxCalls must be a nonnegative integer")
        pair[mode] = value
    return pair


def check_seed_calls(name, tree, demands, fees, mass, regime, lean_pair=None, omit_failed_leaf=False):
    """Verify seedAuxCalls via live hook, exact recurrence S(R,H,m), universal bounds, and optional Lean JSON."""
    frac_fees = list(map(Fraction, fees))
    deep_vertices = [
        v for v in range(tree.n)
        if v != tree.root and tree.parent[v] != tree.root
    ]
    per_vertex = []
    pass_total = 0
    binom_total = 0
    geom_total = 0
    for v in deep_vertices:
        dv = demands[v]
        cv = enum_top_dists_calls(dv, mass, dv)
        bv = math.comb(mass + dv + 1, dv)
        gv = search_levels(mass + 1, dv + 1)
        assert cv <= bv <= gv, (name, v, cv, bv, gv)
        pass_total += cv
        binom_total += bv
        geom_total += gv
        per_vertex.append({"vertex": v, "demand": dv, "calls": cv,
                           "binom_bound": bv, "geom_bound": gv})

    if regime == "root_mismatch":
        formula_one, formula_two = 0, 0
    elif regime == "compatible_empty":
        formula_one, formula_two = pass_total, pass_total
    else:
        formula_one, formula_two = pass_total, 2 * pass_total

    exp_one, exp_two = EXPECTED_SEED_AUX_CALLS[name]
    (_, _, _), hook_one = call_with_seed_aux_hook(
        oracle.solve_orbit_opt_cert_single_pass_counted, tree, demands, frac_fees, mass,
        omit_failed_leaf=omit_failed_leaf)
    (_, _, _), hook_two = call_with_seed_aux_hook(
        oracle.solve_orbit_opt_cert_counted, tree, demands, frac_fees, mass,
        omit_failed_leaf=omit_failed_leaf)

    errors = []
    if (formula_one, formula_two) != (exp_one, exp_two):
        errors.append(
            f"seedAuxCalls formula mismatch: expected=({exp_one}, {exp_two}), actual=({formula_one}, {formula_two})"
        )
    if hook_one != exp_one:
        errors.append(
            f"seedAuxCalls[one] python_hook mismatch: expected={exp_one}, actual={hook_one}"
        )
    if hook_two != exp_two:
        errors.append(
            f"seedAuxCalls[two] python_hook mismatch: expected={exp_two}, actual={hook_two}"
        )

    if lean_pair is not None:
        for mode, expected in (("one", exp_one), ("two", exp_two)):
            if lean_pair[mode] != expected:
                errors.append(
                    f"seedAuxCalls[{mode}] lean mismatch: expected={expected}, actual={lean_pair[mode]}"
                )

    info = {
        "regime": regime,
        "pass_total_S": pass_total,
        "expected": {"one": exp_one, "two": exp_two},
        "formula": {"one": formula_one, "two": formula_two},
        "python_hook": {"one": hook_one, "two": hook_two},
        "bounds_per_pass": {"binomial": binom_total, "geometric": geom_total},
        "deep_vertices": per_vertex,
        "errors": errors,
    }
    if lean_pair is not None:
        info["lean"] = lean_pair
    return info


def git_head_or_unknown(here: Path) -> str:
    try:
        out = subprocess.run(
            ["git", "rev-parse", "HEAD"], cwd=here, capture_output=True, text=True, check=False
        )
        if out.returncode == 0 and out.stdout.strip():
            return out.stdout.strip()
    except OSError:
        pass
    return "unknown"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paired-results", type=Path,
                        help="read a full Round 18 paired-results.json instead of running the Python oracle")
    parser.add_argument("--output", type=Path, required=True, help="local JSON report")
    parser.add_argument("--search-bounds", action="store_true",
                        help="also check Round 20 per-pair, prefix and solver call bounds")
    parser.add_argument("--seed-calls", action="store_true",
                        help="also check Round 21 seedAuxCalls recurrence, live hook, bounds, and 10-case table")
    parser.add_argument("--lean-stats", type=Path,
                        help="optional JSON of fresh Lean stats outputs (from TreeBudgetC4PairedBench stats) for --seed-calls")
    parser.add_argument("--inject-omit-failed-seed-leaf", action="store_true",
                        help="negative control: omit +1 on failed j=0, b!=0 seed leaf to verify non-zero failure localization")
    args = parser.parse_args()
    if not args.seed_calls and (args.lean_stats or args.inject_omit_failed_seed_leaf):
        parser.error("--lean-stats and --inject-omit-failed-seed-leaf require --seed-calls")
    if args.paired_results and args.output.resolve() == args.paired_results.resolve():
        parser.error("choose a report path different from the input archive")
    if args.lean_stats and args.output.resolve() == args.lean_stats.resolve():
        parser.error("choose a report path different from --lean-stats")
    if (not args.paired_results or args.search_bounds or args.seed_calls) and not __debug__:
        parser.error("Python oracle checks require assertions; run without -O")

    report = {"source": "round18_archive" if args.paired_results else "python_oracle",
              "utc": datetime.now(timezone.utc).isoformat(), "cases": {}, "errors": []}
    here = Path(__file__).resolve().parent
    report["git_head"] = git_head_or_unknown(here)
    report["source_sha256"] = {
        p: hashlib.sha256((here / p).read_bytes()).hexdigest()
        for p in ("check_c4_forward.py", "run_c4_round18_bench.py", "check_package_c_oracle.py")
    }
    if args.search_bounds or args.seed_calls:
        for lean_name in ("TreeBudgetC4EntryStats.lean", "TreeBudgetC4EntryCalls.lean", "TreeBudgetC4PairedBench.lean"):
            proof = here / lean_name
            if proof.exists():
                report["source_sha256"][proof.name] = hashlib.sha256(proof.read_bytes()).hexdigest()
    try:
        if args.search_bounds:
            report["search_bound_regressions"] = search_bound_regressions()
        if args.seed_calls:
            report["seed_aux_regressions"] = seed_aux_regressions()
        lean_cases = None
        if args.lean_stats:
            lean_raw = args.lean_stats.read_bytes()
            report["lean_stats_sha256"] = hashlib.sha256(lean_raw).hexdigest()
            lean_cases = load_lean_cases(lean_raw)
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
                if args.seed_calls:
                    lean_pair = None if lean_cases is None else lean_seed_pair(lean_cases, name)
                    seed_res = check_seed_calls(
                        name, tree, demands, fees, mass, result["regime"],
                        lean_pair=lean_pair,
                        omit_failed_leaf=args.inject_omit_failed_seed_leaf)
                    result["seed_calls"] = seed_res
                    for err in seed_res["errors"]:
                        report["errors"].append(f"{name}: {err}")
                report["cases"][name] = result
                if result["mismatched_fields"]:
                    report["errors"].append(f"{name}: {', '.join(result['mismatched_fields'])}")
            except (AssertionError, KeyError, TypeError, ValueError) as exc:
                report["errors"].append(f"{name}: {type(exc).__name__}: {exc}")
    except (OSError, AssertionError, ValueError, KeyError, TypeError) as exc:
        report["errors"].append(str(exc))
    report["status"] = "FAIL" if report["errors"] else "PASS"
    write_report(path=args.output, report=report)
    if args.seed_calls:
        for name in CASES:
            if name in report["cases"] and "seed_calls" in report["cases"][name]:
                sc = report["cases"][name]["seed_calls"]
                lean_str = "" if "lean" not in sc else f" | lean=({sc['lean']['one']},{sc['lean']['two']})"
                print(
                    f"  {name:<22} regime={sc['regime']:<16} "
                    f"one={sc['python_hook']['one']:>2} two={sc['python_hook']['two']:>2} "
                    f"expected=({sc['expected']['one']:>2},{sc['expected']['two']:>2}){lean_str}"
                )
    print(f"{report['status']} | {len(report['cases'])}/{len(CASES)} cases | {args.output}")
    for error in report["errors"]:
        print(error, file=sys.stderr)
    return 1 if report["errors"] else 0


if __name__ == "__main__":
    sys.exit(main())
