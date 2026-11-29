#!/usr/bin/env python3
"""Check #26 forward counters on the ten Round 18 inputs. No Lean build or timing run."""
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



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paired-results", type=Path,
                        help="read a full Round 18 paired-results.json instead of running the Python oracle")
    parser.add_argument("--output", type=Path, required=True, help="local JSON report")
    args = parser.parse_args()
    if args.paired_results and args.output.resolve() == args.paired_results.resolve():
        parser.error("choose a report path different from the input archive")
    if not args.paired_results and not __debug__:
        parser.error("Python oracle checks require assertions; run without -O")

    report = {"source": "round18_archive" if args.paired_results else "python_oracle",
              "utc": datetime.now(timezone.utc).isoformat(), "cases": {}, "errors": []}
    here = Path(__file__).resolve().parent
    report["source_sha256"] = {
        p: hashlib.sha256((here / p).read_bytes()).hexdigest()
        for p in ("check_c4_forward.py", "run_c4_round18_bench.py", "check_package_c_oracle.py")
    }
    try:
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
                report["cases"][name] = result
                if result["mismatched_fields"]:
                    report["errors"].append(f"{name}: {', '.join(result['mismatched_fields'])}")
            except (AssertionError, KeyError, TypeError, ValueError) as exc:
                report["errors"].append(f"{name}: {type(exc).__name__}: {exc}")
    except (OSError, ValueError, KeyError, TypeError) as exc:
        report["errors"].append(str(exc))
    report["status"] = "FAIL" if report["errors"] else "PASS"
    write_report(args.output, report)
    print(f"{report['status']} | {len(report['cases'])}/{len(CASES)} cases | {args.output}")
    for error in report["errors"]:
        print(error, file=sys.stderr)
    return 1 if report["errors"] else 0


if __name__ == "__main__":
    sys.exit(main())
