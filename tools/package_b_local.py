#!/usr/bin/env python3
"""Local Package B acceptance. See docs/PACKAGE_B_LOCAL_ACCEPTANCE.md."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import math
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
VERIFY = ROOT / "verification"
FIXTURE = VERIFY / "fixtures/package_b_fast_v1.json"
DEFAULT_OUTPUT = VERIFY / "runs/package-b-local"
BASELINE = "adbdf593341e388b25268ea391bc4e33806ad37b"
INSTANCE_HASH = "1cf8a8aac6b4a2237c3a2a1be58a4bccbe38069e42aca43553ec6cfdb07d2438"
WIRE_HASH = "69afdc314ffecd2b3f72500c390eae71087629543033cc8b647befbe91a4d65d"
HOLDOUT_HASH = "6152f4e2d9be5509e398be2a440f564ed4316b1df03801168a2441357ad194a3"

sys.path.insert(0, str(VERIFY))
import check_fee_tail as reference
from check_tree_budget_paired_parser import certificate


def digest(data):
    return hashlib.sha256(data).hexdigest()


def save_json(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    tmp.replace(path)


def tsv(rows):
    return "".join("\t".join(map(str, fields)) + "\n" for fields in rows).encode("ascii")


def materialize(out, suite="frozen"):
    """Restore the original A controls and the selected benchmark inputs."""
    data = json.loads(FIXTURE.read_text(encoding="ascii"))
    cases = data["instances"]
    wires = {r["name"]: r["x"] for r in cases}
    instances = tsv((r["name"], r["expected"], r["x"]) for r in cases)
    pairs = []
    for record in data["witnesses"]:
        x, y = wires[record["case"]], record["y"]
        pairs.extend([(1, x, y), (0, x, y + "0")])
    corpus = tsv(pairs)
    if (data["baseline"] != BASELINE or digest(instances) != INSTANCE_HASH
            or digest(corpus) != WIRE_HASH):
        raise ValueError("fixed bit strings differ from the original Round 1 corpus")
    parsed = {x: reference.read_instance(x) for x in wires.values()}
    if any(i is None for i in parsed.values()):
        raise ValueError("invalid frozen instance")
    for index, (flag, x, y) in enumerate(pairs, 1):
        case = parsed[x]
        if reference.verifies(case, reference.read_cert(y, len(case.ps))) != bool(flag):
            raise ValueError(f"Python independent replay disagrees at record {index}")
    (out / "instances.tsv").write_bytes(instances)
    (out / "verify.tsv").write_bytes(corpus)
    # These two y's are fully decodable. One violates only the budget, the
    # other only the zero root-coordinate requirement of a witness row.
    x = wires["five_3_7"]
    y = next(y for flag, original, y in pairs if flag and original == x)
    item = parsed[x]
    rows = list(reference.read_cert(y, len(item.ps)))
    count, row = rows[0]
    bad_root = list(row)
    bad_root[item.r] = 1
    rows[0] = (count, bad_root)
    controls = [(0, wires["five_3_7_no"], y), (0, x, certificate(rows))]
    for _, source, cert in controls:
        item = parsed[source]
        decoded = reference.read_cert(cert, len(item.ps))
        if decoded is None or reference.verifies(item, decoded):
            raise ValueError("semantic control should parse and fail a matrix check")
    (out / "semantic-controls.tsv").write_bytes(tsv(controls))
    if suite == "holdout":
        from package_b_holdout import heldout_cases
        cases = heldout_cases(cases)
        targets = tsv((c["name"], c["expected"], c["x"]) for c in cases)
        if digest(targets) != HOLDOUT_HASH:
            raise ValueError("held-out inputs or decision labels differ from version 1")
        (out / "holdout-instances.tsv").write_bytes(targets)
    elif suite != "frozen":
        raise ValueError(f"unknown suite: {suite}")
    return cases


def revision():
    if (ROOT / ".git").exists():
        return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    stamp = ROOT / "SOURCE_REVISION.txt"
    return stamp.read_text(encoding="ascii").strip() if stamp.exists() else "unknown"


def run_cmd(command, **options):
    print("+", subprocess.list2cmdline([str(s) for s in command]), flush=True)
    options.setdefault("check", True)
    return subprocess.run(command, cwd=ROOT, **options)


def check_with_a(command, path, positive, negative, out_log):
    with out_log.open("wb") as log:
        result = run_cmd([*command, str(path)], stdout=log, stderr=subprocess.STDOUT, check=False)
    lines = out_log.read_text(encoding="utf-8", errors="replace").splitlines()
    receipt = (f"Package A checked {positive + negative} wire pairs "
               f"({positive} accepted, {negative} rejected)")
    if result.returncode or not lines or lines[-1] != receipt:
        raise RuntimeError(f"Package A replay failed (exit {result.returncode}). See {out_log}")
    print(receipt, flush=True)
    return receipt


def replay_fixed(command, out, tag):
    return {
        "historical": check_with_a(command, out / "verify.tsv", 17, 17, out / f"{tag}-frozen.log"),
        "semantic_controls": check_with_a(command, out / "semantic-controls.tsv", 0, 2,
                                         out / f"{tag}-semantic.log"),
    }


def executable(name):
    lake = shutil.which(name)
    if lake is None:
        suffix = ".exe" if sys.platform == "win32" else ""
        candidate = Path.home() / ".elan" / "bin" / (name + suffix)
        if candidate.is_file():
            lake = str(candidate)
    if lake is None:
        raise RuntimeError(f"{name} is unavailable; use the local pinned Lean environment")
    return lake


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("stage", choices=["check", "verify", "all"])
    ap.add_argument("--suite", choices=["frozen", "holdout"], default="frozen")
    ap.add_argument("--case", action="append", dest="cases", help="case name; repeat to select several")
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--wall", type=float, default=4.0, help="wall seconds per measured query")
    ap.add_argument("--seconds", type=float, default=2.0, help="MILP search time in seconds")
    ap.add_argument("--max-vars", type=int, default=200_000)
    ap.add_argument("--output-root", type=Path, default=DEFAULT_OUTPUT)
    args = ap.parse_args()
    if (args.reps < 1 or args.max_vars < 1
            or not all(math.isfinite(x) and x > 0 for x in (args.wall, args.seconds))):
        ap.error("use positive finite limits and at least one repetition")

    base = args.output_root.resolve()
    base.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix=datetime.now().strftime("%Y%m%d-%H%M%S-"), dir=base))
    print(f"Local records: {out}", flush=True)
    report = dict(stage=args.stage, suite=args.suite, started_utc=datetime.now(timezone.utc).isoformat(),
                  python=sys.version, platform=platform.platform(), host_cpu=platform.processor(),
                  source_revision=revision(), corpus_baseline=BASELINE, result="running")
    if not report["host_cpu"] and Path("/proc/cpuinfo").is_file():
        report["host_cpu"] = next((line.split(":", 1)[1].strip() for line in
                                   Path("/proc/cpuinfo").read_text().splitlines()
                                   if line.startswith("model name")), "unknown")
    if (ROOT / ".git").exists():
        report["tracked_changes"] = subprocess.check_output(
            ["git", "status", "--porcelain", "-uno"], cwd=ROOT, text=True).splitlines()
    save_json(out / "acceptance.json", report)
    step = "fixed_corpus"
    try:
        cases = materialize(out, args.suite)
        if args.cases:
            known = {c["name"] for c in cases}
            if not set(args.cases) <= known:
                raise ValueError(f"unknown case; available cases are {', '.join(sorted(known))}")
        report["python_reference"] = {"instances": 9, "accepted": 17, "rejected": 17,
                                      "extra_semantic_rejections": 2, "instances_sha256": INSTANCE_HASH,
                                      "verify_sha256": WIRE_HASH}
        print("Python reference: 9 instances, 17 accepted, 17 rejected; both SHA-256 digests match.",
              flush=True)
        if args.suite == "holdout":
            report["holdout"] = dict(instances=len(cases), instances_sha256=HOLDOUT_HASH,
                                     selected=[c["name"] for c in cases if not args.cases or c["name"] in args.cases])
            print(f"Held-out pool: {len(cases)} labeled instances; SHA-256 {HOLDOUT_HASH}", flush=True)
        if args.stage == "check":
            report["result"] = "python_check_complete"
            return 0
        step = "package_a_build"
        lake = executable("lake")
        report["lean_toolchain"] = (ROOT / "lean-toolchain").read_text().strip()
        report["lean_version"] = run_cmd([lake, "env", "lean", "--version"], capture_output=True,
                                         text=True).stdout.strip()
        # The first milestone only requires olean files. Linking native C is independent.
        run_cmd([lake, "build", "+LeanCompletion.UAV.TreeBudgetSparseVerifier"])
        step = "package_a_replay"
        a_driver = [lake, "env", "lean", "--run", "verification/CheckTreeBudgetFastWire.lean"]
        report["package_a"] = replay_fixed(a_driver, out, "lean-a")
        save_json(out / "acceptance.json", report)
        if args.stage == "verify":
            report["result"] = "frozen_package_a_verified"
            return 0

        step = "python_solver_regressions"
        run_cmd([sys.executable, "tools/test_tree_budget_fast.py"])
        run_cmd([sys.executable, "tools/test_package_b_local.py"])
        report["python_solver_regressions"] = "passed"
        step = "native_build"
        run_cmd([lake, "build", "bWireVerify", "bOrbitWire"])
        step = "paired_comparison"
        cmd = [lake, "env", sys.executable, "tools/bench_package_b_native.py",
               str(out), "--suite", args.suite, "--reps", str(args.reps), "--wall", str(args.wall),
               "--seconds", str(args.seconds), "--max-vars", str(args.max_vars)]
        for name in dict.fromkeys(args.cases or []):
            cmd.extend(["--case", name])
        completed = run_cmd(cmd, check=False)
        if not (out / "paired.json").is_file():
            raise RuntimeError(f"comparison stopped before its summary (exit {completed.returncode})")
        summary = json.loads((out / "paired.json").read_text(encoding="utf-8"))
        report["result"] = summary["result"]
        report["fresh_package_a"] = summary["fresh_package_a"]
        if completed.returncode:
            report["failed_step"] = step
        return completed.returncode
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
        report.update(result="failed", failed_step=step, error=str(exc))
        print(f"{step}: {exc}", file=sys.stderr, flush=True)
        return 1
    finally:
        report["finished_utc"] = datetime.now(timezone.utc).isoformat()
        save_json(out / "acceptance.json", report)
        print(f"{report['result']}: {out / 'acceptance.json'}", flush=True)


if __name__ == "__main__":
    raise SystemExit(main())
