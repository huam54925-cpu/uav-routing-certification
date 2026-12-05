#!/usr/bin/env python3
"""Same-host comparison of native Package C and three Python fixed-budget paths.

Use tools/package_b_local.py all to prepare the corpus, build pinned targets and
supply Lake's runtime environment. Each fresh worker receives only instance bits.
"""
from __future__ import annotations

import argparse
import asyncio
from collections import Counter
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import statistics
import sys
from time import perf_counter_ns

from package_b_local import (
    HOLDOUT_HASH, INSTANCE_HASH, ROOT, check_with_a, digest, materialize,
    reference, replay_fixed, save_json, tsv,
)
from check_tree_budget_paired_parser import instance as encode_instance

METHODS = ("hybrid", "plain", "ordered", "native-c")
DECISIONS = {"feasible", "infeasible_exact", "solver_infeasible", "infeasible_reference"}
LIMITS = {"wall_limit", "solver_limit", "size_limit", "numeric_limit", "native_resource_limit"}
# A small feasible case that exercises hybrid MILP fallback. Distinct from all nine targets.
WARM = encode_instance(2, 0, [0, 0, 1, 1, 1], [0, 2, 1, 1, 1], [0, 0, 2, 2, 4],
                       [1] * 5, 4, 1)


def python_worker(method, seconds, max_vars, warm=WARM):
    from tree_budget_fast import Instance, solve
    for i, line in enumerate(sys.stdin):
        x = line.rstrip("\r\n")
        raw = reference.read_instance(x)
        if raw is None or set(x) - {"0", "1"}:
            raise ValueError("invalid Package A instance")
        data = dict(root=raw.r, parents=raw.ps, H=raw.hs, m=raw.m,
                    s=[str(Fraction(a, b)) for a, b in zip(raw.f.nums, raw.f.dens)],
                    T=str(Fraction(raw.f.b, raw.f.q)))
        warmup = i == 0 and x == warm
        result = solve(Instance.read(data), method, 5.0 if warmup else seconds,
                       200_000 if warmup else max_vars)
        y = result.get("y", "-")
        print(result["status"], result["path"], y, sep="\t", flush=True)


def parse_reply(line):
    fields = line.decode("ascii").rstrip("\r\n").split("\t")
    if len(fields) != 3:
        raise ValueError("expected three tab-separated reply fields")
    status, path, y = fields
    if status == "feasible":
        if not y or set(y) - {"0", "1"}:
            raise ValueError("missing or malformed certificate bits")
    elif y != "-":
        raise ValueError("unexpected payload for non-feasible status")
    return dict(status=status, path=path), y


async def exchange(proc, x, seconds):
    wire = x.encode("ascii") + b"\n"

    async def query():
        proc.stdin.write(wire)
        await proc.stdin.drain()
        return await proc.stdout.readline()

    start = perf_counter_ns()
    line = await asyncio.wait_for(query(), seconds)
    end = perf_counter_ns()
    if not line:
        raise EOFError("worker exited before emitting a reply")
    record, y = parse_reply(line)
    record["wall_ns"] = end - start
    return record, y


def valid_witness(x, y):
    item = reference.read_instance(x)
    return item is not None and reference.verifies(item, reference.read_cert(y, len(item.ps)))


async def trial(command, x, wall, log_path, env, *, warm=WARM, expected_warm_path=None):
    """Measure from sending the target bits through receiving the complete reply line."""
    with log_path.open("wb") as err:
        proc = await asyncio.create_subprocess_exec(*command, cwd=ROOT, env=env,
                                                    stdin=asyncio.subprocess.PIPE,
                                                    stdout=asyncio.subprocess.PIPE, stderr=err,
                                                    limit=16 * 1024 * 1024)
        phase = "warmup"
        record, y = {}, "-"
        try:
            warm_result, warm_y = await exchange(proc, warm, 60)
            if warm_result["status"] != "feasible" or not valid_witness(warm, warm_y):
                raise ValueError("warm-up did not return a valid witness")
            if expected_warm_path is not None and warm_result["path"] != expected_warm_path:
                raise ValueError(f"warm-up did not exercise {expected_warm_path}")
            phase = "query"
            record, y = await exchange(proc, x, wall)
        except asyncio.TimeoutError:
            record = {"status": "wall_limit" if phase == "query" else "warmup_timeout"}
        except (EOFError, BrokenPipeError, ConnectionResetError) as exc:
            record = {"status": "worker_exit", "detail": str(exc)}
        except (ValueError, UnicodeError) as exc:
            record = {"status": "protocol_error", "detail": str(exc)}
        finally:
            proc.stdin.close()
            if record.get("status") in ("wall_limit", "warmup_timeout") and proc.returncode is None:
                try:
                    proc.kill()
                except ProcessLookupError:
                    pass
            try:
                trailing, _ = await asyncio.wait_for(proc.communicate(), 2)
                if trailing and "wall_ns" in record:
                    record, y = {"status": "protocol_error", "detail": "extra reply"}, "-"
            except asyncio.TimeoutError:
                if proc.returncode is None:
                    proc.kill()
                await proc.communicate()
                record, y = {"status": "shutdown_timeout"}, "-"
        record.update(phase=phase, exit_code=proc.returncode)
        if expected_warm_path is not None and phase == "query":
            record.update(warmup_path=warm_result["path"], warmup_y=warm_y)
    if proc.returncode and record["status"] not in ("wall_limit", "warmup_timeout"):
        with log_path.open("rb") as log:
            log.seek(max(0, log_path.stat().st_size - 2000))
            tail = log.read().decode("utf-8", errors="replace")
        # An unexplained signal is a crash. Only explicit resource diagnostics qualify.
        windows_stack = (proc.returncode & 0xffffffff) == 0xc00000fd
        diagnosed = windows_stack or any(s in tail.lower() for s in
                                         ("stack overflow", "out of memory", "bad_alloc"))
        native_limit = phase == "query" and command[1:] == ["--worker"] and diagnosed
        status = "native_resource_limit" if native_limit else "worker_exit"
        record.update(status=status, detail=tail or record.get("detail", "abnormal worker exit"))
        y = "-"
    if log_path.stat().st_size == 0:
        log_path.unlink()
    return record, y


def file_hash(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def aggregate(cases, records, reps, checks_ok):
    table = {}
    for case in cases:
        group = {}
        timings = {}
        for method in METHODS:
            rows = [r for r in records if r["case"] == case["name"] and r["method"] == method]
            values = {r["rep"]: r["wall_ns"] for r in rows if r["status"] in DECISIONS
                      and r.get("expected_match") and "wall_ns" in r}
            full = len(values) == reps and (checks_ok or not case.get("expected", True))
            group[method] = dict(statuses=dict(Counter(r["status"] for r in rows)),
                                 median_ms=statistics.median(values.values())/1e6 if full else None)
            if full:
                timings[method] = values
        for method in METHODS[1:]:
            if method in timings and "hybrid" in timings:
                ratios = [timings[method][r]/timings["hybrid"][r] for r in range(reps)]
                group[method]["median_paired_time_over_hybrid"] = statistics.median(ratios)
        table[case["name"]] = group
    return table


def render(summary, out):
    lines = ["# Package B 本机计时", "", f"本轮状态为 `{summary['result']}`。",
             "时间单位为 ms。父进程在发送实例位串前开始计时，收到整行结果时停止。"
             "新进程启动、单次热身、父进程回读和公共 Package A 验证在计时以外。",
             "", "| 实例 | 混合入口 | 普通 MILP | 对称破缺 MILP | 原生 C | 原生 C / 混合（配对） |",
             "|---|---:|---:|---:|---:|---:|"]
    for case, group in summary["cases"].items():
        cells = []
        for method in METHODS:
            row = group[method]
            if row["median_ms"] is None:
                cells.append(", ".join(f"{s} × {n}" for s, n in row["statuses"].items()))
            else:
                cells.append(f"{row['median_ms']:.3f}")
        ratio = group["native-c"].get("median_paired_time_over_hybrid")
        lines.append("| " + " | ".join([case, *cells, f"{ratio:.2f}×" if ratio else "—"]) + " |")
    (out / "LOCAL_RESULTS.md").write_text("\n".join(lines) + "\n", encoding="utf-8")


async def compare(args):
    import numpy
    import scipy
    out = args.output
    cases = materialize(out, args.suite)
    if args.cases:
        known = {r["name"] for r in cases}
        if not set(args.cases) <= known:
            raise ValueError("unknown case selection")
        cases = [r for r in cases if r["name"] in args.cases]
    suffix = ".exe" if os.name == "nt" else ""
    bindir = ROOT / ".lake/build/bin"
    verifier, orbit = (bindir / (n + suffix) for n in ("bWireVerify", "bOrbitWire"))
    if not (verifier.is_file() and orbit.is_file()):
        raise FileNotFoundError("build bWireVerify and bOrbitWire with the pinned Lake project")
    frozen_a = replay_fixed([str(verifier)], out, "native-a")

    env = os.environ.copy()
    env.update(OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1")
    logs = out / "worker-logs"
    logs.mkdir(exist_ok=True)
    records, distinct = [], {}
    with (out / "paired-trials.jsonl").open("w", encoding="utf-8") as rawlog:
        for rep in range(args.reps):
            for i, case in enumerate(cases):
                name, x = case["name"], case["x"]
                for j in range(len(METHODS)):
                    method = METHODS[(rep+i+j) % len(METHODS)]
                    command = ([str(orbit), "--worker"] if method == "native-c" else
                               [sys.executable, str(Path(__file__).resolve()), "--worker", method,
                                "--seconds", str(args.seconds), "--max-vars", str(args.max_vars)])
                    r, y = await trial(command, x, args.wall, logs / f"{rep}-{name}-{method}.log", env)
                    r.update(rep=rep, case=name, method=method, x_sha256=digest(x.encode("ascii")))
                    if r["status"] == "feasible":
                        distinct[(x, y)] = None
                        r["y_sha256"] = digest(y.encode("ascii"))
                        if not valid_witness(x, y):
                            r["status"] = "python_rejected"
                    if r["status"] in DECISIONS:
                        r["expected_match"] = (r["status"] == "feasible") == bool(case["expected"])
                    records.append(r)
                    rawlog.write(json.dumps(r) + "\n")
                    rawlog.flush()
                    print(f"{rep+1}/{args.reps} {name} {method}: {r['status']}", flush=True)

    fresh = out / "fresh-verify.tsv"
    fresh.write_bytes(tsv((1, x, y) for x, y in distinct))
    a_ok, fresh_a = True, "no positive outputs"
    if distinct:
        try:
            fresh_a = check_with_a([str(verifier)], fresh, len(distinct), 0, out / "fresh-a.log")
        except RuntimeError as exc:
            a_ok, fresh_a = False, str(exc)
    errors = [r for r in records if r["status"] not in DECISIONS | LIMITS
              or r.get("expected_match") is False]
    limited = any(r["status"] in LIMITS for r in records)
    native_decided = sum(r["method"] == "native-c" and r.get("expected_match") is True for r in records)
    result = "complete_with_limits" if limited else "complete"
    if not a_ok or errors:
        result = "failed"
    elif native_decided == 0:
        result = "native_comparison_incomplete"
    pool_hash = HOLDOUT_HASH if args.suite == "holdout" else INSTANCE_HASH
    summary = dict(result=result, suite=args.suite, pool_sha256=pool_hash,
                   trials=len(records), native_decisions=native_decided,
                   numpy=numpy.__version__, scipy=scipy.__version__, repetitions=args.reps,
                   warmup_seconds=60, warmup_highs_seconds=5, warmup_max_vars=200_000,
                   wall_seconds=args.wall, highs_seconds=args.seconds, max_vars=args.max_vars,
                   threads={k: env[k] for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS")},
                   executable_sha256={p.name: file_hash(p) for p in (verifier, orbit)},
                   frozen_package_a=frozen_a, fresh_distinct=len(distinct), fresh_package_a=fresh_a,
                   errors=len(errors), cases=aggregate(cases, records, args.reps, a_ok))
    render(summary, out)
    if args.suite == "holdout":
        from package_b_holdout import append_report
        append_report(out, cases, records, summary, METHODS)
    save_json(out / "paired.json", summary)
    return 0 if result.startswith("complete") else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path, nargs="?")
    ap.add_argument("--suite", choices=["frozen", "holdout"], default="frozen")
    ap.add_argument("--worker", choices=METHODS[:3])
    ap.add_argument("--case", dest="cases", action="append")
    ap.add_argument("--seconds", type=float, default=2.0)
    ap.add_argument("--wall", type=float, default=4.0)
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--max-vars", type=int, default=200_000)
    args = ap.parse_args()
    if (args.reps < 1 or args.max_vars < 1 or
            not all(math.isfinite(t) and t > 0 for t in (args.seconds, args.wall))):
        ap.error("limits and repetitions must be positive")
    if args.worker:
        python_worker(args.worker, args.seconds, args.max_vars)
        return 0
    if args.output is None:
        ap.error("use package_b_local.py all, or supply a run directory")
    args.output = args.output.resolve()
    args.output.mkdir(parents=True, exist_ok=True)
    return asyncio.run(compare(args))


if __name__ == "__main__":
    raise SystemExit(main())
