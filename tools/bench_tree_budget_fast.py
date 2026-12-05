#!/usr/bin/env python3
"""Paired, fixed-budget witness timings. Raw trials and wires go under verification/runs."""
import argparse
from collections import defaultdict
import json
import math
import multiprocessing as mp
from pathlib import Path
import platform
import statistics
import sys
from time import perf_counter_ns

import scipy
from tree_budget_fast import Instance, solve

METHODS = ("hybrid", "plain", "ordered", "c-replay")
OUT = Path(__file__).resolve().parents[1] / "verification/runs/package-b-fast"


def five(m, k, budget=None):
    return dict(root=0, parents=[0, 0, 1, 2, 1], H=[0, m, m, k, (m-1)*k],
                s=[0, 0, 0, 1, 1], m=m, T=k if budget is None else budget)


def high_tree(n, m):
    # One depot branch with a binary tree below its hub. Each edge can serve every route.
    parents = [0, 0] + [v//2 for v in range(2, n)]
    demand = [0, m] + [(1+v%3)*m + v%m for v in range(2, n)]
    fees = [0, 1] + [1+v%4 for v in range(2, n)]
    T = fees[1] + sum((fees[v] + fees[parents[v]]) * ((demand[v]+m-1)//m)
                      for v in range(2, n))
    return dict(root=0, parents=parents, H=demand, s=fees, m=m, T=T)


def tight_two_branches():
    # Each branch has 64 routes and 8 pairs of sibling demands r,64-r.
    # Assign complementary route subsets to attain the exact per-branch average.
    parents, H, s = [0, 0, 0], [0, 64, 64], [0, 0, 0]
    for u in (1, 2):
        for k in range(1, 9):
            r = (7*k+u) % 64
            parents.extend([u,u])
            H.extend([r,64-r])
            s.extend([k,k])
    return dict(root=0, parents=parents, H=H, s=s, m=128, T=36)


def cases():
    jobs = dict(root=0, parents=[0, 0, 1, 1, 1], H=[0, 2, 1, 1, 1], m=2)
    return {"five_2_5": five(2, 5), "five_3_7": five(3, 7),
            "five_3_7_no": five(3, 7, 6),
            "greedy_misses": dict(jobs, s=[0, 0, 1, 1, 2], T=2),
            "indivisible_no": dict(jobs, s=[0, 0, 2, 2, 2], T=3),
            "five_8_65": five(8, 65), "binary_33_64": high_tree(33, 64),
            "tight_35_128": tight_two_branches(), "binary_65_million": high_tree(65, 10**6)}


def worker(channel, case, method, seconds, max_vars):
    with channel:
        try:
            instance = Instance.read(case)
            # A fresh worker and discarded same-method warm-up for every trial.
            solve(Instance.read(five(2, 2)), method, seconds, max_vars)
            channel.send("ready")
            channel.recv()
            start = perf_counter_ns()
            result = solve(instance, method, seconds, max_vars)
            result["elapsed_ns"] = perf_counter_ns() - start
            channel.send(result)
        except RecursionError:
            channel.send({"status": "recursion_limit", "path": method})
        except Exception as exc:
            channel.send({"status": "error", "path": method, "message": repr(exc)})


def trial(case, method, seconds, deadline, max_vars):
    ctx = mp.get_context("spawn")
    parent, child = ctx.Pipe()
    proc = ctx.Process(target=worker, args=(child, case, method, seconds, max_vars))
    proc.start()
    child.close()
    try:
        if not parent.poll(60):
            raise RuntimeError("worker startup exceeded 60 seconds")
        ready = parent.recv()
        if ready != "ready":
            raise RuntimeError(f"warm-up failed: {ready}")
        parent.send("start")
        if parent.poll(deadline):
            return parent.recv()
        return {"status": "wall_limit", "path": method}
    except EOFError:
        return {"status": "worker_exit", "path": method}
    finally:
        parent.close()
        if proc.is_alive():
            proc.terminate()
        proc.join()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--reps", type=int, default=3)
    ap.add_argument("--seconds", type=float, default=2., help="HiGHS search time per call")
    ap.add_argument("--wall", type=float, default=4., help="per-method wall limit after warm-up")
    ap.add_argument("--max-vars", type=int, default=200_000)
    ap.add_argument("--output", type=Path, default=OUT)
    args = ap.parse_args()
    if (args.reps < 1 or not all(math.isfinite(t) and t > 0 for t in (args.seconds, args.wall))
            or args.max_vars < 1):
        ap.error("use positive limits and repetitions")
    args.output.mkdir(parents=True, exist_ok=True)
    bank = cases()
    negatives = {"five_3_7_no", "indivisible_no"}
    with (args.output/"instances.tsv").open("w", encoding="ascii", newline="\n") as out:
        for name, case in bank.items():
            out.write(f"{name}\t{int(name not in negatives)}\t{Instance.read(case).wire()}\n")
    env = dict(python=sys.version, scipy=scipy.__version__, platform=platform.platform(),
               reps=args.reps, solver_seconds=args.seconds, wall=args.wall, max_vars=args.max_vars)
    records = []
    with (args.output/"trials.jsonl").open("w", encoding="utf-8") as log:
        for rep in range(args.reps):
            for i, (name, case) in enumerate(bank.items()):
                for j in range(len(METHODS)):
                    method = METHODS[(rep+i+j) % len(METHODS)]
                    out = trial(case, method, args.seconds, args.wall, args.max_vars)
                    record = dict(case=name, rep=rep, method=method, **out)
                    records.append(record)
                    log.write(json.dumps(record) + "\n")
                    log.flush()
                    print(name, method, out["status"], out.get("elapsed_ns"), flush=True)
                    if out["status"] in ("error", "worker_exit", "rejected_incumbent"):
                        raise RuntimeError(record)
                    expected = name not in negatives
                    if (out["status"] == "feasible" and not expected or
                            out["status"] in ("solver_infeasible", "infeasible_exact",
                                              "infeasible_reference") and expected):
                        raise RuntimeError(f"contradiction with fixture: {record}")
    grouped = defaultdict(list)
    for r in records:
        grouped[(r["case"], r["method"])].append(r)
    summary = []
    for (name, method), rows in grouped.items():
        finished = [r["elapsed_ns"] / 1e6 for r in rows if "elapsed_ns" in r
                    and r["status"] in ("feasible", "infeasible_exact",
                                        "solver_infeasible", "infeasible_reference")]
        summary.append(dict(case=name, method=method, status=[r["status"] for r in rows],
                            path=[r["path"] for r in rows],
                            median_ms=statistics.median(finished) if len(finished)==args.reps else None))
    (args.output/"summary.json").write_text(json.dumps(dict(environment=env, instances=bank,
                                                   summary=summary), indent=2), encoding="utf-8")
    # Direct Lean verifier input. Include a deliberate EOF violation for each distinct pair.
    seen = set()
    with (args.output/"verify.tsv").open("w", encoding="ascii", newline="\n") as out:
        for r in records:
            if r["status"] != "feasible":
                continue
            x, y = r["x"], r["y"]
            if (x,y) not in seen:
                seen.add((x,y))
                out.write(f"1\t{x}\t{y}\n0\t{x}\t{y}0\n")


if __name__ == "__main__":
    main()
