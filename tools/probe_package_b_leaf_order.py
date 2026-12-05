"""Untimed Package B sibling-leaf order checks. Run from the cached PR #27 worktree."""
from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import replace
import json
import os
from pathlib import Path
import sys
import tempfile


def leaf_order(instance, weights):
    """Permute only positive-demand, nonnegative-weight leaf slots of each non-root parent."""
    tree = instance.tree
    parents = {tree.parent[v] for v in instance.order[1:]}
    slots = defaultdict(list)
    for i, v in enumerate(instance.order[1:], 1):
        p = tree.parent[v]
        if p != tree.root and v not in parents and instance.H[v] > 0 and weights[v] >= 0:
            slots[p].append(i)
    updated = list(instance.order)
    for positions in slots.values():
        nodes = [instance.order[i] for i in positions]
        nodes.sort(key=lambda v: -weights[v])  # stable on equal weights
        for i, v in zip(positions, nodes):
            updated[i] = v
    return tuple(updated)


def hub_case(fees, demands, budget):
    return dict(root=0, m=2, parents=[0, 0] + [1] * len(fees),
                H=[0, 2, *demands], s=[0, 0, *fees], T=budget)


def cases(repo):
    fixture = repo / "verification/fixtures/package_b_holdout_v1.json"
    family = json.loads(fixture.read_text(encoding="utf-8"))["scale_family"]
    sizes = [family["m"] * k for k in family["factors"]]
    if sizes != [3, 6, 24, 96] or len(family["base_rows"]) != 3:
        raise ValueError("the probe expects the four sizes and three row types from PR #27")
    for k in family["factors"]:
        m = k * family["m"]
        data = dict(root=family["root"], parents=family["parents"], s=family["s"],
                    H=[k * h for h in family["H"]], m=m, T=family["optimum"])
        expected_rows = {tuple(row): k for row in family["base_rows"]}
        yield f"scale_m{m}", data, (False, True), expected_rows
    # The original order balances to 6/6. Descending alone reaches 7/5.
    yield "keep_first", hub_case([3, 2, 2, 3, 2], [1] * 5, 6), (True, False), None
    # Both orders force x=2 on each row. A feasible matrix needs x=1 and x=3.
    yield "needs_fallback", hub_case([1, 2], [4, 1], 3), (False, False), None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    repo = parser.parse_args().repo.resolve()
    if not (repo / "verification/fixtures/package_b_holdout_v1.json").is_file():
        parser.error("select the PR #27 worktree containing the held-out fixture")
    sys.path.insert(0, str(repo / "tools"))
    from package_b_local import check_with_a, executable, revision, run_cmd, save_json, tsv
    from tree_budget_fast import Instance, balanced_groups, export, solve

    root = repo / "verification/runs/package-b-order-probe"
    root.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="probe-", dir=root))
    print("Run directory:", out, flush=True)
    pairs, results = [], []
    for name, data, expected, expected_rows in cases(repo):
        instance = Instance.read(data)
        weights = [instance.tree.linear_weight(instance.s, v) for v in range(instance.tree.n)]
        order = leaf_order(instance, weights)
        first = balanced_groups(instance, weights)
        # This diagnostic deliberately observes both orders, even when the first succeeds.
        second = balanced_groups(replace(instance, order=order), weights)
        hits = first is not None, second is not None
        if hits != expected:
            raise ValueError(f"{name}: expected {expected} but observed {hits}")
        if expected_rows is not None:
            if second is None or len(second) != len(expected_rows) or dict(second) != expected_rows:
                raise ValueError(f"{name}: retry did not recover the three specified sparse rows")

        if first is not None:
            result = export(instance, first, "groups")
        elif second is not None:
            result = export(instance, second, "groups_retry")
        else:
            result = solve(instance, "hybrid", seconds=2, max_vars=200_000)
            if result["status"] != "feasible" or result["path"] != "ordered":
                raise ValueError(f"{name}: expected a feasible ordered fallback, "
                                 f"got {result['status']}/{result['path']}")
        if result["x"] != instance.wire():
            raise ValueError(f"{name}: returned witness for a different instance")
        pairs.append((1, result["x"], result["y"]))
        results.append(dict(case=name, first_order=instance.order, alternative_order=order,
                            first_hit=hits[0], alternative_hit=hits[1], path=result["path"],
                            sparse_rows=result["patterns"]))
        print(name, hits, result["path"], result["patterns"], flush=True)

    wires = out / "original-instance-witnesses.tsv"
    wires.write_bytes(tsv(pairs))
    lake = executable("lake")
    run_cmd([lake, "build", "bWireVerify"])
    checker = repo / ".lake/build/bin" / ("bWireVerify.exe" if os.name == "nt" else "bWireVerify")
    receipt = check_with_a([lake, "env", str(checker)], wires, len(pairs), 0, out / "native-a.log")
    save_json(out / "probe.json", dict(source_revision=revision(), cases=results, package_a=receipt))
    print("Results:", out / "probe.json")


if __name__ == "__main__":
    main()
