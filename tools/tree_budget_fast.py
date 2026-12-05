#!/usr/bin/env python3
"""Fixed-budget exact-flow tree witness search. See docs/TREE_BUDGET_FAST_SOLVER.md."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

import check_tree_budget_paired_parser as wire
from check_tree_budget_certificate_records import reference as decode_records

C_DIR = Path(__file__).resolve().parents[1] / "verification/runs/2026-11-25-package-c-orbit"
sys.path.insert(0, str(C_DIR))
import check_package_c_oracle as orbit


def natural(x):
    return type(x) is int and x >= 0


def rational(x):
    if type(x) not in (int, str):
        raise ValueError("use an integer or an exact rational string")
    return Fraction(x)


@dataclass(frozen=True)
class Instance:
    tree: orbit.RootedTree
    H: tuple[int, ...]
    s: tuple[Fraction, ...]
    m: int
    T: Fraction
    order: tuple[int, ...]

    @classmethod
    def read(cls, data):
        root, m = data["root"], data["m"]
        parent, H = tuple(data["parents"]), tuple(data["H"])
        s = tuple(map(rational, data["s"]))
        n = len(parent)
        if (not natural(root) or root >= n or not natural(m) or len(H) != n or
                len(s) != n or not all(map(natural, H)) or
                any(not natural(p) or p >= n for p in parent) or parent[root] != root):
            raise ValueError("invalid tree indices, vector lengths or multiplicities")
        tree = orbit.RootedTree(n, root, parent)
        order = [root]
        for v in order:
            order.extend(tree.children(v))
        if len(order) != n:
            raise ValueError("parent cycle outside the root")
        return cls(tree, H, s, m, rational(data["T"]), tuple(order))

    def wire(self):
        return wire.instance(self.m, self.tree.root, self.tree.parent, self.H,
                             [s.numerator for s in self.s], [s.denominator for s in self.s],
                             self.T.numerator, self.T.denominator)


def export(I, patterns, path):
    """Re-read the emitted records and check the decoded witness using C's exact oracle."""
    y = wire.certificate([(count, row) for row, count in patterns])
    raw = decode_records(I.tree.n, y)
    if raw is None or not orbit.check_certificate(
            I.tree, I.H, I.m, I.s, I.T, [(row, count) for count, row in raw]):
        raise ValueError("candidate failed the exact certificate check")
    return {"status": "feasible", "path": path, "patterns": len(raw),
            "x": I.wire(), "y": y}


def balanced_groups(I, weights):
    """Split at most one group per edge. Return a candidate only when every row fits."""
    groups = []  # (number of routes, full pattern, current exact cost)
    for v in I.order[1:]:
        h = I.H[v]
        if not h:
            continue
        parent = I.tree.parent[v]
        if parent == I.tree.root:
            row = [0] * I.tree.n
            row[v] = 1
            groups.append((h, row, weights[v]))
            continue
        eligible = [g for g in groups if g[1][parent]]
        mass = sum(k for k, _, _ in eligible)
        if not mass:
            return None
        quotient, remaining = divmod(h, mass)
        # Give positive extra charges to the cheapest eligible rows first.
        eligible.sort(key=lambda g: g[2], reverse=weights[v] < 0)
        groups = [g for g in groups if not g[1][parent]]
        for k, row, cost in eligible:
            extra = min(k, remaining)
            remaining -= extra
            for size, value in ((extra, quotient + 1), (k - extra, quotient)):
                if size:
                    updated = row.copy()
                    updated[v] = value
                    groups.append((size, updated, cost + weights[v] * value))
    if any(cost > I.T for _, _, cost in groups):
        return None
    return [(tuple(row), k) for k, row, _ in groups]


def sibling_leaf_order(I, weights):
    """Stably reorder eligible sibling leaf slots, leaving all other slots fixed."""
    parents = {I.tree.parent[v] for v in I.order[1:]}
    slots = defaultdict(list)
    for i, v in enumerate(I.order[1:], 1):
        parent = I.tree.parent[v]
        if (parent != I.tree.root and v not in parents
                and I.H[v] > 0 and weights[v] >= 0):
            slots[parent].append(i)
    order = list(I.order)
    for positions in slots.values():
        nodes = sorted((I.order[i] for i in positions), key=lambda v: -weights[v])
        for i, v in zip(positions, nodes):
            order[i] = v
    return tuple(order)


def solve_milp(I, weights, ordered, seconds, max_vars, *, _budget=None):
    mode = "ordered" if ordered else "plain"
    vertices = I.order[1:]
    d = len(vertices)
    count = I.m * d
    if count > max_vars:
        return {"status": "size_limit", "path": mode, "variables": count}
    # Scale exactly before handing the instance to a floating-point backend.
    den = math.lcm(I.T.denominator, *(weights[v].denominator for v in vertices))
    costs = [int(weights[v] * den) for v in vertices]
    rhs = int(I.T * den)
    divisor = math.gcd(*costs) or 1
    costs = [c // divisor for c in costs]
    rhs //= divisor
    if max(abs(rhs), *(abs(c) for c in costs), *(I.H[v] for v in vertices)) > 2**50:
        return {"status": "numeric_limit", "path": mode}

    root = I.tree.root
    children = I.tree.children(root)
    col = {v: j for j, v in enumerate(vertices)}
    lo = np.zeros(count)
    hi = np.tile([min(I.H[v], 1) if I.tree.parent[v] == root else I.H[v]
                  for v in vertices], I.m).astype(float)
    rows, cols, data, lower, upper = [], [], [], [], []

    def add(terms, low, high):
        r = len(lower)
        for j, coefficient in terms:
            if coefficient:
                rows.append(r)
                cols.append(j)
                data.append(coefficient)
        lower.append(low)
        upper.append(high)

    for v in vertices:
        add(((i*d + col[v], 1) for i in range(I.m)), I.H[v], I.H[v])
    for i in range(I.m):
        start = i*d
        add(((start + col[v], 1) for v in children), 1, 1)
        add(((start + j, c) for j, c in enumerate(costs)), -np.inf, rhs)
        for v in vertices:
            parent = I.tree.parent[v]
            if parent != root:
                add([(start + col[v], 1), (start + col[parent], -I.H[v])], -np.inf, 0)

    if ordered:
        # Permute rows first by their unique root child, then by one descendant coordinate.
        branch = {}
        for v in vertices:
            p = I.tree.parent[v]
            branch[v] = v if p == root else branch[p]
        first = 0
        for u in children:
            stop = first + I.H[u]
            pivot = max((v for v in vertices if branch[v] == u and v != u),
                        key=lambda v: I.H[v], default=None)
            for i in range(first, stop):
                lo[i*d + col[u]] = hi[i*d + col[u]] = 1
                if pivot is not None and i > first:
                    j = i*d + col[pivot]
                    add([(j, 1), (j-d, -1)], -np.inf, 0)
            first = stop

    matrix = coo_matrix((data, (rows, cols)), shape=(len(lower), count)).tocsc()
    if _budget is not None:
        seconds = _budget.model_allowance(matrix.shape, len(lo))
        if seconds <= 0:
            return {"status": "solver_limit", "path": mode, "message": "shared MILP budget exhausted"}
    result = milp(np.zeros(count), integrality=np.ones(count), bounds=Bounds(lo, hi),
                  constraints=LinearConstraint(matrix, lower, upper),
                  options={"time_limit": seconds})
    if result.x is not None and np.isfinite(result.x).all():
        pattern_counts = Counter()
        for values in result.x.reshape(I.m, d):
            row = [0] * I.tree.n
            for v, value in zip(vertices, values):
                row[v] = round(float(value))
            if min(row) < 0:
                return {"status": "rejected_incumbent", "path": mode}
            pattern_counts[tuple(row)] += 1
        try:
            return export(I, pattern_counts.items(), mode)
        except ValueError:
            return {"status": "rejected_incumbent", "path": mode}
    status = {1: "solver_limit", 2: "solver_infeasible"}.get(result.status, "solver_error")
    return {"status": status, "path": mode, "message": result.message}


def solve(I, method="hybrid", seconds=5.0, max_vars=200_000, *, fill_leaf=None, max_fill_attempts=1,
          fill_leaves=None, branch_fill_precheck=False, branch_fill_reuse=False,
          root_fallback="ordered", _milp_budget=None, _fallback_ordered=True):
    if method not in ("hybrid", "hybrid-retry", "hybrid-fill", "hybrid-fill-auto", "hybrid-fill-branches",
                      "hybrid-root", "hybrid-plain", "ordered", "plain", "c-replay"):
        raise ValueError("unknown method")
    if not math.isfinite(seconds) or seconds <= 0 or max_vars < 1:
        raise ValueError("invalid MILP limits")
    if root_fallback not in ("ordered", "plain"):
        raise ValueError("root_fallback must be ordered or plain")
    if root_fallback != "ordered" and method != "hybrid-root":
        raise ValueError("root_fallback=plain requires hybrid-root")
    if type(max_fill_attempts) is not int or max_fill_attempts not in (1, 2):
        raise ValueError("max_fill_attempts must be 1 or 2")
    if method != "hybrid-fill-auto" and max_fill_attempts != 1:
        raise ValueError("max_fill_attempts=2 requires hybrid-fill-auto")
    if type(branch_fill_precheck) is not bool:
        raise ValueError("branch_fill_precheck must be a boolean")
    if branch_fill_precheck and method != "hybrid-fill-branches":
        raise ValueError("branch_fill_precheck requires hybrid-fill-branches")
    if type(branch_fill_reuse) is not bool:
        raise ValueError("branch_fill_reuse must be a boolean")
    if branch_fill_reuse and method != "hybrid-fill-branches":
        raise ValueError("branch_fill_reuse requires hybrid-fill-branches")
    if method == "hybrid-fill":
        from tree_budget_leaf_fill import try_leaf_fill, validate_leaf
        validate_leaf(I, fill_leaf)
    elif fill_leaf is not None:
        raise ValueError("fill_leaf requires hybrid-fill")
    if method == "hybrid-fill-branches":
        from tree_budget_branch_fill import try_branch_fill, validate_pair
        fill_leaves = validate_pair(I, fill_leaves)
    elif fill_leaves is not None:
        raise ValueError("fill_leaves requires hybrid-fill-branches")
    if method == "hybrid-root":
        from tree_budget_root import solve_by_root
        return solve_by_root(I, seconds, max_vars, ordered=root_fallback == "ordered")

    def fallback(weights, ordered):
        if _milp_budget is None:
            return solve_milp(I, weights, ordered, seconds, max_vars)
        return _milp_budget.run(I, weights, _fallback_ordered, max_vars)

    if method == "c-replay":
        cert, _ = orbit.solve_orbit_cert(I.tree, I.H, I.s, I.m, I.T)
        if cert is None:
            return {"status": "infeasible_reference", "path": method}
        return export(I, cert, method)
    children = I.tree.children(I.tree.root)
    if sum(I.H[u] for u in children) != I.m:
        return {"status": "infeasible_exact", "path": "root_mass"}
    if not I.m:
        if any(I.H[v] for v in I.order[1:]):
            return {"status": "infeasible_exact", "path": "empty_fleet"}
        return export(I, [], "empty_fleet")
    weights = [I.tree.linear_weight(I.s, v) for v in range(I.tree.n)]
    if method in ("hybrid", "hybrid-retry", "hybrid-fill", "hybrid-fill-auto", "hybrid-fill-branches", "hybrid-plain"):
        # Every route stays in its unique root branch. Its total fee is fixed by H.
        totals = [w*h for w, h in zip(weights, I.H)]
        for v in reversed(I.order[1:]):
            p = I.tree.parent[v]
            if p != I.tree.root:
                if I.H[v] and not I.H[p]:
                    return {"status": "infeasible_exact", "path": "missing_parent"}
                totals[p] += totals[v]
        if any(totals[u] > I.H[u] * I.T for u in children):
            return {"status": "infeasible_exact", "path": "branch_budget"}
        cert = balanced_groups(I, weights)
        if cert is not None:
            return export(I, cert, "groups")
        if method in ("hybrid-retry", "hybrid-fill", "hybrid-fill-auto", "hybrid-fill-branches"):
            order = sibling_leaf_order(I, weights)
            if order != I.order:
                cert = balanced_groups(replace(I, order=order), weights)
                if cert is not None:
                    return export(I, cert, "groups_retry")
        if method == "hybrid-fill-branches":
            cert, details = try_branch_fill(I, fill_leaves, precheck=branch_fill_precheck,
                                           reuse_capacities=branch_fill_reuse)
            if cert is not None:
                return dict(export(I, cert, "branch_fill"), branch_fill=details)
            return dict(fallback(weights, True), branch_fill=details)
        if method in ("hybrid-fill", "hybrid-fill-auto"):
            if method == "hybrid-fill-auto":
                from tree_budget_leaf_fill import select_fill_leaf, select_fill_leaves, try_leaf_fill
                if max_fill_attempts == 1:
                    first = select_fill_leaf(I, weights)
                    candidates = [] if first is None else [first]
                else:
                    candidates = select_fill_leaves(I, weights, limit=max_fill_attempts)
                history = []
                details = dict(leaf=None,reason="no_candidate",attempts=0)
                for selected in candidates:
                    # Each candidate starts independently from the same original instance.
                    cert, attempt = try_leaf_fill(I, selected)
                    history.append(dict(attempt))
                    details = dict(attempt, attempts=len(history))
                    if cert is not None:
                        return dict(export(I, cert, "leaf_fill"), leaf_fill=details, fill_attempts=history)
                return dict(fallback(weights, True),
                            leaf_fill=details, fill_attempts=history)
            cert, details = try_leaf_fill(I, fill_leaf)
            if cert is not None:
                return dict(export(I, cert, "leaf_fill"), leaf_fill=details)
            # A failed fixed grouping says nothing about global feasibility.
            return dict(fallback(weights, True), leaf_fill=details)
    # Retry never changes the instance or column order passed to MILP.
    return fallback(weights, method not in ("plain", "hybrid-plain"))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("instance", type=Path)
    ap.add_argument("--method", choices=["hybrid", "hybrid-retry", "hybrid-fill", "hybrid-fill-auto", "hybrid-fill-branches", "hybrid-plain",
                                        "hybrid-root", "ordered", "plain", "c-replay"], default="hybrid")
    ap.add_argument("--seconds", type=float, default=5.)
    ap.add_argument("--max-vars", type=int, default=200_000)
    ap.add_argument("--root-fallback", choices=("ordered", "plain"), default="ordered",
                    help="final local MILP for hybrid-root (default: ordered)")
    ap.add_argument("--fill-leaf", type=int, help="explicit leaf for hybrid-fill")
    ap.add_argument("--fill-leaves", type=int, nargs=2, help="ordered leaf pair for hybrid-fill-branches")
    ap.add_argument("--branch-fill-precheck", action="store_true",
                    help="check both branch-fill capacities before constructing completion patterns")
    ap.add_argument("--branch-fill-reuse", action="store_true",
                    help="enable precheck and reuse query-local per-original-pattern capacities")
    ap.add_argument("--max-fill-attempts", type=int, choices=(1, 2), default=1,
                    help="candidate limit for hybrid-fill-auto (default: 1)")
    args = ap.parse_args()
    instance = Instance.read(json.loads(args.instance.read_text(encoding="utf-8")))
    print(json.dumps(solve(instance, args.method, args.seconds, args.max_vars, fill_leaf=args.fill_leaf,
                           max_fill_attempts=args.max_fill_attempts, fill_leaves=args.fill_leaves,
                           branch_fill_precheck=args.branch_fill_precheck, branch_fill_reuse=args.branch_fill_reuse,
                           root_fallback=args.root_fallback)))


if __name__ == "__main__":
    main()
