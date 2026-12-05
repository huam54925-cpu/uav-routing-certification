"""Exact single-group sibling-leaf compression and sparse lifting.

See docs/PACKAGE_B_LEAF_MERGE.md. Counts are never expanded into individual routes.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
from time import perf_counter_ns

from tree_budget_fast import Instance, decode_records, export, natural, orbit, solve


def checked_patterns(I, patterns):
    """Validate natural coordinates, coalesce equal rows, and check exact feasibility."""
    counts = Counter()
    for row, count in patterns:
        row = tuple(row)
        if (len(row) != I.tree.n or not natural(count) or count == 0
                or not all(natural(v) for v in row)):
            raise ValueError('invalid sparse natural row/count')
        counts[row] += count
    result = list(counts.items())
    if not orbit.check_certificate(I.tree, I.H, I.m, I.s, I.T, result):
        raise ValueError('certificate does not verify for the supplied instance')
    return result


@dataclass(frozen=True)
class LeafMerge:
    original: Instance
    compressed: Instance
    leaves: tuple[int, ...]
    # All merged old vertices map to z; the inverse selects the first leaf.
    old_to_new: tuple[int, ...]
    new_to_old: tuple[int, ...]
    z: int

    def project_row(self, row):
        projected = [row[v] for v in self.new_to_old]
        projected[self.z] = sum(row[v] for v in self.leaves)
        return tuple(projected)

    def project(self, patterns):
        patterns = checked_patterns(self.original, patterns)
        return checked_patterns(self.compressed,
                                ((self.project_row(row), a) for row, a in patterns))

    def restore(self, patterns):
        patterns = checked_patterns(self.compressed, patterns)
        initial_count = len(patterns)
        residual = self.leaves[-1]
        rows = []
        for source, a in patterns:
            row = [0] * self.original.tree.n
            for j, v in enumerate(self.new_to_old):
                if j != self.z:
                    row[v] = source[j]
            row[residual] = source[self.z]
            rows.append((tuple(row), a))
        for x in self.leaves[:-1]:
            remaining = self.original.H[x]
            split = []
            for row, a in rows:
                q = row[residual]
                take = min(remaining, a*q)
                remaining -= take
                h, b = divmod(take, a)
                for count, value in ((a-b, h), (b, h+1)):
                    if count:
                        new = list(row)
                        new[x], new[residual] = value, q-value
                        split.append((tuple(new), count))
            if remaining:
                raise ValueError('insufficient residual capacity')
            # At most one old row class straddles the allocation boundary.
            if len(split) > len(rows) + 1:
                raise AssertionError('binary split exceeded its sparse bound')
            rows = split
        result = checked_patterns(self.original, rows)
        if len(result) > initial_count + len(self.leaves) - 1:
            raise AssertionError('lift exceeded r+d-1')
        return result


def merge_leaves(I, leaves):
    leaves = tuple(leaves)
    if (len(leaves) < 2 or len(set(leaves)) != len(leaves)
            or any(not natural(v) or v >= I.tree.n for v in leaves)):
        raise ValueError('select at least two distinct valid vertices')
    parent = I.tree.parent[leaves[0]]
    if parent == I.tree.root or any(
            v == I.tree.root or I.tree.parent[v] != parent or I.tree.children(v)
            for v in leaves):
        raise ValueError('selected vertices must be structural leaves of one non-root parent')
    weights = [I.tree.linear_weight(I.s, v) for v in leaves]
    if any(w != weights[0] for w in weights):
        raise ValueError('selected leaves have different exact effective fees')
    removed = set(leaves[1:])
    kept = tuple(v for v in range(I.tree.n) if v not in removed)
    positions = {v: j for j, v in enumerate(kept)}
    z = positions[leaves[0]]
    old_to_new = tuple(z if v in removed else positions[v] for v in range(I.tree.n))
    H = [I.H[v] for v in kept]
    H[z] = sum(I.H[v] for v in leaves)
    compressed = Instance.read(dict(root=positions[I.tree.root], m=I.m,
        parents=[positions[I.tree.parent[v]] for v in kept], H=H,
        s=[str(I.s[v]) for v in kept], T=str(I.T)))
    return LeafMerge(I, compressed, leaves, old_to_new, kept, z)


def solve_merged(I, leaves, method='hybrid-retry', seconds=2, max_vars=200_000):
    """Same solver on the smaller instance; only original-instance bits leave this API."""
    start = perf_counter_ns()
    merge = merge_leaves(I, leaves)
    built = perf_counter_ns()
    result = solve(merge.compressed, method, seconds, max_vars)
    solved = perf_counter_ns()
    stats = dict(compress_ns=built-start, solve_ns=solved-built,
                 restore_ns=0, export_ns=0, vertices_before=I.tree.n,
                 vertices_after=merge.compressed.tree.n)
    if result['status'] == 'feasible':
        source = [(tuple(row), a) for a, row in decode_records(merge.compressed.tree.n, result['y'])]
        restored = merge.restore(source)
        lifted = perf_counter_ns()
        answer = export(I, restored, result['path'])
        end = perf_counter_ns()
        stats.update(restore_ns=lifted-solved, export_ns=end-lifted,
                     compressed_patterns=len(source), restored_patterns=len(restored))
    else:
        answer = dict(result)
    answer['merge_stats'] = stats
    return answer


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('instance', type=Path)
    ap.add_argument('--leaves', type=int, nargs='+', required=True)
    ap.add_argument('--method', choices=['hybrid','hybrid-retry','hybrid-plain','ordered','plain','c-replay'],
                    default='hybrid-retry')
    ap.add_argument('--seconds', type=float, default=2)
    ap.add_argument('--max-vars', type=int, default=200000)
    args = ap.parse_args()
    I = Instance.read(json.loads(args.instance.read_text(encoding='utf-8')))
    print(json.dumps(solve_merged(I, args.leaves, args.method, args.seconds, args.max_vars)))


if __name__ == '__main__':
    main()
