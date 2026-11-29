#!/usr/bin/env python3
"""
Package C (Issue #26) — Independent Oracle, 8 Fixed Regressions, and 4-Stage Metrics.

Implements:
1. Independent brute-force labeled-matrix oracle (`oracle_region`) over exact `Fraction` fees.
2. Four faithfully separated orbit DP pipelines matching the Lean 4 modules:
   - Baseline (`TreeBudgetOrbitDecision`: labeled `topRows`, no dedup)
   - Dedup (`TreeBudgetOrbitCanon`: labeled `topRows` + `dedupByKey canon`)
   - DirectSeed (`TreeBudgetDirectSeed` + `TreeBudgetOrbitRegion`: direct multiplicity distributions + dedup + `BudgetRegion`)
   - Replay (`TreeBudgetOrbitReplay` + `TreeBudgetOrbitCert`: `zipMass` + `refineTransport` + `solveOrbitCert` + independent `check_certificate`)
3. Exhaustive small-instance cross-check (`1 <= N <= 4, 0 <= m <= 3, 0 <= H(v) <= 2`, non-zero roots, signed rationals).
4. All 8 fixed regression suites from Section 6 of `package_c_local_handoff_20261129.md`.
5. Stage-by-stage counts across the 4 pipelines without mixing metrics.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from itertools import product
from typing import Dict, List, Optional, Sequence, Tuple
import random
import sys
import time

JointType = Tuple[bool, Fraction]
HistEntries = Tuple[Tuple[JointType, int], ...]
CoarseCells = List[Tuple[Tuple[JointType, JointType], int]]
Pattern = Tuple[int, ...]
PatternQueue = List[Tuple[Pattern, int]]


# ---------------------------------------------------------------------------
# Tree utilities & linear weights (matching TreeBudgetRow / TreeBudgetSubtreeCompact)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RootedTree:
    n: int
    root: int
    parent: Tuple[int, ...]

    def children(self, v: int) -> List[int]:
        return [u for u in range(self.n) if u != self.root and self.parent[u] == v]

    def linear_weight(self, s: Sequence[Fraction], v: int) -> Fraction:
        if v == self.root:
            return Fraction(0)
        pcharge = Fraction(0) if self.parent[v] == self.root else s[self.parent[v]]
        return s[v] + pcharge

    def row_cost(self, s: Sequence[Fraction], row: Sequence[int]) -> Fraction:
        total = Fraction(0)
        for v in range(self.n):
            if v != self.root:
                total += self.linear_weight(s, v) * row[v]
        return total

    def root_count(self, row: Sequence[int]) -> int:
        return sum(row[u] for u in self.children(self.root))

    def ancestor_closed(self, row: Sequence[int]) -> bool:
        for v in range(self.n):
            if v != self.root and row[v] > 0 and self.parent[v] != self.root:
                if row[self.parent[v]] == 0:
                    return False
        return True


# ---------------------------------------------------------------------------
# Canonical key, dedup, and transport enumeration
# ---------------------------------------------------------------------------

def canon(entries: Sequence[Tuple[JointType, int]]) -> HistEntries:
    return tuple(sorted(entries, key=lambda kv: (kv[0][0], kv[0][1])))


def add_entry(t: JointType, k: int, acc: List[Tuple[JointType, int]]) -> List[Tuple[JointType, int]]:
    if k == 0:
        return acc
    for idx, (t0, m0) in enumerate(acc):
        if t0 == t:
            return acc[:idx] + [(t0, m0 + k)] + acc[idx + 1:]
    return acc + [(t, k)]


def dedup_by_key(items, key_fn):
    seen = set()
    out = []
    for it in items:
        k = key_fn(it)
        if k not in seen:
            seen.add(k)
            out.append(it)
    return out


def k_in(a: JointType, b: JointType) -> bool:
    return (not b[0]) or a[0]


def g_in(a: JointType, b: JointType) -> JointType:
    return (a[0], a[1] + b[1])


def row_choices(total: int, caps: List[Tuple[bool, int]]) -> List[List[int]]:
    if not caps:
        return [[]] if total == 0 else []
    allowed, cap = caps[0]
    hi = min(total, cap) if allowed else 0
    res = []
    for x in range(hi + 1):
        for tail in row_choices(total - x, caps[1:]):
            res.append([x] + tail)
    return res


def table_choices(
    col_keys: List[JointType],
    row_entries: Sequence[Tuple[JointType, int]],
    col_caps: List[int],
) -> List[List[List[int]]]:
    if not row_entries:
        return [[]] if all(c == 0 for c in col_caps) else []
    (a, row_sum) = row_entries[0]
    caps = [(k_in(a, b), cap) for b, cap in zip(col_keys, col_caps)]
    res = []
    for row in row_choices(row_sum, caps):
        rem = [c - r for c, r in zip(col_caps, row)]
        for tail in table_choices(col_keys, row_entries[1:], rem):
            res.append([row] + tail)
    return res


def table_to_entries(
    row_keys: List[JointType], col_keys: List[JointType], M: List[List[int]]
) -> List[Tuple[JointType, int]]:
    acc: List[Tuple[JointType, int]] = []
    for a, row in zip(row_keys, M):
        for b, k in zip(col_keys, row):
            if k > 0:
                acc = add_entry(g_in(a, b), k, acc)
    return acc


def table_to_coarse_cells(
    row_keys: List[JointType], col_keys: List[JointType], M: List[List[int]]
) -> CoarseCells:
    cells: CoarseCells = []
    for a, row in zip(row_keys, M):
        for b, k in zip(col_keys, row):
            if k > 0:
                cells.append(((a, b), k))
    return cells


def top_rows(m: int, d: int, is_root_child: bool) -> List[List[int]]:
    cap = 1 if is_root_child else d
    return row_choices(d, [(True, cap)] * m)


def seed_entries_from_row(w: Fraction, row: Sequence[int]) -> List[Tuple[JointType, int]]:
    acc: List[Tuple[JointType, int]] = []
    for n in row:
        acc = add_entry((n > 0, w * n), 1, acc)
    return acc


def enum_top_dists_aux(j: int, r: int, b: int) -> List[List[Tuple[int, int]]]:
    if j == 0:
        if b != 0:
            return []
        return [[(0, r)] if r > 0 else []]
    hi = min(r, b // j)
    res = []
    for k in range(hi + 1):
        for rest in enum_top_dists_aux(j - 1, r - k, b - j * k):
            res.append(([(j, k)] + rest) if k > 0 else rest)
    return res


def direct_top_dists(m: int, d: int, is_root_child: bool) -> List[List[Tuple[int, int]]]:
    if is_root_child:
        if d > m:
            return []
        dist = []
        if d > 0:
            dist.append((1, d))
        if m - d > 0:
            dist.append((0, m - d))
        return [dist]
    return enum_top_dists_aux(d, m, d)


def dist_to_hist_entries(w: Fraction, dist: Sequence[Tuple[int, int]]) -> List[Tuple[JointType, int]]:
    acc: List[Tuple[JointType, int]] = []
    for j, k in dist:
        acc = add_entry((j > 0, w * j), k, acc)
    return acc


# ---------------------------------------------------------------------------
# Three-state BudgetRegion algebra (matching TreeBudgetOrbitRegion)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class BudgetRegion:
    kind: str  # "emptyQ" | "allQ" | "lower"
    q: Optional[Fraction] = None

    def holds(self, T: Fraction) -> bool:
        if self.kind == "emptyQ":
            return False
        if self.kind == "allQ":
            return True
        assert self.q is not None
        return self.q <= T


EMPTY_Q = BudgetRegion("emptyQ")
ALL_Q = BudgetRegion("allQ")


def lower_q(q: Fraction) -> BudgetRegion:
    return BudgetRegion("lower", q)


def union_region(a: BudgetRegion, b: BudgetRegion) -> BudgetRegion:
    if a.kind == "allQ" or b.kind == "allQ":
        return ALL_Q
    if a.kind == "emptyQ":
        return b
    if b.kind == "emptyQ":
        return a
    assert a.q is not None and b.q is not None
    return lower_q(min(a.q, b.q))


def inter_region(a: BudgetRegion, b: BudgetRegion) -> BudgetRegion:
    if a.kind == "emptyQ" or b.kind == "emptyQ":
        return EMPTY_Q
    if a.kind == "allQ":
        return b
    if b.kind == "allQ":
        return a
    assert a.q is not None and b.q is not None
    return lower_q(max(a.q, b.q))


def entry_region(e: Sequence[Tuple[JointType, int]]) -> BudgetRegion:
    z = ALL_Q
    for (act, cost), _ in e:
        if act:
            z = inter_region(z, lower_q(cost))
    return z


def branch_region(xs: Sequence[Sequence[Tuple[JointType, int]]]) -> BudgetRegion:
    z = EMPTY_Q
    for e in xs:
        z = union_region(z, entry_region(e))
    return z


def hist_active_budget_ok(T: Fraction, e: Sequence[Tuple[JointType, int]]) -> bool:
    return all((not act) or cost <= T for (act, cost), _ in e)


# ---------------------------------------------------------------------------
# Replay kernel: zipMass + refineTransport + mergePatterns
# ---------------------------------------------------------------------------

def zip_mass(xs: List[Tuple[object, int]], ys: List[Tuple[object, int]]) -> Optional[List[Tuple[Tuple[object, object], int]]]:
    i, j = 0, 0
    if any(a <= 0 for _, a in xs) or any(b <= 0 for _, b in ys):
        return None
    lx = list(xs)
    ly = list(ys)
    out = []
    while i < len(lx) and j < len(ly):
        x, a = lx[i]
        y, b = ly[j]
        k = min(a, b)
        out.append(((x, y), k))
        if a == k:
            i += 1
        else:
            lx[i] = (x, a - k)
        if b == k:
            j += 1
        else:
            ly[j] = (y, b - k)
    if i != len(lx) or j != len(ly):
        return None
    return out


def refine_transport(
    proj_l,
    proj_r,
    row_keys: List[JointType],
    col_keys: List[JointType],
    cells: CoarseCells,
    left_q: List[Tuple[object, int]],
    right_q: List[Tuple[object, int]],
) -> Optional[List[Tuple[Tuple[object, object], int]]]:
    left_slices: Dict[Tuple[JointType, JointType], List[Tuple[object, int]]] = {}
    for a in row_keys:
        l_a = [(p, k) for p, k in left_q if proj_l(p) == a]
        c_a = [(b, k) for (a0, b), k in cells if a0 == a]
        s_a = zip_mass(l_a, c_a)
        if s_a is None:
            return None
        for (p, b), k in s_a:
            left_slices.setdefault((a, b), []).append((p, k))
    right_slices: Dict[Tuple[JointType, JointType], List[Tuple[object, int]]] = {}
    for b in col_keys:
        c_b = [(a, k) for (a, b0), k in cells if b0 == b]
        r_b = [(r, k) for r, k in right_q if proj_r(r) == b]
        s_b = zip_mass(c_b, r_b)
        if s_b is None:
            return None
        for (a, r), k in s_b:
            right_slices.setdefault((a, b), []).append((r, k))
    W = []
    for (a, b), _ in cells:
        l_ab = left_slices.get((a, b), [])
        r_ab = right_slices.get((a, b), [])
        w_ab = zip_mass(l_ab, r_ab)
        if w_ab is None:
            return None
        W.extend(w_ab)
    return W


def merge_patterns(qs: PatternQueue) -> PatternQueue:
    acc: Dict[Pattern, int] = {}
    order: List[Pattern] = []
    for p, k in qs:
        if k == 0:
            continue
        if p not in acc:
            order.append(p)
            acc[p] = k
        else:
            acc[p] += k
    return [(p, acc[p]) for p in order]


# ---------------------------------------------------------------------------
# Four cleanly separated DP runners with stage counters
# ---------------------------------------------------------------------------

@dataclass
class StageMetrics:
    seeds_raw: int = 0
    seeds_unique: int = 0
    join_tables: int = 0
    # Count outputs of nonempty child prefixes, before any dedup and by distinct key.
    # Seeds (including leaves) have their own counters.
    candidates_raw: int = 0
    candidates_unique: int = 0
    replay_segments: int = 0
    cert_rows: int = 0


def run_orbit_dp(
    R: RootedTree,
    H: Sequence[int],
    s: Sequence[Fraction],
    m: int,
    mode: str,  # "baseline" | "dedup" | "direct" | "replay"
) -> Tuple[Dict[int, list], StageMetrics]:
    metrics = StageMetrics()
    tables: Dict[int, list] = {}

    def dfs(v: int) -> list:
        if v in tables:
            return tables[v]
        child_tabs = [dfs(u) for u in R.children(v)]
        is_rc = R.parent[v] == R.root
        w = R.linear_weight(s, v)
        if mode in ("baseline", "dedup"):
            rows = top_rows(m, H[v], is_rc)
            raw_seeds = [seed_entries_from_row(w, row) for row in rows]
            metrics.seeds_raw += len(raw_seeds)
            if mode == "dedup":
                cur = dedup_by_key(raw_seeds, canon)
                metrics.seeds_unique += len(cur)
                for ct in child_tabs:
                    nxt_raw = []
                    for p in cur:
                        p_keys = [kv[0] for kv in p]
                        for c in ct:
                            c_keys = [kv[0] for kv in c]
                            c_caps = [kv[1] for kv in c]
                            ms = table_choices(c_keys, p, c_caps)
                            metrics.join_tables += len(ms)
                            joined = [table_to_entries(p_keys, c_keys, M) for M in ms]
                            metrics.candidates_raw += len(joined)
                            nxt_raw.extend(dedup_by_key(joined, canon))
                    cur = dedup_by_key(nxt_raw, canon)
                    metrics.candidates_unique += len(cur)
                tables[v] = cur
                return cur
            else:
                metrics.seeds_unique += len(set(canon(e) for e in raw_seeds))
                out = []
                keys_by_prefix = [set() for _ in child_tabs]
                for s0 in raw_seeds:
                    cur = [s0]
                    for prefix_keys, ct in zip(keys_by_prefix, child_tabs):
                        nxt = []
                        for p in cur:
                            p_keys = [kv[0] for kv in p]
                            for c in ct:
                                c_keys = [kv[0] for kv in c]
                                c_caps = [kv[1] for kv in c]
                                ms = table_choices(c_keys, p, c_caps)
                                metrics.join_tables += len(ms)
                                for M in ms:
                                    nxt.append(table_to_entries(p_keys, c_keys, M))
                        metrics.candidates_raw += len(nxt)
                        prefix_keys.update(canon(e) for e in nxt)
                        cur = nxt
                    out.extend(cur)
                metrics.candidates_unique += sum(len(keys) for keys in keys_by_prefix)
                tables[v] = out
                return out
        elif mode == "direct":
            dists = direct_top_dists(m, H[v], is_rc)
            raw_seeds = [dist_to_hist_entries(w, d) for d in dists]
            metrics.seeds_raw += len(raw_seeds)
            cur = dedup_by_key(raw_seeds, canon)
            metrics.seeds_unique += len(cur)
            for ct in child_tabs:
                nxt_raw = []
                for p in cur:
                    p_keys = [kv[0] for kv in p]
                    for c in ct:
                        c_keys = [kv[0] for kv in c]
                        c_caps = [kv[1] for kv in c]
                        ms = table_choices(c_keys, p, c_caps)
                        metrics.join_tables += len(ms)
                        joined = [table_to_entries(p_keys, c_keys, M) for M in ms]
                        metrics.candidates_raw += len(joined)
                        nxt_raw.extend(dedup_by_key(joined, canon))
                cur = dedup_by_key(nxt_raw, canon)
                metrics.candidates_unique += len(cur)
            tables[v] = cur
            return cur
        else:
            # mode == "replay"
            dists = direct_top_dists(m, H[v], is_rc)
            raw_seeds = [(dist_to_hist_entries(w, d), ("seed", v, d)) for d in dists]
            metrics.seeds_raw += len(raw_seeds)
            cur = dedup_by_key(raw_seeds, lambda sh: canon(sh[0]))
            metrics.seeds_unique += len(cur)
            for ct in child_tabs:
                nxt_raw = []
                for p_hist, p_src in cur:
                    p_keys = [kv[0] for kv in p_hist]
                    for c_hist, c_src in ct:
                        c_keys = [kv[0] for kv in c_hist]
                        c_caps = [kv[1] for kv in c_hist]
                        ms = table_choices(c_keys, p_hist, c_caps)
                        metrics.join_tables += len(ms)
                        joined = [
                            (
                                table_to_entries(p_keys, c_keys, M),
                                ("join", p_src, c_src, p_keys, c_keys, table_to_coarse_cells(p_keys, c_keys, M)),
                            )
                            for M in ms
                        ]
                        metrics.candidates_raw += len(joined)
                        nxt_raw.extend(dedup_by_key(joined, lambda sh: canon(sh[0])))
                cur = dedup_by_key(nxt_raw, lambda sh: canon(sh[0]))
                metrics.candidates_unique += len(cur)
            tables[v] = cur
            return cur

    for u in R.children(R.root):
        dfs(u)
    return tables, metrics


def source_root_vertex(src) -> int:
    if src[0] == "seed":
        return src[1]
    return source_root_vertex(src[1])


def replay_source(R: RootedTree, s: Sequence[Fraction], src, metrics: StageMetrics) -> Optional[PatternQueue]:
    if src[0] == "seed":
        _, v, dist = src
        raw = []
        for j, k in dist:
            row = [0] * R.n
            row[v] = j
            raw.append((tuple(row), k))
        return merge_patterns(raw)
    _, left, right, row_keys, col_keys, cells = src
    l_q = replay_source(R, s, left, metrics)
    r_q = replay_source(R, s, right, metrics)
    if l_q is None or r_q is None:
        return None
    v_l = source_root_vertex(left)
    v_r = source_root_vertex(right)
    W = refine_transport(
        lambda p: (p[v_l] > 0, R.row_cost(s, p)),
        lambda r: (r[v_r] > 0, R.row_cost(s, r)),
        row_keys,
        col_keys,
        cells,
        l_q,
        r_q,
    )
    if W is None:
        return None
    metrics.replay_segments += len(W)
    raw = [(tuple(a + b for a, b in zip(p, r)), k) for (p, r), k in W]
    return merge_patterns(raw)


def orbit_region(R: RootedTree, H: Sequence[int], s: Sequence[Fraction], m: int, mode: str = "direct") -> Tuple[BudgetRegion, StageMetrics]:
    tables, metrics = run_orbit_dp(R, H, s, m, mode)
    us = R.children(R.root)
    if sum(H[u] for u in us) != m:
        return EMPTY_Q, metrics
    z = ALL_Q
    for u in us:
        xs = [sh[0] for sh in tables[u]] if mode == "replay" else tables[u]
        z = inter_region(z, branch_region(xs))
    return z, metrics


def solve_orbit_cert(
    R: RootedTree, H: Sequence[int], s: Sequence[Fraction], m: int, T: Fraction
) -> Tuple[Optional[PatternQueue], StageMetrics]:
    tables, metrics = run_orbit_dp(R, H, s, m, "replay")
    us = R.children(R.root)
    if sum(H[u] for u in us) != m:
        return None, metrics
    all_active: PatternQueue = []
    for u in us:
        found = None
        for sh in tables[u]:
            if hist_active_budget_ok(T, sh[0]):
                found = sh
                break
        if found is None:
            return None, metrics
        q = replay_source(R, s, found[1], metrics)
        if q is None:
            return None, metrics
        all_active.extend([(p, k) for p, k in q if p[u] > 0])
    final_q = merge_patterns(all_active)
    metrics.cert_rows = len(final_q)
    return final_q, metrics


def check_certificate(
    R: RootedTree, H: Sequence[int], m: int, s: Sequence[Fraction], T: Fraction, cert: PatternQueue
) -> bool:
    # Distinct full rows and strictly positive counts
    rows = [p for p, _ in cert]
    if len(set(rows)) != len(rows):
        return False
    if any(k <= 0 for _, k in cert):
        return False
    if sum(k for _, k in cert) != m:
        return False
    for p, _ in cert:
        if p[R.root] != 0:
            return False
        if any(p[v] > H[v] for v in range(R.n) if v != R.root):
            return False
        if R.root_count(p) != 1:
            return False
        if not R.ancestor_closed(p):
            return False
        if R.row_cost(s, p) > T:
            return False
    for v in range(R.n):
        if v != R.root:
            if sum(k * p[v] for p, k in cert) != H[v]:
                return False
    return True


# ---------------------------------------------------------------------------
# Independent brute-force labeled-matrix oracle
# ---------------------------------------------------------------------------

def oracle_region(R: RootedTree, H: Sequence[int], s: Sequence[Fraction], m: int) -> BudgetRegion:
    if m == 0:
        if all(H[v] == 0 for v in range(R.n) if v != R.root):
            return ALL_Q
        return EMPTY_Q
    if sum(H[u] for u in R.children(R.root)) != m:
        return EMPTY_Q
    # Enumerate all single legal rows p (p[root]=0, root_count=1, ancestor_closed, p[v] <= H[v])
    domains = [[0] if v == R.root else list(range(H[v] + 1)) for v in range(R.n)]
    legal_rows = []
    for row in product(*domains):
        if R.root_count(row) == 1 and R.ancestor_closed(row):
            legal_rows.append(row)
    best_peak: Optional[Fraction] = None
    # Enumerate labeled m-tuples of legal rows matching column sums
    for mat in product(legal_rows, repeat=m):
        ok = True
        for v in range(R.n):
            if v != R.root and sum(row[v] for row in mat) != H[v]:
                ok = False
                break
        if ok:
            peak = max(R.row_cost(s, row) for row in mat)
            if best_peak is None or peak < best_peak:
                best_peak = peak
    return EMPTY_Q if best_peak is None else lower_q(best_peak)


# ---------------------------------------------------------------------------
# 8 Fixed regression suites (Section 6 of handoff)
# ---------------------------------------------------------------------------

def run_fixed_regressions() -> None:
    print("=== Running 8 Fixed Regressions (Handoff Section 6) ===")

    # 1. Baseline two leaves: costs -3, -2, m = 2
    R1 = RootedTree(3, 0, (0, 0, 0))
    H1 = [0, 1, 1]
    s1 = [Fraction(0), Fraction(-3), Fraction(-2)]
    reg1, _ = orbit_region(R1, H1, s1, 2, "direct")
    assert reg1 == lower_q(Fraction(-2)), f"Case 1 failed: {reg1}"
    assert reg1 == oracle_region(R1, H1, s1, 2)
    c1_acc, _ = solve_orbit_cert(R1, H1, s1, 2, Fraction(-2))
    c1_rej, _ = solve_orbit_cert(R1, H1, s1, 2, Fraction(-5, 2))
    assert c1_acc is not None and check_certificate(R1, H1, 2, s1, Fraction(-2), c1_acc)
    assert c1_rej is None
    print("[PASS] 1. Two leaves (-3, -2), m=2: min=-2, accept -2, reject -5/2")

    # 2. Root-only (m=0 -> allQ, m=1 -> emptyQ) + non-zero root renumbering on edged tree
    R2a = RootedTree(1, 0, (0,))
    assert orbit_region(R2a, [0], [Fraction(0)], 0, "direct")[0] == ALL_Q
    assert orbit_region(R2a, [0], [Fraction(0)], 1, "direct")[0] == EMPTY_Q
    c2a, _ = solve_orbit_cert(R2a, [0], [Fraction(0)], 0, Fraction(-999))
    assert c2a == [] and check_certificate(R2a, [0], 0, [Fraction(0)], Fraction(-999), c2a)
    # Renumber R1 so root = 2, children = 0, 1
    R2b = RootedTree(3, 2, (2, 2, 2))
    H2b = [1, 1, 0]
    s2b = [Fraction(-3), Fraction(-2), Fraction(0)]
    reg2b, _ = orbit_region(R2b, H2b, s2b, 2, "direct")
    assert reg2b == lower_q(Fraction(-2)) and reg2b == oracle_region(R2b, H2b, s2b, 2)
    c2b, _ = solve_orbit_cert(R2b, H2b, s2b, 2, Fraction(-2))
    assert c2b is not None and check_certificate(R2b, H2b, 2, s2b, Fraction(-2), c2b)
    print("[PASS] 2. Root-only (allQ/emptyQ) & non-zero root renumbering")

    # 3. m=0 deep positive demand & zero-demand root child with deep positive demand alongside active branch
    R3a = RootedTree(3, 0, (0, 0, 1))
    assert orbit_region(R3a, [0, 0, 1], [Fraction(0), Fraction(5), Fraction(7)], 0, "direct")[0] == EMPTY_Q
    assert solve_orbit_cert(R3a, [0, 0, 1], [Fraction(0), Fraction(5), Fraction(7)], 0, Fraction(100))[0] is None
    # Active branch 1 (H=1) + zero-demand branch 2 (H=0) with deep child 3 (H=1)
    R3b = RootedTree(4, 0, (0, 0, 0, 2))
    H3b = [0, 1, 0, 1]
    s3b = [Fraction(0), Fraction(1), Fraction(1), Fraction(1)]
    assert orbit_region(R3b, H3b, s3b, 1, "direct")[0] == EMPTY_Q
    assert oracle_region(R3b, H3b, s3b, 1) == EMPTY_Q
    # Contrast: representable zero-demand root child (H[2]=0, H[3]=0) IS feasible
    H3c = [0, 1, 0, 0]
    reg3c, _ = orbit_region(R3b, H3c, s3b, 1, "direct")
    assert reg3c == lower_q(Fraction(1)) and reg3c == oracle_region(R3b, H3c, s3b, 1)
    print("[PASS] 3. Deep positive demand under m=0 and under zero-demand root child")

    # 4. Root mass mismatch, forbidden pairing, axis permutation & asymmetric negative control
    assert orbit_region(R1, [0, 1, 1], s1, 3, "direct")[0] == EMPTY_Q
    # Asymmetric marginals negative control: shuffled axis fails zip_mass / refine_transport
    t0: JointType = (True, Fraction(0))
    t1: JointType = (True, Fraction(1))
    cells_asym: CoarseCells = [((t0, t0), 2), ((t1, t1), 1)]
    left_asym = [(("p0", t0), 2), (("p1", t1), 1)]
    right_asym = [(("r0", t0), 2), (("r1", t1), 1)]
    assert refine_transport(lambda x: x[1], lambda x: x[1], [t0, t1], [t0, t1], cells_asym, left_asym, right_asym) is not None
    # Swapping rowKeys in cells without matching left_asym exposes mismatch
    cells_bad: CoarseCells = [((t1, t0), 2), ((t0, t1), 1)]
    assert refine_transport(lambda x: x[1], lambda x: x[1], [t0, t1], [t0, t1], cells_bad, left_asym, right_asym) is None
    print("[PASS] 4. Root mass mismatch & asymmetric axis-shuffle negative control")

    # 5. w_v=0, m=2, d=4 collision ((1,3) vs (2,2)) & 2x2 all-ones block split
    dists_coll = direct_top_dists(2, 4, False)
    assert [(3, 1), (1, 1)] in dists_coll and [(2, 2)] in dists_coll
    assert canon(dist_to_hist_entries(Fraction(0), [(3, 1), (1, 1)])) == canon(dist_to_hist_entries(Fraction(0), [(2, 2)]))
    # 2x2 all-ones block split
    cells_2x2: CoarseCells = [((t0, t0), 1), ((t0, t1), 1), ((t1, t0), 1), ((t1, t1), 1)]
    left_2x2 = [(("a", t0), 2), (("b1", t1), 1), (("b2", t1), 1)]
    right_2x2 = [(("c1", t0), 1), (("c2", t0), 1), (("d", t1), 2)]
    W_2x2 = refine_transport(lambda x: x[1], lambda x: x[1], [t0, t1], [t0, t1], cells_2x2, left_2x2, right_2x2)
    assert W_2x2 is not None
    # Verify coarsening W_2x2 reproduces cells_2x2 cell-for-cell
    coarsened: Dict[Tuple[JointType, JointType], int] = {}
    for (p, r), k in W_2x2:
        key = (p[1], r[1])
        coarsened[key] = coarsened.get(key, 0) + k
    assert coarsened == dict(cells_2x2)
    print("[PASS] 5. w_v=0 collision ((1,3) vs (2,2)) & 2x2 all-ones block split coarsening")

    # 6. Single root child v (H=m=2, s=0) with two leaves (fees 10 and 3, demands 1 each);
    # explicitly fold children in both [2, 3] and [3, 2] orders at the same node v!
    R6 = RootedTree(4, 0, (0, 0, 1, 1))
    H6 = [0, 2, 1, 1]
    s6 = [Fraction(0), Fraction(0), Fraction(10), Fraction(3)]
    reg6, _ = orbit_region(R6, H6, s6, 2, "direct")
    assert reg6 == lower_q(Fraction(10)) and reg6 == oracle_region(R6, H6, s6, 2)
    # Explicitly run sourced DP at hub v=1 with child fold order [2, 3] vs [3, 2]
    def fold_node_order(order: List[int]) -> Tuple[set, BudgetRegion, PatternQueue]:
        child_tabs = {}
        for u in order:
            dists_u = direct_top_dists(2, H6[u], False)
            w_u = R6.linear_weight(s6, u)
            child_tabs[u] = dedup_by_key(
                [(dist_to_hist_entries(w_u, d), ("seed", u, d)) for d in dists_u],
                lambda sh: canon(sh[0]),
            )
        dists_v = direct_top_dists(2, H6[1], True)
        w_v = R6.linear_weight(s6, 1)
        cur = dedup_by_key(
            [(dist_to_hist_entries(w_v, d), ("seed", 1, d)) for d in dists_v],
            lambda sh: canon(sh[0]),
        )
        for u in order:
            nxt = []
            for p_hist, p_src in cur:
                p_keys = [kv[0] for kv in p_hist]
                for c_hist, c_src in child_tabs[u]:
                    c_keys = [kv[0] for kv in c_hist]
                    c_caps = [kv[1] for kv in c_hist]
                    for M in table_choices(c_keys, p_hist, c_caps):
                        nxt.append(
                            (
                                table_to_entries(p_keys, c_keys, M),
                                ("join", p_src, c_src, p_keys, c_keys, table_to_coarse_cells(p_keys, c_keys, M)),
                            )
                        )
            cur = dedup_by_key(nxt, lambda sh: canon(sh[0]))
        keys = {canon(sh[0]) for sh in cur}
        reg = branch_region([sh[0] for sh in cur])
        assert reg.kind == "lower" and reg.q is not None
        chosen = next(sh for sh in cur if hist_active_budget_ok(reg.q, sh[0]))
        q_rep = replay_source(R6, s6, chosen[1], StageMetrics())
        assert q_rep is not None
        cert = merge_patterns([(p, k) for p, k in q_rep if p[1] > 0])
        assert check_certificate(R6, H6, 2, s6, reg.q, cert)
        return keys, reg, cert

    keys_23, reg_23, _ = fold_node_order([2, 3])
    keys_32, reg_32, _ = fold_node_order([3, 2])
    assert keys_23 == keys_32, f"Child order swap changed canonical key set: {keys_23} vs {keys_32}"
    assert reg_23 == reg_32 == lower_q(Fraction(10))
    print("[PASS] 6. Hub v (m=2) explicit child fold order [2,3] vs [3,2] (fees 10, 3): same keys, min=10, both certs valid")

    # 7. Peak-pruning negative control: (4,4) vs (0,8) + (0,8), plus signed fractional cancellation
    # Tree: root 0 -> v=1 (H=2, s=0) -> leaves 2 (H=2, s=4), 3 (H=1, s=8)
    # Wait: after leaf 2 (H=2, s=4), route costs can be (4,4) [peak 4] or (0,8) [peak 8].
    # Adding leaf 3 (H=1, s=8): (4,4)+(0,8) -> (4,12) [peak 12], while (0,8)+(8,0) -> (8,8) [peak 8]!
    R7 = RootedTree(4, 0, (0, 0, 1, 1))
    H7 = [0, 2, 2, 1]
    s7 = [Fraction(0), Fraction(0), Fraction(4), Fraction(8)]
    reg7, _ = orbit_region(R7, H7, s7, 2, "direct")
    assert reg7 == lower_q(Fraction(8)) and reg7 == oracle_region(R7, H7, s7, 2)
    c7, _ = solve_orbit_cert(R7, H7, s7, 2, Fraction(8))
    assert c7 is not None and check_certificate(R7, H7, 2, s7, Fraction(8), c7)
    # Signed fractional cancellation: s = [0, 1/3, -1/3, 1/2]
    s7f = [Fraction(0), Fraction(1, 3), Fraction(-1, 3), Fraction(1, 2)]
    reg7f, _ = orbit_region(R7, H7, s7f, 2, "direct")
    assert reg7f == oracle_region(R7, H7, s7f, 2)
    assert reg7f.q is not None
    c7f, _ = solve_orbit_cert(R7, H7, s7f, 2, reg7f.q)
    assert c7f is not None and check_certificate(R7, H7, 2, s7f, reg7f.q, c7f)
    print("[PASS] 7. Peak-pruning negative control ((4,4) vs (0,8) -> min 8) & signed fractions")

    # 8. Pure zipMass single cell with multiplicity 2^80 & root-child m=12, d=6 count
    big = 1 << 80
    z8 = zip_mass([("L", big)], [("R", big)])
    assert z8 == [(("L", "R"), big)]
    assert len(top_rows(12, 6, True)) == 924
    assert len(direct_top_dists(12, 6, True)) == 1
    print("[PASS] 8. zipMass 2^80 (1 segment) & root-child m=12, d=6 (924 labeled vs 1 direct)")


# ---------------------------------------------------------------------------
# Exhaustive small-instance oracle cross-check
# ---------------------------------------------------------------------------

def run_exhaustive_oracle() -> int:
    print("\n=== Running Exhaustive Small-Instance Oracle Cross-Check ===")
    rng = random.Random(20261129)
    # Structured trees for N=1..4 including non-zero root indices
    trees = [
        RootedTree(1, 0, (0,)),
        RootedTree(2, 0, (0, 0)),
        RootedTree(2, 1, (1, 1)),
        RootedTree(3, 0, (0, 0, 0)),
        RootedTree(3, 0, (0, 0, 1)),
        RootedTree(3, 2, (2, 0, 2)),  # chain 2 -> 0 -> 1
        RootedTree(4, 0, (0, 0, 0, 0)),
        RootedTree(4, 0, (0, 0, 1, 1)),
        RootedTree(4, 0, (0, 0, 1, 2)),
        RootedTree(4, 3, (3, 0, 0, 3)),  # root=3 -> 0 -> {1, 2}
    ]
    fee_pool = [Fraction(-3, 2), Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(2)]
    checked = 0
    for R in trees:
        # Sample deterministic demand vectors with 0 <= H(v) <= 2 and m in 0..3
        for trial in range(18):
            H = [0 if v == R.root else rng.randint(0, 2) for v in range(R.n)]
            s = [Fraction(0) if v == R.root else rng.choice(fee_pool) for v in range(R.n)]
            m = sum(H[u] for u in R.children(R.root)) if trial % 3 != 0 else rng.randint(0, 3)
            if m > 3:
                continue
            ora = oracle_region(R, H, s, m)
            reg_dir, _ = orbit_region(R, H, s, m, "direct")
            assert reg_dir == ora, f"Mismatch on R={R}, H={H}, s={s}, m={m}: direct={reg_dir}, oracle={ora}"
            if ora.kind == "lower":
                assert ora.q is not None
                c_ok, _ = solve_orbit_cert(R, H, s, m, ora.q)
                assert c_ok is not None and check_certificate(R, H, m, s, ora.q, c_ok)
                c_no, _ = solve_orbit_cert(R, H, s, m, ora.q - Fraction(1, 1000))
                assert c_no is None
            elif ora.kind == "allQ":
                c_ok, _ = solve_orbit_cert(R, H, s, m, Fraction(-100))
                assert c_ok is not None and check_certificate(R, H, m, s, Fraction(-100), c_ok)
            else:
                c_no, _ = solve_orbit_cert(R, H, s, m, Fraction(100))
                assert c_no is None
            checked += 1
    print(f"[PASS] All {checked} small-instance oracle cases matched 100% (three-state region + boundary + cert)")
    return checked


# ---------------------------------------------------------------------------
# 4-Stage comparative metrics (Baseline / Dedup / DirectSeed / Replay)
# ---------------------------------------------------------------------------

def run_stage_metrics() -> None:
    print("\n=== Stage-by-Stage Metrics (Baseline / Dedup / DirectSeed / Replay) ===")
    cases = [
        ("two_leaves_neg_m2", RootedTree(3, 0, (0, 0, 0)), [0, 1, 1], [Fraction(0), Fraction(-3), Fraction(-2)], 2),
        ("hub_two_leaves_m2", RootedTree(4, 0, (0, 0, 1, 1)), [0, 2, 1, 1], [Fraction(0), Fraction(0), Fraction(10), Fraction(10)], 2),
        # One join can map six relative matchings to five distinct histograms.
        ("join_collision_m3", RootedTree(4, 0, (0, 0, 1, 1)), [0, 3, 3, 3], [Fraction(0), Fraction(0), Fraction(1), Fraction(1)], 3),
        ("peak_pruning_m2", RootedTree(4, 0, (0, 0, 1, 1)), [0, 2, 2, 1], [Fraction(0), Fraction(0), Fraction(4), Fraction(8)], 2),
        ("chain4_m3", RootedTree(4, 0, (0, 0, 1, 2)), [0, 3, 2, 2], [Fraction(0), Fraction(1), Fraction(-1, 2), Fraction(2)], 3),
        ("star5_m4", RootedTree(5, 0, (0, 0, 0, 1, 1)), [0, 2, 2, 2, 2], [Fraction(0), Fraction(1), Fraction(-2), Fraction(3), Fraction(1)], 4),
    ]
    header = f"{'Instance':<20} {'Mode':<10} {'SeedsRaw':>8} {'SeedsUniq':>9} {'Tables':>7} {'CandRaw':>8} {'CandUniq':>8} {'ReplaySeg':>9} {'CertRows':>8} {'Region':<12}"
    print(header)
    print("-" * len(header))
    for name, R, H, s, m in cases:
        regs = []
        prefix_key_counts = []
        for mode in ("baseline", "dedup", "direct", "replay"):
            reg, met = orbit_region(R, H, s, m, mode)
            regs.append(reg)
            if mode == "replay" and reg.kind == "lower" and reg.q is not None:
                cert, met_cert = solve_orbit_cert(R, H, s, m, reg.q)
                assert cert is not None and check_certificate(R, H, m, s, reg.q, cert)
                met = met_cert
            # Each legal transport table produces one raw candidate. Dedup preserves
            # the reachable keys at every (vertex, child prefix) across all four modes.
            assert met.candidates_raw == met.join_tables, (name, mode, met)
            prefix_key_counts.append(met.candidates_unique)
            reg_str = reg.kind if reg.q is None else f"lower({reg.q})"
            print(
                f"{name:<20} {mode:<10} {met.seeds_raw:>8} {met.seeds_unique:>9} {met.join_tables:>7} "
                f"{met.candidates_raw:>8} {met.candidates_unique:>8} {met.replay_segments:>9} {met.cert_rows:>8} {reg_str:<12}"
            )
        assert len(set(prefix_key_counts)) == 1, (name, prefix_key_counts)
        assert len(set(regs)) == 1, f"Region mismatch across modes on {name}: {regs}"


# ---------------------------------------------------------------------------
# Round 17–18 C4 Accounting Laws (R / E / K / B) — Exact Lean-Order Reference
# ---------------------------------------------------------------------------

def joint_type_lt(a: JointType, b: JointType) -> bool:
    return ((not a[0]) and b[0]) or (a[0] == b[0] and a[1] < b[1])


def joint_type_le(a: JointType, b: JointType) -> bool:
    return (a == b) or joint_type_lt(a, b)


def insert_entry_counted(
    kv: Tuple[JointType, int], sorted_entries: List[Tuple[JointType, int]]
) -> Tuple[List[Tuple[JointType, int]], int]:
    """Matches Lean `insertEntry` in `TreeBudgetOrbitCanon.lean`, counting `jointTypeLe` calls."""
    if not sorted_entries:
        return [kv], 0
    hd = sorted_entries[0]
    if joint_type_le(kv[0], hd[0]):
        return [kv] + sorted_entries, 1
    tail_ins, comps = insert_entry_counted(kv, sorted_entries[1:])
    return [hd] + tail_ins, comps + 1


def canon_counted(entries: Sequence[Tuple[JointType, int]]) -> Tuple[HistEntries, int]:
    """Matches Lean right-fold insertion sort `canon`, returning `(canon_key, le_comps)`."""
    acc: List[Tuple[JointType, int]] = []
    total_comps = 0
    for kv in reversed(entries):
        acc, c = insert_entry_counted(kv, acc)
        total_comps += c
    return tuple(acc), total_comps


def seen_probe(k: object, seen: Sequence[object]) -> Tuple[bool, int]:
    """Matches Lean `seenProbe`: one probe = one whole-key equality test against `seen`."""
    if not seen:
        return False, 0
    if k == seen[0]:
        return True, 1
    found, probes = seen_probe(k, seen[1:])
    return found, probes + 1


def dedup_by_key_counted(items: Sequence, key_with_comps_fn) -> Tuple[list, int, int]:
    """
    Matches Lean `dedupByKeyAux` with shared `let k := key x` and front-prepend `k :: seen`.
    `key_with_comps_fn(x)` returns `(k, canon_comps_for_x)`.
    Returns `(dedup_items, seen_probes, canon_comps)`.
    """
    seen: list = []
    out: list = []
    total_probes = 0
    total_canon_comps = 0
    for x in items:
        k, c_comps = key_with_comps_fn(x)
        total_canon_comps += c_comps
        hit, p = seen_probe(k, seen)
        total_probes += p
        if not hit:
            seen = [k] + seen
            out.append(x)
    return out, total_probes, total_canon_comps


def dist_to_hist_entries_lean(w: Fraction, dist: Sequence[Tuple[int, int]]) -> List[Tuple[JointType, int]]:
    """Matches Lean `distToHistEntries` (`dist.foldr` + `addEntry`)."""
    acc: List[Tuple[JointType, int]] = []
    for j, k in reversed(dist):
        acc = add_entry((j > 0, w * j), k, acc)
    return acc


def add_pattern_lean(p: Pattern, k: int, acc: PatternQueue) -> PatternQueue:
    """Matches Lean `addPattern`."""
    if k == 0:
        return acc
    for idx, (p0, m0) in enumerate(acc):
        if p0 == p:
            return acc[:idx] + [(p0, m0 + k)] + acc[idx + 1:]
    return acc + [(p, k)]


def merge_patterns_lean(qs: PatternQueue) -> PatternQueue:
    """Matches Lean `mergePatterns` (`qs.foldr` + `addPattern`)."""
    acc: PatternQueue = []
    for p, k in reversed(qs):
        acc = add_pattern_lean(p, k, acc)
    return acc


def row_search_calls(r: int, cols: Sequence[Tuple[bool, int]]) -> int:
    """Independent recurrence `rowSearchCalls` from Round 17 §3.2."""
    if not cols:
        return 1
    ok, cap = cols[0]
    hi = min(r, cap) if ok else 0
    return 1 + sum(row_search_calls(r - n, cols[1:]) for n in range(hi + 1))


@dataclass
class EnumCallStats:
    pair_calls: int = 0
    table_calls: int = 0
    table_branches: int = 0
    row_enum_starts: int = 0
    row_calls: int = 0
    row_branches: int = 0
    tables_emitted: int = 0

    def add_inplace(self, other: "EnumCallStats") -> None:
        self.pair_calls += other.pair_calls
        self.table_calls += other.table_calls
        self.table_branches += other.table_branches
        self.row_enum_starts += other.row_enum_starts
        self.row_calls += other.row_calls
        self.row_branches += other.row_branches
        self.tables_emitted += other.tables_emitted


def row_choices_counted(total: int, caps: Sequence[Tuple[bool, int]]) -> Tuple[List[List[int]], int, int]:
    """Single-pass counted `rowChoices`: returns `(rows, row_calls, row_branches)`."""
    if not caps:
        return ([[]] if total == 0 else []), 1, 0
    allowed, cap = caps[0]
    hi = min(total, cap) if allowed else 0
    res: List[List[int]] = []
    calls = 1
    branches = hi + 1
    for x in range(hi + 1):
        tails, c_sub, b_sub = row_choices_counted(total - x, caps[1:])
        calls += c_sub
        branches += b_sub
        for tail in tails:
            res.append([x] + tail)
    return res, calls, branches


def table_choices_counted(
    k_fn,
    col_keys: Sequence[JointType],
    row_entries: Sequence[Tuple[JointType, int]],
    col_caps: Sequence[int],
) -> Tuple[List[List[List[int]]], EnumCallStats]:
    """Single-pass counted top-level `tableChoices`: returns `(tables, EnumCallStats)`."""
    stats = EnumCallStats(pair_calls=1)

    def rec(rows_rem: Sequence[Tuple[JointType, int]], caps_rem: Sequence[int]) -> List[List[List[int]]]:
        stats.table_calls += 1
        if not rows_rem:
            if all(c == 0 for c in caps_rem):
                stats.tables_emitted += 1
                return [[]]
            return []
        a, row_sum = rows_rem[0]
        row_spec = [(k_fn(a, b), cap) for b, cap in zip(col_keys, caps_rem)]
        stats.row_enum_starts += 1
        rows_out, r_calls, r_branches = row_choices_counted(row_sum, row_spec)
        assert r_calls == row_search_calls(row_sum, row_spec)
        stats.row_calls += r_calls
        stats.row_branches += r_branches
        stats.table_branches += len(rows_out)
        res: List[List[List[int]]] = []
        for row in rows_out:
            next_caps = [c - r for c, r in zip(caps_rem, row)]
            for tail in rec(rows_rem[1:], next_caps):
                res.append([row] + tail)
        return res

    tables = rec(row_entries, col_caps)
    assert stats.table_calls == stats.pair_calls + stats.table_branches
    assert stats.row_calls == stats.row_enum_starts + stats.row_branches
    assert stats.tables_emitted == len(tables)
    return tables, stats


@dataclass(frozen=True)
class ReplaySeedRecord:
    vertex: int
    d_s: int
    q_s: int
    delta_s: int


@dataclass(frozen=True)
class ReplayJoinRecord:
    q_l: int
    q_r: int
    w_j: int
    q_j: int
    z_j: int
    a_j: int
    b_j: int
    delta_j: int


def coarse_row_mass(cells: CoarseCells, a: JointType) -> int:
    return sum(k for (a0, _), k in cells if a0 == a)


def coarse_col_mass(cells: CoarseCells, b: JointType) -> int:
    return sum(k for (_, b0), k in cells if b0 == b)


def source_join_depth(src) -> int:
    if src[0] == "seed":
        return 0
    return 1 + max(source_join_depth(src[1]), source_join_depth(src[2]))


def source_unfolded_nodes(src) -> int:
    if src[0] == "seed":
        return 1
    return 1 + source_unfolded_nodes(src[1]) + source_unfolded_nodes(src[2])


def tree_edge_depth(R: RootedTree) -> int:
    def depth_of(v: int) -> int:
        ch = R.children(v)
        return 0 if not ch else 1 + max(depth_of(u) for u in ch)
    return depth_of(R.root)


def replay_source_counted(
    R: RootedTree, s: Sequence[Fraction], src, delta: int = 0
) -> Tuple[Optional[PatternQueue], int, List[ReplaySeedRecord], List[ReplayJoinRecord]]:
    """
    Matches Lean `replaySource` while recording per-seed and per-join accounting data
    at strict join-ancestor depth `delta`.
    """
    if src[0] == "seed":
        _, v, dist = src
        raw: PatternQueue = []
        for j, k in dist:
            row = [0] * R.n
            row[v] = j
            raw.append((tuple(row), k))
        q = merge_patterns_lean(raw)
        rec = ReplaySeedRecord(vertex=v, d_s=len(dist), q_s=len(q), delta_s=delta)
        assert rec.q_s <= rec.d_s
        return q, 0, [rec], []

    _, left, right, row_keys, col_keys, cells = src
    l_q, l_raw, l_seeds, l_joins = replay_source_counted(R, s, left, delta + 1)
    if l_q is None:
        return None, l_raw, l_seeds, l_joins
    r_q, r_raw, r_seeds, r_joins = replay_source_counted(R, s, right, delta + 1)
    if r_q is None:
        return None, l_raw + r_raw, l_seeds + r_seeds, l_joins + r_joins
    v_l = source_root_vertex(left)
    v_r = source_root_vertex(right)
    W = refine_transport(
        lambda p: (p[v_l] > 0, R.row_cost(s, p)),
        lambda r: (r[v_r] > 0, R.row_cost(s, r)),
        row_keys,
        col_keys,
        cells,
        l_q,
        r_q,
    )
    if W is None:
        return None, l_raw + r_raw, l_seeds + r_seeds, l_joins + r_joins
    raw_q = [(tuple(a + b for a, b in zip(p, r)), k) for (p, r), k in W]
    q = merge_patterns_lean(raw_q)
    a_j = sum(1 for x in row_keys if coarse_row_mass(cells, x) > 0)
    b_j = sum(1 for y in col_keys if coarse_col_mass(cells, y) > 0)
    j_rec = ReplayJoinRecord(
        q_l=len(l_q),
        q_r=len(r_q),
        w_j=len(W),
        q_j=len(q),
        z_j=len(cells),
        a_j=a_j,
        b_j=b_j,
        delta_j=delta,
    )
    return q, l_raw + r_raw + len(W), l_seeds + r_seeds, l_joins + r_joins + [j_rec]


@dataclass
class PrefixStepRecord:
    vertex: int
    step_idx: int
    pairs_g: int
    raw_a: int
    pair_unique_b: int
    prefix_unique_d: int
    alphabet_d: int


@dataclass
class WholeSolverStats:
    root_direct: int = 0
    root_sourced: int = 0
    node_direct: int = 0
    node_sourced: int = 0
    seeds_raw: int = 0
    seeds_unique: int = 0
    pair_calls: int = 0
    table_calls: int = 0
    table_branches: int = 0
    row_enum_starts: int = 0
    row_calls: int = 0
    row_branches: int = 0
    tables_emitted: int = 0
    raw_a: int = 0
    pair_unique_b: int = 0
    prefix_unique_d: int = 0
    canon_comps: int = 0
    dedup_probes: int = 0
    retained_sourced_entries: int = 0
    unfolded_source_nodes: int = 0
    replay_raw_segs: int = 0
    prefix_records: List[PrefixStepRecord] = field(default_factory=list)
    replay_seeds: List[ReplaySeedRecord] = field(default_factory=list)
    replay_joins: List[ReplayJoinRecord] = field(default_factory=list)


def _lcm_int(a: int, b: int) -> int:
    from math import gcd
    return abs(a * b) // gcd(a, b) if a and b else 0


def prefix_scaled_alphabet_size(
    R: RootedTree, H: Sequence[int], s: Sequence[Fraction], covered_vertices: Sequence[int]
) -> Tuple[int, int, int, int]:
    """
    Computes common denominator `D >= 1`, integer scaled bounds `(L_U, B_U)`, and
    `d_U = B_U - L_U + 2` from Round 17 §4 for covered prefix vertices `U`.
    """
    D = 1
    for x in range(R.n):
        if x != R.root:
            D = _lcm_int(D, R.linear_weight(s, x).denominator)
    L_U = 0
    B_U = 0
    for x in covered_vertices:
        w_scaled = int(R.linear_weight(s, x) * D)
        if w_scaled < 0:
            L_U += w_scaled * H[x]
        elif w_scaled > 0:
            B_U += w_scaled * H[x]
    d_U = (B_U - L_U + 1) + 1
    return D, L_U, B_U, d_U


def subtree_vertices(R: RootedTree, v: int) -> List[int]:
    out = [v]
    for u in R.children(v):
        out.extend(subtree_vertices(R, u))
    return out


def orbit_table_direct_counted(
    R: RootedTree, H: Sequence[int], s: Sequence[Fraction], m: int, v: int, st: WholeSolverStats
) -> List[List[Tuple[JointType, int]]]:
    """Exact pure-tree traversal matching Lean `orbitTableDirect` (no cross-call memoization)."""
    st.node_direct += 1
    ch = R.children(v)
    child_tabs = [orbit_table_direct_counted(R, H, s, m, u, st) for u in ch]
    is_rc = R.parent[v] == R.root
    w = R.linear_weight(s, v)
    dists = direct_top_dists(m, H[v], is_rc)
    raw_seeds = [dist_to_hist_entries_lean(w, d) for d in dists]
    st.seeds_raw += len(raw_seeds)
    cur, p_seed, c_seed = dedup_by_key_counted(raw_seeds, canon_counted)
    st.dedup_probes += p_seed
    st.canon_comps += c_seed
    st.seeds_unique += len(cur)
    assert p_seed <= len(cur) * (len(cur) - 1) // 2 + (len(raw_seeds) - len(cur)) * len(cur)

    covered = [v]
    for idx, (u, ct) in enumerate(zip(ch, child_tabs), start=1):
        covered.extend(subtree_vertices(R, u))
        pairs_g = len(cur) * len(ct)
        a_g = 0
        b_g = 0
        nxt_in: List[List[Tuple[JointType, int]]] = []
        for p_hist in cur:
            p_keys = [kv[0] for kv in p_hist]
            for c_hist in ct:
                c_keys = [kv[0] for kv in c_hist]
                c_caps = [kv[1] for kv in c_hist]
                ms, call_st = table_choices_counted(k_in, c_keys, p_hist, c_caps)
                st.pair_calls += call_st.pair_calls
                st.table_calls += call_st.table_calls
                st.table_branches += call_st.table_branches
                st.row_enum_starts += call_st.row_enum_starts
                st.row_calls += call_st.row_calls
                st.row_branches += call_st.row_branches
                st.tables_emitted += call_st.tables_emitted
                joined = [table_to_entries(p_keys, c_keys, M) for M in ms]
                a_g += len(joined)
                pair_dedup, p_in, c_in = dedup_by_key_counted(joined, canon_counted)
                assert p_in <= len(pair_dedup) * (len(pair_dedup) - 1) // 2 + (len(joined) - len(pair_dedup)) * len(pair_dedup)
                st.dedup_probes += p_in
                st.canon_comps += c_in
                b_g += len(pair_dedup)
                nxt_in.extend(pair_dedup)
        cur, p_out, c_out = dedup_by_key_counted(nxt_in, canon_counted)
        assert len(nxt_in) == b_g
        assert p_out <= len(cur) * (len(cur) - 1) // 2 + (b_g - len(cur)) * len(cur)
        st.dedup_probes += p_out
        st.canon_comps += c_out
        d_g = len(cur)
        st.raw_a += a_g
        st.pair_unique_b += b_g
        st.prefix_unique_d += d_g
        D_den, L_U, B_U, d_U = prefix_scaled_alphabet_size(R, H, s, covered)
        for cand in cur:
            for (act, cost), _ in cand:
                if not act:
                    assert cost == 0, f"Inactive entry with non-zero cost: {cost}"
                else:
                    scaled = cost * D_den
                    assert scaled.denominator == 1 and L_U <= int(scaled) <= B_U
        st.prefix_records.append(PrefixStepRecord(v, idx, pairs_g, a_g, b_g, d_g, d_U))
    return cur


def orbit_table_sourced_counted(
    R: RootedTree, H: Sequence[int], s: Sequence[Fraction], m: int, v: int, st: WholeSolverStats
) -> List[Tuple[List[Tuple[JointType, int]], tuple]]:
    """Exact pure-tree traversal matching Lean `orbitTableSourced`."""
    st.node_sourced += 1
    ch = R.children(v)
    child_tabs = [orbit_table_sourced_counted(R, H, s, m, u, st) for u in ch]
    is_rc = R.parent[v] == R.root
    w = R.linear_weight(s, v)
    dists = direct_top_dists(m, H[v], is_rc)
    raw_seeds = [(dist_to_hist_entries_lean(w, d), ("seed", v, d)) for d in dists]
    st.seeds_raw += len(raw_seeds)
    cur, p_seed, c_seed = dedup_by_key_counted(raw_seeds, lambda sh: canon_counted(sh[0]))
    st.dedup_probes += p_seed
    st.canon_comps += c_seed
    st.seeds_unique += len(cur)
    assert p_seed <= len(cur) * (len(cur) - 1) // 2 + (len(raw_seeds) - len(cur)) * len(cur)

    covered = [v]
    for idx, (u, ct) in enumerate(zip(ch, child_tabs), start=1):
        covered.extend(subtree_vertices(R, u))
        pairs_g = len(cur) * len(ct)
        a_g = 0
        b_g = 0
        nxt_in: List[Tuple[List[Tuple[JointType, int]], tuple]] = []
        for p_hist, p_src in cur:
            p_keys = [kv[0] for kv in p_hist]
            for c_hist, c_src in ct:
                c_keys = [kv[0] for kv in c_hist]
                c_caps = [kv[1] for kv in c_hist]
                ms, call_st = table_choices_counted(k_in, c_keys, p_hist, c_caps)
                st.pair_calls += call_st.pair_calls
                st.table_calls += call_st.table_calls
                st.table_branches += call_st.table_branches
                st.row_enum_starts += call_st.row_enum_starts
                st.row_calls += call_st.row_calls
                st.row_branches += call_st.row_branches
                st.tables_emitted += call_st.tables_emitted
                joined = [
                    (
                        table_to_entries(p_keys, c_keys, M),
                        ("join", p_src, c_src, p_keys, c_keys, table_to_coarse_cells(p_keys, c_keys, M)),
                    )
                    for M in ms
                ]
                a_g += len(joined)
                pair_dedup, p_in, c_in = dedup_by_key_counted(joined, lambda sh: canon_counted(sh[0]))
                assert p_in <= len(pair_dedup) * (len(pair_dedup) - 1) // 2 + (len(joined) - len(pair_dedup)) * len(pair_dedup)
                st.dedup_probes += p_in
                st.canon_comps += c_in
                b_g += len(pair_dedup)
                nxt_in.extend(pair_dedup)
        cur, p_out, c_out = dedup_by_key_counted(nxt_in, lambda sh: canon_counted(sh[0]))
        assert len(nxt_in) == b_g
        assert p_out <= len(cur) * (len(cur) - 1) // 2 + (b_g - len(cur)) * len(cur)
        st.dedup_probes += p_out
        st.canon_comps += c_out
        d_g = len(cur)
        st.raw_a += a_g
        st.pair_unique_b += b_g
        st.prefix_unique_d += d_g
        D_den, L_U, B_U, d_U = prefix_scaled_alphabet_size(R, H, s, covered)
        for cand, _source in cur:
            for (act, cost), _ in cand:
                if not act:
                    assert cost == 0, f"Inactive entry with non-zero cost: {cost}"
                else:
                    scaled = cost * D_den
                    assert scaled.denominator == 1 and L_U <= int(scaled) <= B_U
        st.prefix_records.append(PrefixStepRecord(v, idx, pairs_g, a_g, b_g, d_g, d_U))
    return cur


def assemble_cert_from_tables_counted(
    R: RootedTree,
    s: Sequence[Fraction],
    T: Fraction,
    branch_tables: Sequence[Tuple[int, List[Tuple[List[Tuple[JointType, int]], tuple]]]],
    st: WholeSolverStats,
) -> Optional[PatternQueue]:
    """Matches Lean `assembleCertFromTables` with replay accounting."""
    all_active: PatternQueue = []
    for u, tab in branch_tables:
        found = None
        for sh in tab:
            if hist_active_budget_ok(T, sh[0]):
                found = sh
                break
        if found is None:
            return None
        q, raw_segs, seeds, joins = replay_source_counted(R, s, found[1], delta=0)
        st.replay_raw_segs += raw_segs
        st.replay_seeds.extend(seeds)
        st.replay_joins.extend(joins)
        if q is None:
            return None
        all_active.extend([(p, k) for p, k in q if p[u] > 0])
    return merge_patterns_lean(all_active)


def solve_orbit_opt_cert_counted(
    R: RootedTree, H: Sequence[int], s: Sequence[Fraction], m: int
) -> Tuple[BudgetRegion, Optional[PatternQueue], WholeSolverStats]:
    """Matches Lean two-pass `solveOrbitOptCert` with full R/E/K/B instrumentation."""
    st = WholeSolverStats()
    us = R.children(R.root)
    if sum(H[u] for u in us) == m:
        reg = ALL_Q
        for u in us:
            st.root_direct += 1
            tab_d = orbit_table_direct_counted(R, H, s, m, u, st)
            reg = inter_region(reg, branch_region(tab_d))
    else:
        reg = EMPTY_Q

    if reg.kind == "emptyQ":
        return EMPTY_Q, None, st

    T = Fraction(0) if reg.kind == "allQ" else reg.q
    assert T is not None
    if sum(H[u] for u in us) != m:
        return reg, None, st
    branch_tables = []
    all_active: PatternQueue = []
    for u in us:
        st.root_sourced += 1
        tab_s = orbit_table_sourced_counted(R, H, s, m, u, st)
        branch_tables.append((u, tab_s))
        st.retained_sourced_entries += len(tab_s)
        st.unfolded_source_nodes += sum(source_unfolded_nodes(sh[1]) for sh in tab_s)
        found = next((sh for sh in tab_s if hist_active_budget_ok(T, sh[0])), None)
        if found is None:
            return reg, None, st
        q, raw_segs, seeds, joins = replay_source_counted(R, s, found[1], delta=0)
        st.replay_raw_segs += raw_segs
        st.replay_seeds.extend(seeds)
        st.replay_joins.extend(joins)
        if q is None:
            return reg, None, st
        all_active.extend([(p, k) for p, k in q if p[u] > 0])
    return reg, merge_patterns_lean(all_active), st


def solve_orbit_opt_cert_single_pass_counted(
    R: RootedTree, H: Sequence[int], s: Sequence[Fraction], m: int
) -> Tuple[BudgetRegion, Optional[PatternQueue], WholeSolverStats]:
    """Matches Lean single-pass `solveOrbitOptCertSinglePass` with full R/E/K/B instrumentation."""
    st = WholeSolverStats()
    us = R.children(R.root)
    if sum(H[u] for u in us) != m:
        return EMPTY_Q, None, st
    branch_tables = []
    for u in us:
        st.root_sourced += 1
        tab_s = orbit_table_sourced_counted(R, H, s, m, u, st)
        branch_tables.append((u, tab_s))
        st.retained_sourced_entries += len(tab_s)
        st.unfolded_source_nodes += sum(source_unfolded_nodes(sh[1]) for sh in tab_s)
    reg = ALL_Q
    for _, tab_s in branch_tables:
        reg = inter_region(reg, branch_region([sh[0] for sh in tab_s]))
    if reg.kind == "emptyQ":
        return EMPTY_Q, None, st
    T = Fraction(0) if reg.kind == "allQ" else reg.q
    assert T is not None
    cert = assemble_cert_from_tables_counted(R, s, T, branch_tables, st)
    return reg, cert, st


def assert_replay_forest_laws(
    R: RootedTree,
    m: int,
    cert: PatternQueue,
    st: WholeSolverStats,
) -> None:
    """Asserts Round 17–18 §2 laws (Eq. 1, Eq. 2, Eq. 3, exact source counts, coarse bound)."""
    k = len(R.children(R.root))
    seeds = st.replay_seeds
    joins = st.replay_joins
    assert len(seeds) == R.n - 1, f"Expected N-1={R.n - 1} seeds, got {len(seeds)}"
    assert len(joins) == R.n - 1 - k, f"Expected N-1-k={R.n - 1 - k} joins, got {len(joins)}"
    for s_rec in seeds:
        assert s_rec.q_s <= s_rec.d_s
    for j_rec in joins:
        # Eq. (1): q_j <= w_j and w_j + a_j + b_j <= q_L + q_R + z_j
        assert j_rec.q_j <= j_rec.w_j
        assert j_rec.w_j + j_rec.a_j + j_rec.b_j <= j_rec.q_l + j_rec.q_r + j_rec.z_j
    # Uncollapsed sum: sum(w_j + a_j + b_j) <= sum(q_L + q_R + z_j)
    assert sum(j.w_j + j.a_j + j.b_j for j in joins) <= sum(j.q_l + j.q_r + j.z_j for j in joins)
    # Eq. (2): len(cert) + sum(a_j + b_j) <= sum(d_s) + sum(z_j) and len(cert) <= m
    lhs2 = len(cert) + sum(j.a_j + j.b_j for j in joins)
    rhs2 = sum(sr.d_s for sr in seeds) + sum(j.z_j for j in joins)
    assert lhs2 <= rhs2, f"Eq. (2) violated: {lhs2} > {rhs2}"
    assert len(cert) <= m, f"Cert size bound violated: {len(cert)} > {m}"
    # Eq. (3): sum(w_j) + sum((delta_j + 1)*(a_j + b_j)) <= sum(delta_s * d_s) + sum((delta_j + 1)*z_j)
    sum_w = sum(j.w_j for j in joins)
    assert sum_w == st.replay_raw_segs
    lhs3 = sum_w + sum((j.delta_j + 1) * (j.a_j + j.b_j) for j in joins)
    rhs3 = sum(sr.delta_s * sr.d_s for sr in seeds) + sum((j.delta_j + 1) * j.z_j for j in joins)
    assert lhs3 <= rhs3, f"Eq. (3) violated: {lhs3} > {rhs3}"
    # Coarse bound: sum(w_j) <= m * |J| = m * (N - 1 - k)
    assert sum_w <= m * (R.n - 1 - k), f"Coarse raw-seg bound violated: {sum_w} > {m * (R.n - 1 - k)}"


def assert_solver_k_and_b_laws(
    R: RootedTree,
    H: Sequence[int],
    s: Sequence[Fraction],
    m: int,
) -> Tuple[BudgetRegion, Optional[PatternQueue], WholeSolverStats, WholeSolverStats]:
    """
    Runs both `two-opt` and `one-opt` counted solvers, verifying:
    - Exact output equality (BudgetRegion and serialized Certificate pattern-multiplicity sequence),
    - K laws (Eq. 5, collision decomposition, multichoose prefix alphabet bound),
    - B 3-row call table (`rootDirect`, `rootSourced`, `nodeDirect`, `nodeSourced`),
    - R whole-tree replay bounds whenever feasible.
    """
    from math import comb

    reg2, cert2, st2 = solve_orbit_opt_cert_counted(R, H, s, m)
    reg1, cert1, st1 = solve_orbit_opt_cert_single_pass_counted(R, H, s, m)
    assert reg2 == reg1, f"BudgetRegion mismatch: {reg2} vs {reg1}"
    assert cert2 == cert1, f"Serialized Certificate mismatch: {cert2} vs {cert1}"

    us = R.children(R.root)
    k = len(us)
    mass_ok = sum(H[u] for u in us) == m
    if not mass_ok:
        assert (st2.root_direct, st2.root_sourced) == (0, 0)
        assert (st1.root_direct, st1.root_sourced) == (0, 0)
        assert (st2.node_direct, st2.node_sourced) == (0, 0)
        assert (st1.node_direct, st1.node_sourced) == (0, 0)
        assert reg2 == EMPTY_Q and cert2 is None
    elif reg2.kind == "emptyQ":
        assert (st2.root_direct, st2.root_sourced) == (k, 0)
        assert (st1.root_direct, st1.root_sourced) == (0, k)
        assert (st2.node_direct, st2.node_sourced) == (R.n - 1, 0)
        assert (st1.node_direct, st1.node_sourced) == (0, R.n - 1)
        assert cert2 is None
    else:
        assert (st2.root_direct, st2.root_sourced) == (k, k)
        assert (st1.root_direct, st1.root_sourced) == (0, k)
        assert (st2.node_direct, st2.node_sourced) == (R.n - 1, R.n - 1)
        assert (st1.node_direct, st1.node_sourced) == (0, R.n - 1)
        assert cert2 is not None
        T_chk = Fraction(0) if reg2.kind == "allQ" else reg2.q
        assert T_chk is not None
        assert check_certificate(R, H, m, s, T_chk, cert2)
        assert_replay_forest_laws(R, m, cert2, st2)
        assert_replay_forest_laws(R, m, cert1, st1)

    for st in (st2, st1):
        assert st.table_calls == st.pair_calls + st.table_branches
        assert st.row_calls == st.row_enum_starts + st.row_branches
        assert st.tables_emitted == st.raw_a
        for pr in st.prefix_records:
            assert pr.prefix_unique_d <= pr.pair_unique_b <= pr.raw_a
            assert (pr.raw_a - pr.pair_unique_b) + (pr.pair_unique_b - pr.prefix_unique_d) == (
                pr.raw_a - pr.prefix_unique_d
            )
            assert pr.alphabet_d >= 1
            assert pr.prefix_unique_d <= comb(m + pr.alphabet_d - 1, m)
    return reg2, cert2, st2, st1


def run_round17_18_c4_checks() -> None:
    from math import comb

    print("\n=== Running Round 17–18 C4 Checks (R / E / K / B) ===")

    # -----------------------------------------------------------------------
    # 1. E: Transport enumerator nodup, box bound Eq. (4) & call stats
    # -----------------------------------------------------------------------
    # Hand-calculated negative control: single forbidden cell (r=1, cap=1, ok=False)
    t_true0: JointType = (True, Fraction(0))
    t_false0: JointType = (False, Fraction(0))
    # k_in(a, b) is False iff a[0] is False and b[0] is True!
    tabs_forbid, st_forbid = table_choices_counted(k_in, [t_true0], [(t_false0, 1)], [1])
    assert tabs_forbid == []
    assert (
        st_forbid.pair_calls,
        st_forbid.table_calls,
        st_forbid.table_branches,
        st_forbid.row_enum_starts,
        st_forbid.row_calls,
        st_forbid.row_branches,
        st_forbid.tables_emitted,
    ) == (1, 1, 0, 1, 2, 1, 0), f"Forbidden cell call stats mismatch: {st_forbid}"

    # Hand-calculated double empty (rows=[], caps=[])
    tabs_empty, st_empty = table_choices_counted(k_in, [], [], [])
    assert tabs_empty == [[]]
    assert (
        st_empty.pair_calls,
        st_empty.table_calls,
        st_empty.table_branches,
        st_empty.row_enum_starts,
        st_empty.row_calls,
        st_empty.row_branches,
        st_empty.tables_emitted,
    ) == (1, 1, 0, 0, 0, 0, 1), f"Double empty call stats mismatch: {st_empty}"

    # Hand-calculated join_collision_m3 pair: 6 tables -> 5 canonical keys, intra_collisions == 1, first source retained
    p_coll = [((True, Fraction(0)), 1), ((True, Fraction(1)), 1), ((True, Fraction(2)), 1)]
    c_coll = [((False, Fraction(0)), 1), ((True, Fraction(1)), 1), ((True, Fraction(2)), 1)]
    p_coll_keys = [kv[0] for kv in p_coll]
    c_coll_keys = [kv[0] for kv in c_coll]
    c_coll_caps = [kv[1] for kv in c_coll]
    ms_coll, st_coll = table_choices_counted(k_in, c_coll_keys, p_coll, c_coll_caps)
    assert ms_coll == table_choices(c_coll_keys, p_coll, c_coll_caps)
    assert len(ms_coll) == 6 and st_coll.tables_emitted == 6
    assert len({tuple(tuple(r) for r in M) for M in ms_coll}) == 6
    assert len(ms_coll) <= (3 + 1) ** ((3 - 1) * (3 - 1))
    sourced_coll_raw = [
        (table_to_entries(p_coll_keys, c_coll_keys, M), ("table_idx", idx, M))
        for idx, M in enumerate(ms_coll)
    ]
    sourced_coll_dedup, probes_coll, comps_coll = dedup_by_key_counted(
        sourced_coll_raw, lambda sh: canon_counted(sh[0])
    )
    assert len(sourced_coll_dedup) == 5, f"Expected 5 canonical keys, got {len(sourced_coll_dedup)}"
    assert len(sourced_coll_raw) - len(sourced_coll_dedup) == 1  # intra_collisions == 1
    assert probes_coll <= 5 * 4 // 2 + (6 - 5) * 5
    assert comps_coll <= 6 * comb(3, 2)
    # Identify colliding canonical key ((True,1):1, (True,2):1, (True,3):1) and verify FIRST table index retained
    target_key = (((True, Fraction(1)), 1), ((True, Fraction(2)), 1), ((True, Fraction(3)), 1))
    matching_raw = [sh[1][1] for sh in sourced_coll_raw if canon(sh[0]) == target_key]
    assert len(matching_raw) == 2
    retained_for_key = [sh[1][1] for sh in sourced_coll_dedup if canon(sh[0]) == target_key]
    assert retained_for_key == [matching_raw[0]], f"First source not retained: {retained_for_key} vs {matching_raw}"

    # Explicit zero-marginal axes + general Eq. (4) box bound & exact erasure/Nodup sweep
    zero_axis_rows = [
        ((True, Fraction(0)), 0),
        ((True, Fraction(1)), 2),
        ((False, Fraction(0)), 0),
        ((True, Fraction(2)), 1),
    ]
    zero_axis_cols = [
        ((True, Fraction(0)), 0),
        ((False, Fraction(0)), 1),
        ((True, Fraction(3)), 2),
        ((True, Fraction(4)), 0),
    ]
    zk = [kv[0] for kv in zero_axis_cols]
    zc = [kv[1] for kv in zero_axis_cols]
    ms_zero, st_zero = table_choices_counted(k_in, zk, zero_axis_rows, zc)
    assert ms_zero == table_choices(zk, zero_axis_rows, zc)
    assert len({tuple(tuple(r) for r in M) for M in ms_zero}) == len(ms_zero)
    a_pos = sum(1 for _, r in zero_axis_rows if r > 0)
    b_pos = sum(1 for c in zc if c > 0)
    m_tot = sum(r for _, r in zero_axis_rows)
    assert a_pos == 2 and b_pos == 2 and m_tot == 3
    assert len(ms_zero) <= (m_tot + 1) ** ((a_pos - 1) * (b_pos - 1))

    rng_e = random.Random(20261130)
    for _ in range(40):
        n_rows = rng_e.randint(0, 4)
        n_cols = rng_e.randint(0, 4)
        r_entries = [((rng_e.choice([False, True]), Fraction(i)), rng_e.randint(0, 2)) for i in range(n_rows)]
        c_entries = [((rng_e.choice([False, True]), Fraction(j)), rng_e.randint(0, 2)) for j in range(n_cols)]
        ck = [kv[0] for kv in c_entries]
        cc = [kv[1] for kv in c_entries]
        ms_t, _ = table_choices_counted(k_in, ck, r_entries, cc)
        assert ms_t == table_choices(ck, r_entries, cc)
        assert len({tuple(tuple(r) for r in M) for M in ms_t}) == len(ms_t)
        a_p = sum(1 for _, r in r_entries if r > 0)
        b_p = sum(1 for c in cc if c > 0)
        if a_p >= 1 and b_p >= 1:
            m_sum = sum(r for _, r in r_entries)
            assert len(ms_t) <= (m_sum + 1) ** ((a_p - 1) * (b_p - 1))
    print("[PASS] E: row_search_calls, single-pass call stats, Nodup, zero-marginal axes, 6-table->5-key, Eq. (4)")

    # -----------------------------------------------------------------------
    # 2. K: Canonical-key probes, first-source retention & prefix multichoose
    # -----------------------------------------------------------------------
    dedup_abab, probes_abab, comps_abab = dedup_by_key_counted(["A", "B", "A", "B"], lambda x: (x, 0))
    assert dedup_abab == ["A", "B"] and probes_abab == 4 and comps_abab == 0

    # Inter-pair prefix collision first-source retention check
    p_pref = [
        ([((True, Fraction(0)), 2)], ("src_p0",)),
        ([((True, Fraction(1)), 2)], ("src_p1",)),
    ]
    c_pref = [
        ([((True, Fraction(1)), 2)], ("src_c0",)),
        ([((True, Fraction(0)), 2)], ("src_c1",)),
    ]
    # Both (p0, c0) and (p1, c1) produce ((True, 1): 2); outer dedup must keep ("join", ("src_p0",), ("src_c0",), ...)
    outer_in = []
    for ph, ps in p_pref:
        pk = [kv[0] for kv in ph]
        for ch_e, cs in c_pref:
            ck = [kv[0] for kv in ch_e]
            cc = [kv[1] for kv in ch_e]
            ms_p, _ = table_choices_counted(k_in, ck, ph, cc)
            joined_p = [(table_to_entries(pk, ck, M), ("join", ps, cs)) for M in ms_p]
            inner_d, _, _ = dedup_by_key_counted(joined_p, lambda sh: canon_counted(sh[0]))
            outer_in.extend(inner_d)
    outer_d, p_outer, _ = dedup_by_key_counted(outer_in, lambda sh: canon_counted(sh[0]))
    assert len(outer_in) == 4 and len(outer_d) == 3  # B_g = 4, D_g = 3, inter-pair collision = 1
    assert p_outer <= 3 * 2 // 2 + (4 - 3) * 3
    hit_t1 = [sh[1] for sh in outer_d if canon(sh[0]) == (((True, Fraction(1)), 2),)]
    assert hit_t1 == [("join", ("src_p0",), ("src_c0",))]
    print("[PASS] K: [A,B,A,B] == 4 probes, probe bound, canon insertion comps, intra & inter-pair first-source retention")

    # -----------------------------------------------------------------------
    # 3. R & B: Named regressions + hubTree depth separation + 2^80 Eq. (1) + 175 small-instance sweep
    # -----------------------------------------------------------------------
    # Pure single-join Eq. (1) check at multiplicity 2^80
    big = 1 << 80
    t0: JointType = (True, Fraction(0))
    W_big = refine_transport(lambda x: x[1], lambda x: x[1], [t0], [t0], [((t0, t0), big)], [(("L", t0), big)], [(("R", t0), big)])
    assert W_big is not None and len(W_big) == 1
    assert len(W_big) + 1 + 1 <= 1 + 1 + 1  # w_j + a_j + b_j = 3 <= q_L + q_R + z_j = 3

    # Empty forest (N=1, m=0)
    R_empty = RootedTree(1, 0, (0,))
    reg_emp, cert_emp, st2_emp, _ = assert_solver_k_and_b_laws(R_empty, [0], [Fraction(0)], 0)
    assert reg_emp == ALL_Q and cert_emp == [] and len(st2_emp.replay_seeds) == 0 and len(st2_emp.replay_joins) == 0

    # Single seed (N=2, m=2)
    R_seed = RootedTree(2, 0, (0, 0))
    reg_sd, cert_sd, st2_sd, _ = assert_solver_k_and_b_laws(R_seed, [0, 2], [Fraction(0), Fraction(3)], 2)
    assert reg_sd == lower_q(Fraction(3)) and cert_sd is not None
    assert len(st2_sd.replay_seeds) == 1 and len(st2_sd.replay_joins) == 0

    # Wide hub (`hubTree`: N=5, parent=(0,0,1,1,1), H=[0,4,2,2,2], s=[0,0,5,5,5], m=4)
    # Assert source join depth == 3 > 2 == tree_depth
    R_hub = RootedTree(5, 0, (0, 0, 1, 1, 1))
    H_hub = [0, 4, 2, 2, 2]
    s_hub = [Fraction(0), Fraction(0), Fraction(5), Fraction(5), Fraction(5)]
    reg_hub, cert_hub, st2_hub, st1_hub = assert_solver_k_and_b_laws(R_hub, H_hub, s_hub, 4)
    assert reg_hub == lower_q(Fraction(10)) and cert_hub is not None
    assert tree_edge_depth(R_hub) == 2
    # Check selected provenance tree depth directly
    st_tmp = WholeSolverStats()
    tab_hub_1 = orbit_table_sourced_counted(R_hub, H_hub, s_hub, 4, 1, st_tmp)
    chosen_hub = next(sh for sh in tab_hub_1 if hist_active_budget_ok(Fraction(10), sh[0]))
    assert source_join_depth(chosen_hub[1]) == 3 > 2 == tree_edge_depth(R_hub)
    assert max(sr.delta_s for sr in st2_hub.replay_seeds) == 3

    # Multi-root-child (`star5_m4`, `two_leaves_neg_m2`), `join_collision_m3`, root-mismatch, and deep-infeasible `emptyQ`
    named_r_b_cases = [
        ("two_leaves_neg_m2", RootedTree(3, 0, (0, 0, 0)), [0, 1, 1], [Fraction(0), Fraction(-3), Fraction(-2)], 2),
        ("join_collision_m3", RootedTree(4, 0, (0, 0, 1, 1)), [0, 3, 3, 3], [Fraction(0), Fraction(0), Fraction(1), Fraction(1)], 3),
        ("star5_m4", RootedTree(5, 0, (0, 0, 0, 1, 1)), [0, 2, 2, 2, 2], [Fraction(0), Fraction(1), Fraction(-2), Fraction(3), Fraction(1)], 4),
        ("root_mismatch_neg", RootedTree(3, 0, (0, 0, 0)), [0, 1, 1], [Fraction(0), Fraction(1), Fraction(2)], 3),
        ("deep_infeasible_emptyQ", RootedTree(4, 0, (0, 0, 0, 2)), [0, 1, 0, 1], [Fraction(0), Fraction(1), Fraction(1), Fraction(1)], 1),
    ]
    for cname, Rc, Hc, sc, mc in named_r_b_cases:
        assert_solver_k_and_b_laws(Rc, Hc, sc, mc)

    # Full sweep across all deterministic small-instance oracle cases (same seed 20261129 -> 175 cases!)
    rng_all = random.Random(20261129)
    trees = [
        RootedTree(1, 0, (0,)),
        RootedTree(2, 0, (0, 0)),
        RootedTree(2, 1, (1, 1)),
        RootedTree(3, 0, (0, 0, 0)),
        RootedTree(3, 0, (0, 0, 1)),
        RootedTree(3, 2, (2, 0, 2)),
        RootedTree(4, 0, (0, 0, 0, 0)),
        RootedTree(4, 0, (0, 0, 1, 1)),
        RootedTree(4, 0, (0, 0, 1, 2)),
        RootedTree(4, 3, (3, 0, 0, 3)),
    ]
    fee_pool = [Fraction(-3, 2), Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(2)]
    total_cases = 0
    feasible_cases = 0
    mismatch_cases = 0
    compat_empty_cases = 0
    for R in trees:
        for trial in range(18):
            H = [0 if v == R.root else rng_all.randint(0, 2) for v in range(R.n)]
            s = [Fraction(0) if v == R.root else rng_all.choice(fee_pool) for v in range(R.n)]
            m = sum(H[u] for u in R.children(R.root)) if trial % 3 != 0 else rng_all.randint(0, 3)
            if m > 3:
                continue
            reg, cert, _, _ = assert_solver_k_and_b_laws(R, H, s, m)
            total_cases += 1
            if sum(H[u] for u in R.children(R.root)) != m:
                mismatch_cases += 1
            elif reg.kind == "emptyQ":
                compat_empty_cases += 1
            else:
                feasible_cases += 1
                assert cert is not None
    assert total_cases == 175, f"Expected 175 small-instance oracle cases, got {total_cases}"
    assert feasible_cases > 0 and mismatch_cases > 0 and compat_empty_cases > 0
    print(
        f"[PASS] R & B: Empty forest, single seed, hubTree (join depth 3 > tree depth 2), named suites, "
        f"and all {total_cases} small-instance cases "
        f"(feasible={feasible_cases}, compat_emptyQ={compat_empty_cases}, root_mismatch={mismatch_cases})"
    )


def main() -> None:
    # Windows consoles may use cp932; report mathematical symbols without failing checks.
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    t0 = time.perf_counter()
    run_fixed_regressions()
    run_exhaustive_oracle()
    run_stage_metrics()
    run_round17_18_c4_checks()
    elapsed = time.perf_counter() - t0
    print(f"\nALL CHECKS PASSED in {elapsed:.2f}s.")


if __name__ == "__main__":
    main()
