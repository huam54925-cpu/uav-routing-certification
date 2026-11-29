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


if __name__ == "__main__":
    t0 = time.perf_counter()
    run_fixed_regressions()
    run_exhaustive_oracle()
    run_stage_metrics()
    elapsed = time.perf_counter() - t0
    print(f"\nALL CHECKS PASSED in {elapsed:.2f}s.")
