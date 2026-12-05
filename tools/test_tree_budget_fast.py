"""Cross-check the external search and the five-vertex cut on small exact instances."""
import itertools
import math
import random
import unittest
from fractions import Fraction

from bench_tree_budget_fast import cases, five, high_tree
from tree_budget_fast import Instance, decode_records, orbit, solve


class FastSolverTests(unittest.TestCase):
    def test_labeled_oracle(self):
        rng = random.Random(2504)
        # Relabel each tree, including its root. H[root] and s[root] are arbitrary.
        for i in range(100):
            n = rng.randrange(1, 5)
            perm = rng.sample(range(n), n)
            root = perm[0]
            parents = [root] * n
            for j in range(1, n):
                parents[perm[j]] = perm[rng.randrange(j)]
            H = [rng.randrange(3) for _ in parents]
            H[root] = 2**70
            m = sum(H[v] for v in range(n) if v != root and parents[v] == root)
            if m > 3 or i % 11 == 0:
                m = rng.randrange(4)
            I = Instance.read(dict(m=m, root=root, H=H, parents=parents,
                                   s=[str(Fraction(rng.randrange(-3, 4), 3)) for _ in H],
                                   T=str(Fraction(rng.randrange(-3, 5), 2))))
            expected = orbit.oracle_region(I.tree, I.H, I.s, m).holds(I.T)
            for method in ("hybrid", "hybrid-retry", "hybrid-plain", "plain", "ordered"):
                with self.subTest(case=i, method=method):
                    status = solve(I, method)["status"]
                    self.assertIn(status, ("feasible", "infeasible_exact", "solver_infeasible"))
                    self.assertEqual(status == "feasible", expected)

    def test_fallback_and_exact_wires(self):
        I = Instance.read(cases()["greedy_misses"])
        result = solve(I)
        self.assertEqual((result["status"], result["path"]), ("feasible", "ordered"))
        records = decode_records(I.tree.n, result["y"])
        self.assertEqual(sum(k for k,_ in records), 2)
        self.assertIsNone(decode_records(I.tree.n, result["y"]+"0"))
        bad = [(tuple([0, 1, 1, 1, 1]), 2)]
        self.assertFalse(orbit.check_certificate(I.tree, I.H, I.m, I.s, I.T, bad))
        self.assertEqual(solve(I, max_vars=1)["status"], "size_limit")

    def test_large_counts_and_signed_cost(self):
        I = Instance.read(high_tree(65, 2**80))
        r = solve(I)
        self.assertEqual(r["path"], "groups")
        self.assertLessEqual(r["patterns"], I.tree.n-1)
        self.assertEqual(solve(I, "plain")["status"], "size_limit")
        # Parent service at vertex 0 also contributes to the child edge.
        data = dict(root=1, parents=[1, 1, 0], m=1, H=[1, 9, 3], s=["-3/2", 100, 1], T=-3)
        for method in ("hybrid", "ordered", "plain"):
            self.assertEqual(solve(Instance.read(data), method)["status"], "feasible")
            self.assertEqual(solve(Instance.read(dict(data,T="-301/100")), method)["status"],
                             "infeasible_exact" if method == "hybrid" else "solver_infeasible")
        no_float = dict(data, T=0.1)
        with self.assertRaises(ValueError):
            Instance.read(no_float)
        with self.assertRaises(ValueError):
            Instance.read(dict(data, parents=[2, 1, 0]))

    def test_cut_keys(self):
        for m in (2,3):
            for k in range(m,8):
                I = Instance.read(five(m,k))
                tables, _ = orbit.run_orbit_dp(I.tree, I.H, I.s, m, "direct")
                # At v, all m active plus H_v=m implies each p_i(v)=1.
                # With s_v=0, w_x=1, positive cost means positive p_i(x).
                keys = {orbit.canon(t) for t in tables[2]}
                restricted = {t for t in keys if all(a and c>0 for (a,c),_ in t)}
                vectors = [cs for cs in itertools.product(range(1,k), repeat=m) if sum(cs)==k]
                self.assertEqual(len(vectors), math.comb(k-1,m-1))
                for a,b in itertools.product(vectors, repeat=2):
                    self.assertEqual(all(ai + k-bi <= k for ai,bi in zip(a,b)), a == b)
                observed = {tuple(sorted(int(c) for (_,c),count in t for _ in range(count)))
                            for t in restricted}
                self.assertEqual(observed, {tuple(sorted(c)) for c in vectors})
                self.assertEqual(len(restricted), len(observed))
                if (m,k) == (3,7):
                    self.assertEqual((len(keys),len(restricted)), (13,4))


if __name__ == "__main__":
    unittest.main()
