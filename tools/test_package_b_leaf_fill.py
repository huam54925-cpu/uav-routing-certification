"""Exact fixed-group capacity, sparse splitting and fallback safety regressions."""
from collections import Counter
import asyncio
from dataclasses import replace
from fractions import Fraction
import itertools
import json
import os
from pathlib import Path
import random
import sys
import tempfile
import unittest
from unittest.mock import patch

from check_package_b_leaf_fill import counterexample
import tree_budget_fast as fast
from tree_budget_leaf_fill import complete_leaf, try_leaf_fill, validate_leaf


class LeafFillTests(unittest.TestCase):
    def test_exact_capacity_against_labeled_allocations(self):
        for fee,other,budget,hx,ys in itertools.product(
                (Fraction(2,3),Fraction(3,2)),(Fraction(-1,2),Fraction(1,2)),
                (Fraction(-1,2),Fraction(1),Fraction(2)),range(6),((0,2),(1,1),(2,0))):
            if any(other*y>budget for y in ys):continue
            I=fast.Instance.read(dict(root=0,parents=[0,0,1,1],H=[0,2,hx,sum(ys)],
                                     s=[0,0,str(fee),str(other)],m=2,T=str(budget)))
            base=list(Counter((0,1,0,y) for y in ys).items())
            expected=any(sum(xs)==hx and all(fee*x+other*y<=budget for x,y in zip(xs,ys))
                         for xs in itertools.product(range(hx+1),repeat=2))
            cert,info=complete_leaf(I,2,base)
            self.assertEqual(cert is not None,expected)
            if cert is not None:
                self.assertLessEqual(len(cert),len(base)+1)
                self.assertEqual(sum(a*r[2] for r,a in cert),hx)
                projection=Counter()
                for r,a in cert:projection[(0,1,0,r[3])]+=a
                self.assertEqual(projection,Counter(dict(base)))

    def test_huge_count_and_partial_split(self):
        m=2**80
        I=fast.Instance.read(dict(root=0,parents=[0,0,1],H=[0,m,m+1],s=[0,0,1],m=m,T=2))
        cert,info=complete_leaf(I,2,[((0,1,0),m)])
        self.assertEqual(cert,[((0,1,1),m-1),((0,1,2),1)])
        self.assertEqual(info['capacity'],2*m)

    def test_parent_support_and_nonzero_root(self):
        I=fast.Instance.read(dict(root=4,parents=[4,0,4,0,4],H=[1,2,1,0,99],
                                 s=[0,1,0,0,99],m=2,T=1))
        cert,info=complete_leaf(I,1,[((1,0,0,0,0),1),((0,0,1,0,0),1)])
        self.assertIsNone(cert);self.assertEqual(info['capacity'],1)
        J=replace(I,H=(1,1,1,0,99))
        cert,_=complete_leaf(J,1,[((1,0,0,0,0),1),((0,0,1,0,0),1)])
        self.assertIsNotNone(cert)

    def test_feasible_shortfall_reaches_original_milp(self):
        I=counterexample()
        cert,info=try_leaf_fill(I,2)
        self.assertIsNone(cert);self.assertEqual((info['capacity'],info['demand']),(0,1))
        with patch.object(fast,'solve_milp',wraps=fast.solve_milp) as call:
            result=fast.solve(I,'hybrid-fill',fill_leaf=2)
            self.assertIs(call.call_args.args[0],I)
        self.assertEqual((result['status'],result['path']),('feasible','ordered'))

    def test_first_success_and_invalid_selection(self):
        I=fast.Instance.read(dict(root=0,parents=[0,0,1],H=[0,2,1],s=[0,0,1],m=2,T=1))
        with patch('tree_budget_leaf_fill.try_leaf_fill',side_effect=AssertionError('first pass fits')):
            self.assertEqual(fast.solve(I,'hybrid-fill',fill_leaf=2)['path'],'groups')
        for leaf in (None,True,-1,0,1,3):
            with self.assertRaises(ValueError):validate_leaf(I,leaf)
        for fee in (0,-1):
            J=fast.Instance.read(dict(root=0,parents=[0,0,1],H=[0,2,1],s=[0,0,fee],m=2,T=1))
            with self.assertRaises(ValueError):validate_leaf(J,2)
        with self.assertRaises(ValueError):fast.solve(I,'hybrid-retry',fill_leaf=2)

    def test_small_full_instance_oracle(self):
        rng=random.Random(925739)
        for _ in range(100):
            m=rng.randrange(3);hx=rng.randrange(4);hy=rng.randrange(4)
            I=fast.Instance.read(dict(root=0,parents=[0,0,1,1],H=[0,m,hx,hy],
                s=[0,0,str(Fraction(rng.randrange(1,4),2)),str(Fraction(rng.randrange(-2,4),2))],
                m=m,T=str(Fraction(rng.randrange(-2,8),2))))
            expected=fast.orbit.oracle_region(I.tree,I.H,I.s,m).holds(I.T)
            result=fast.solve(I,'hybrid-fill',fill_leaf=2)
            self.assertIn(result['status'],('feasible','infeasible_exact','solver_infeasible'))
            self.assertEqual(result['status']=='feasible',expected)

    def test_benchmark_complete_pairs_only(self):
        from bench_package_b_leaf_fill import METHODS,summarize
        rows=[dict(case='x',method=m,rep=i,status='feasible',phase='query',exit_code=0,
                   path='ordered' if m=='hybrid-retry' else 'leaf_fill',wall_ns=t+i)
              for i in range(5) for m,t in zip(METHODS,(100,50))]
        self.assertEqual(summarize([dict(name='x')],rows)['x']['delta_ms'],-50/1e6)
        rows[-1]['status']='wall_limit'
        self.assertNotIn('delta_ms',summarize([dict(name='x')],rows)['x'])
        with self.assertRaises(ValueError):summarize([dict(name='x')],rows+rows[:1])

    def test_both_workers_really_warm_milp(self):
        import bench_package_b_native as bench
        from bench_package_b_leaf_fill import METHODS,WARM
        from package_b_local import ROOT
        with tempfile.TemporaryDirectory() as temp:
            for method in METHODS:
                details=Path(temp)/(method+'.json')
                command=[sys.executable,str(ROOT/'tools/bench_package_b_leaf_fill.py'),
                         '--worker',method,'--details',str(details)]
                r,y=asyncio.run(bench.trial(command,WARM,4,Path(temp)/(method+'.log'),os.environ.copy(),
                                          warm=WARM,expected_warm_path='ordered'))
                self.assertEqual((r['status'],r['path'],r['warmup_path']),('feasible','ordered','ordered'))
                self.assertTrue(bench.valid_witness(WARM,y))
                if method=='hybrid-fill':
                    self.assertEqual(json.loads(details.read_text())['leaf_fill']['reason'],'capacity_shortfall')


if __name__=='__main__':
    unittest.main()
