"""Selection order, deferred one-attempt behavior and exact fallback regressions."""
from dataclasses import replace
import asyncio
from fractions import Fraction
import json
import os
from pathlib import Path
import random
import sys
import tempfile
import unittest
from unittest.mock import patch

from check_package_b_fill_auto import two_branch_control
import tree_budget_fast as fast
import tree_budget_leaf_fill as fill


class FillAutoTests(unittest.TestCase):
    def test_selection_priority_and_exact_fee(self):
        I=fast.Instance.read(dict(root=0,parents=[0,0,1,1,1],H=[0,2,4,3,4],s=[0,0,2,0,1],m=2,T=20))
        self.assertEqual(fill.select_fill_leaf(I),4)  # demand tie, lower fee
        self.assertEqual(fill.select_fill_leaf(replace(I,H=(0,2,5,3,4))),2)  # demand first
        self.assertEqual(fill.select_fill_leaf(replace(I,s=(Fraction(0),)*2+(Fraction(1),)*3)),2)
        self.assertEqual(fill.select_fill_leaf(replace(I,s=(Fraction(0),Fraction(0),Fraction(1)+Fraction(1,10**30),Fraction(0),Fraction(1)))),4)

    def test_eligibility_and_nonzero_root(self):
        # root=6; vertex 1 is internal; 2 has zero demand; 3 is negative; 4 is zero-fee;
        # 5 is a root child. Only structural leaf 7 is eligible, with effective fee 2-1=1.
        I=fast.Instance.read(dict(root=6,parents=[6,0,0,0,0,6,6,1],H=[1,99,0,99,99,99,0,1],
                                  s=[0,-1,2,-1,0,100,0,2],m=100,T=1000))
        self.assertEqual(fill.select_fill_leaf(I),7)
        self.assertIsNone(fill.select_fill_leaf(replace(I,H=(1,99,0,99,99,99,0,0))))

    def test_defer_selection_until_both_groups_fail(self):
        I=fast.Instance.read(dict(root=0,parents=[0,0,1],H=[0,2,1],s=[0,0,1],m=2,T=1))
        with patch.object(fill,'select_fill_leaf',side_effect=AssertionError('selected too early')):
            self.assertEqual(fast.solve(I,'hybrid-fill-auto')['path'],'groups')
            self.assertEqual(fast.solve(replace(I,m=3),'hybrid-fill-auto')['path'],'root_mass')
        # Retry success also precedes selection (the frozen two-branch scale family).
        from package_b_local import ROOT
        import json
        f=json.loads((ROOT/'verification/fixtures/package_b_holdout_v1.json').read_text())['scale_family']
        J=fast.Instance.read(dict(root=f['root'],parents=f['parents'],H=f['H'],s=f['s'],m=f['m'],T=f['optimum']))
        with patch.object(fill,'select_fill_leaf',side_effect=AssertionError('retry already solved')):
            self.assertEqual(fast.solve(J,'hybrid-fill-auto')['path'],'groups_retry')

    def test_only_one_attempt_original_fallback(self):
        I=two_branch_control()
        with patch.object(fill,'try_leaf_fill',wraps=fill.try_leaf_fill) as attempt, \
             patch.object(fast,'solve_milp',wraps=fast.solve_milp) as fallback:
            r=fast.solve(I,'hybrid-fill-auto')
            self.assertEqual(attempt.call_count,1);self.assertEqual(attempt.call_args.args[1],3)
            self.assertIs(fallback.call_args.args[0],I)
        self.assertEqual((r['status'],r['path']),('feasible','ordered'))
        with self.assertRaises(ValueError):fast.solve(I,'hybrid-fill-auto',fill_leaf=3)

    def test_no_candidate_preserves_fallback(self):
        I=fast.Instance.read(dict(root=0,parents=[0,0,1,1],H=[0,2,2,2],s=[0,0,0,0],m=2,T=0))
        # Force a grouping miss to exercise the no-candidate branch independently of prechecks.
        with patch.object(fast,'balanced_groups',return_value=None), \
             patch.object(fill,'try_leaf_fill',side_effect=AssertionError('no candidate')):
            r=fast.solve(I,'hybrid-fill-auto')
        self.assertEqual((r['status'],r['path']),('feasible','ordered'))
        self.assertEqual(r['leaf_fill'],dict(leaf=None,reason='no_candidate',attempts=0))

    def test_small_labeled_oracle(self):
        rng=random.Random(304031)
        for _ in range(100):
            m=rng.randrange(3)
            I=fast.Instance.read(dict(root=0,parents=[0,0,1,1],H=[0,m,rng.randrange(4),rng.randrange(4)],
                s=[0,0,str(Fraction(rng.randrange(-2,5),2)),str(Fraction(rng.randrange(-2,5),2))],
                m=m,T=str(Fraction(rng.randrange(-2,8),2))))
            expected=fast.orbit.oracle_region(I.tree,I.H,I.s,m).holds(I.T)
            r=fast.solve(I,'hybrid-fill-auto')
            self.assertIn(r['status'],('feasible','infeasible_exact','solver_infeasible'))
            self.assertEqual(r['status']=='feasible',expected)

    def test_categories_and_incomplete_pairs(self):
        from bench_package_b_fill_auto import METHODS,summarize
        for old_path,new_path,info,category in (
            ('groups_retry','groups_retry',None,'existing_group_success'),
            ('ordered','leaf_fill',dict(leaf=2,attempts=1,reason='filled'),'added_fill_success'),
            ('ordered','ordered',dict(leaf=3,attempts=1,reason='reduced_grouping_failed'),'attempt_then_fallback'),
            ('ordered','ordered',dict(leaf=None,attempts=0,reason='no_candidate'),'no_candidate_fallback')):
            rows=[dict(case='x',method=m,rep=i,status='feasible',phase='query',exit_code=0,
                       path=old_path if m==METHODS[0] else new_path,wall_ns=t+i,
                       details=dict(leaf_fill=None if m==METHODS[0] else info))
                  for i in range(5) for m,t in zip(METHODS,(100,120))]
            result=summarize([dict(name='x')],rows)['x']
            self.assertEqual(result['category'],category);self.assertEqual(result['delta_ms'],20/1e6)
            rows[-1]['status']='wall_limit'
            self.assertNotIn('delta_ms',summarize([dict(name='x')],rows)['x'])
            with self.assertRaises(ValueError):summarize([dict(name='x')],rows+rows[:1])

    def test_both_workers_warm_real_milp(self):
        import bench_package_b_native as bench
        from bench_package_b_fill_auto import METHODS,WARM
        from package_b_local import ROOT
        with tempfile.TemporaryDirectory() as temp:
            for method in METHODS:
                details=Path(temp)/(method+'.json')
                command=[sys.executable,str(ROOT/'tools/bench_package_b_fill_auto.py'),
                         '--worker',method,'--details',str(details)]
                r,y=asyncio.run(bench.trial(command,WARM,4,Path(temp)/(method+'.log'),os.environ.copy(),
                                          warm=WARM,expected_warm_path='ordered'))
                self.assertEqual((r['status'],r['path'],r['warmup_path']),('feasible','ordered','ordered'))
                self.assertTrue(bench.valid_witness(WARM,y))
                if method=='hybrid-fill-auto':
                    self.assertEqual(json.loads(details.read_text())['leaf_fill'],
                                     dict(leaf=3,attempts=1,reason='reduced_grouping_failed'))


if __name__=='__main__':
    unittest.main()
