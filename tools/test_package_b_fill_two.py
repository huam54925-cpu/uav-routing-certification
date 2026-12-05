"""Bounded independent fill attempts, early exit and original-instance fallback."""
from dataclasses import replace
from fractions import Fraction
import random
import unittest
from unittest.mock import patch

from bench_package_b_wrong_leaf import TARGET
from check_package_b_fill_auto import two_branch_control
import tree_budget_fast as fast
import tree_budget_leaf_fill as fill


class TwoAttemptTests(unittest.TestCase):
    def test_second_candidate_uses_original_and_skips_milp(self):
        I=fast.Instance.read(TARGET); original=I.wire()
        with patch.object(fill,'try_leaf_fill',wraps=fill.try_leaf_fill) as attempt, \
             patch.object(fast,'solve_milp',side_effect=AssertionError('second leaf solves')):
            r=fast.solve(I,'hybrid-fill-auto',max_fill_attempts=2)
        self.assertEqual([c.args[1] for c in attempt.call_args_list],[4,2])
        self.assertTrue(all(c.args[0] is I for c in attempt.call_args_list))
        self.assertEqual(I.wire(),original)
        self.assertEqual((r['status'],r['path'],r['x']),('feasible','leaf_fill',original))
        self.assertEqual([(a['leaf'],a['reason'],a['capacity']) for a in r['fill_attempts']],
                         [(4,'capacity_shortfall',5),(2,'filled',4)])

    def test_two_failures_keep_original_ordered_fallback(self):
        I=two_branch_control()
        with patch.object(fill,'try_leaf_fill',wraps=fill.try_leaf_fill) as attempt, \
             patch.object(fast,'solve_milp',wraps=fast.solve_milp) as fallback:
            r=fast.solve(I,'hybrid-fill-auto',max_fill_attempts=2)
        self.assertEqual([c.args[1] for c in attempt.call_args_list],[3,5])
        self.assertTrue(all(c.args[0] is I for c in attempt.call_args_list))
        self.assertEqual(fallback.call_count,1)
        self.assertIs(fallback.call_args.args[0],I)
        self.assertIs(fallback.call_args.args[2],True)
        self.assertEqual(r['path'],'ordered')
        self.assertEqual([a['reason'] for a in r['fill_attempts']],['reduced_grouping_failed']*2)

    def test_first_success_returns_immediately(self):
        from bench_package_b_fill_two import cases
        I=cases()[-1]['I']
        original=fill.try_leaf_fill
        def only_first(instance,leaf):
            self.assertEqual(leaf,3)
            return original(instance,leaf)
        with patch.object(fill,'try_leaf_fill',side_effect=only_first) as attempt, \
             patch.object(fast,'solve_milp',side_effect=AssertionError('first leaf solves')):
            r=fast.solve(I,'hybrid-fill-auto',max_fill_attempts=2)
        self.assertEqual(attempt.call_count,1)
        self.assertEqual(r['leaf_fill']['attempts'],1)
        self.assertEqual(r['path'],'leaf_fill')

    def test_default_remains_one_attempt(self):
        I=fast.Instance.read(TARGET)
        default=fast.solve(I,'hybrid-fill-auto')
        explicit=fast.solve(I,'hybrid-fill-auto',max_fill_attempts=1)
        self.assertEqual(default,explicit)
        self.assertEqual(default['path'],'ordered')
        self.assertEqual(len(default['fill_attempts']),1)

    def test_invalid_limits(self):
        I=fast.Instance.read(TARGET)
        for value in (0,3,-1,True,1.0,None):
            with self.assertRaises(ValueError):fast.solve(I,'hybrid-fill-auto',max_fill_attempts=value)
        with self.assertRaises(ValueError):fast.solve(I,'hybrid-retry',max_fill_attempts=2)

    def test_candidates_exhausted_and_prechecks(self):
        I=fast.Instance.read(dict(root=0,parents=[0,0,1],H=[0,2,2],s=[0,0,1],m=2,T=2))
        with patch.object(fill,'select_fill_leaves',side_effect=AssertionError('groups already solve')):
            self.assertEqual(fast.solve(I,'hybrid-fill-auto',max_fill_attempts=2)['path'],'groups')
            self.assertEqual(fast.solve(replace(I,m=3),'hybrid-fill-auto',max_fill_attempts=2)['path'],'root_mass')
        for demand,expected in ((2,1),(0,0)):
            J=replace(I,H=(0,2,demand))
            with patch.object(fast,'balanced_groups',return_value=None), \
                 patch.object(fill,'try_leaf_fill',return_value=(None,dict(leaf=2,reason='reduced_grouping_failed'))) as attempt:
                r=fast.solve(J,'hybrid-fill-auto',max_fill_attempts=2)
            self.assertEqual(attempt.call_count,expected)
            self.assertEqual(len(r['fill_attempts']),expected)
            self.assertEqual(r['path'],'ordered')

    def test_two_candidate_order_exact(self):
        I=fast.Instance.read(TARGET)
        self.assertEqual(fill.select_fill_leaves(I),[4,2])
        J=replace(I,H=(0,2,4,4,4),s=(Fraction(0),Fraction(0),Fraction(1)+Fraction(1,10**30),Fraction(1),Fraction(1)))
        self.assertEqual(fill.select_fill_leaves(J),[3,4])

    def test_two_attempt_small_labeled_oracle(self):
        rng=random.Random(20261205)
        for _ in range(100):
            m=rng.randrange(3)
            I=fast.Instance.read(dict(root=0,parents=[0,0,1,1],H=[0,m,rng.randrange(4),rng.randrange(4)],
                s=[0,0,str(Fraction(rng.randrange(-2,5),2)),str(Fraction(rng.randrange(-2,5),2))],
                m=m,T=str(Fraction(rng.randrange(-2,8),2))))
            expected=fast.orbit.oracle_region(I.tree,I.H,I.s,m).holds(I.T)
            r=fast.solve(I,'hybrid-fill-auto',max_fill_attempts=2)
            self.assertIn(r['status'],('feasible','infeasible_exact','solver_infeasible'))
            self.assertEqual(r['status']=='feasible',expected)

    def test_summary_rejects_duplicates_and_omits_incomplete_pairs(self):
        from bench_package_b_fill_two import cases, summarize
        selected=cases(); rows=[]
        for c in selected:
            for n in (1,2):
                result=fast.solve(c['I'],'hybrid-fill-auto',max_fill_attempts=n)
                for rep in range(5):
                    rows.append(dict(case=c['name'],limit=n,rep=rep,status='feasible',phase='query',
                        exit_code=0,warmup_path='ordered',path=result['path'],wall_ns=(10+n)*1000000,
                        details={k:result[k] for k in ('leaf_fill','fill_attempts')}))
        table=summarize(selected,list(reversed(rows)))
        self.assertTrue(all(t['paired_delta_ms']==1 for t in table.values()))
        for bad in (rows[:-1],rows[:-1]+[rows[0]]):
            with self.assertRaises(ValueError):summarize(selected,bad)
        rows[0]['status']='wall_limit'
        table=summarize(selected,rows)
        self.assertNotIn('paired_delta_ms',table[rows[0]['case']])


if __name__=='__main__':
    unittest.main()
