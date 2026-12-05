"""Root compaction, original-wire lifting, actual MILP sizes and shared limits."""
from dataclasses import replace
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import tree_budget_fast as fast
import tree_budget_root as root
from check_package_b_root import boundary_inputs, check_targets, relabel, two_hard_branches
from check_package_b_branch_fill import shortfall_control
from check_package_b_fill_auto import two_branch_control


class RootTests(unittest.TestCase):
    def test_actual_zero_one_and_eight_columns(self):
        self.assertEqual(len(check_targets()),2)

    def test_nonzero_root_maps_and_fees(self):
        I=shortfall_control();I=relabel(I,tuple(reversed(range(I.tree.n))))
        for child in I.tree.children(I.tree.root):
            b=root.compact_branch(I,child)
            self.assertNotEqual(b.local.tree.root,0)
            self.assertEqual(b.local.m,I.H[child])
            self.assertEqual(b.local.T,I.T)
            for j,v in enumerate(b.new_to_old):
                self.assertEqual(b.old_to_new[v],j)
                self.assertEqual(b.local.tree.parent[j],b.old_to_new[I.tree.parent[v]])
                self.assertEqual(b.local.tree.linear_weight(b.local.s,j),I.tree.linear_weight(I.s,v))
        r=fast.solve(I,'hybrid-root')
        self.assertEqual(r['x'],I.wire());self.assertEqual(r['root_split']['milp_calls'],1)

    def test_zero_routes_signed_budgets_and_root_mass(self):
        expected=[False,True,True,False,False,True,False]
        for I,want in zip(boundary_inputs(),expected):
            with patch.object(fast,'milp',side_effect=AssertionError('boundary must avoid MILP')):
                r=fast.solve(I,'hybrid-root')
            self.assertEqual(r['status']=='feasible',want)
        root_only=fast.Instance.read(dict(root=0,parents=[0],H=[2**70],s=[0],m=0,T=-3))
        self.assertEqual(fast.solve(root_only,'hybrid-root')['patterns'],0)

    def test_size_limit_is_local_and_undecided(self):
        I=shortfall_control()
        r=fast.solve(I,'hybrid-root',max_vars=7)
        self.assertEqual(r['status'],'size_limit');self.assertNotIn('y',r)
        self.assertEqual(r['root_split']['milp_calls'],0)
        r=fast.solve(I,'hybrid-root',max_vars=8)
        self.assertEqual(r['status'],'feasible')
        self.assertEqual(r['root_split']['milp_models'][0]['variables'],8)

    def test_shared_budget_two_actual_backends(self):
        now=[0.];limits=[];backend=fast.milp
        def traced(c,**kw):
            limits.append(kw['options']['time_limit'])
            result=backend(c,**kw);now[0]+=.75
            return result
        with patch.object(root,'perf_counter',side_effect=lambda:now[0]),patch.object(fast,'milp',side_effect=traced):
            r=fast.solve(two_hard_branches(),'hybrid-root',seconds=2)
        self.assertEqual(limits,[2.,1.25])
        self.assertEqual(r['root_split']['milp_calls'],2)
        self.assertEqual(r['root_split']['milp_seconds_remaining'],.5)
        self.assertEqual(r['status'],'feasible')

    def test_exhausted_budget_does_not_restart_or_export_partial(self):
        now=[0.];backend=fast.milp
        def costly(c,**kw):
            result=backend(c,**kw);now[0]+=3
            return result
        with patch.object(root,'perf_counter',side_effect=lambda:now[0]),patch.object(fast,'milp',side_effect=costly) as calls:
            r=fast.solve(two_hard_branches(),'hybrid-root',seconds=2)
        self.assertEqual(calls.call_count,1);self.assertEqual(r['status'],'solver_limit')
        self.assertEqual(r['failed_branch'],5);self.assertNotIn('y',r)
        # Model construction itself also spends the same allowance.
        b=root.MilpBudget(1);b.started=0
        with patch.object(root,'perf_counter',return_value=2):
            self.assertEqual(b.model_allowance((15,8),8),0)
        self.assertFalse(b.models[0]['backend_called'])

    def test_backend_limit_and_numeric_limit_are_not_infeasibility(self):
        with patch.object(fast,'milp',return_value=SimpleNamespace(x=None,status=1,message='limit')):
            r=fast.solve(shortfall_control(),'hybrid-root')
        self.assertEqual(r['status'],'solver_limit');self.assertNotIn('y',r)
        I=shortfall_control();fees=[s*2**60 for s in I.s];fees[2]-=1
        I=replace(I,s=tuple(fees),T=I.T*2**60)
        r=fast.solve(I,'hybrid-root')
        self.assertEqual(r['status'],'numeric_limit');self.assertNotIn('y',r)

    def test_default_unchanged_and_options_rejected(self):
        I=two_branch_control()
        self.assertNotIn('root_split',fast.solve(I,'hybrid-retry'))
        for kwargs in (dict(max_fill_attempts=2),dict(fill_leaf=3),dict(fill_leaves=(3,5)),
                       dict(branch_fill_precheck=True),dict(branch_fill_reuse=True)):
            with self.assertRaises(ValueError):fast.solve(I,'hybrid-root',**kwargs)


if __name__=='__main__':
    unittest.main()
