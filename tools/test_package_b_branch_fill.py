"""Disjoint fixed capacities, intermediate instances and sparse bounds."""
from collections import Counter
from dataclasses import replace
from fractions import Fraction
import itertools
import unittest
from unittest.mock import patch

from check_package_b_fill_auto import two_branch_control
from check_package_b_branch_fill import shortfall_control, sparse_control
import tree_budget_fast as fast
import tree_budget_branch_fill as branch


class BranchFillTests(unittest.TestCase):
    def test_original_control_both_orders_no_milp(self):
        I=two_branch_control()
        for x,y in ((3,5),(5,3)):
            with patch.object(fast,'solve_milp',side_effect=AssertionError('must skip MILP')), \
                 patch.object(branch,'complete_leaf',wraps=branch.complete_leaf) as calls:
                r=fast.solve(I,'hybrid-fill-branches',fill_leaves=(x,y))
            self.assertEqual((r['status'],r['path'],r['patterns']),('feasible','branch_fill',4))
            self.assertEqual(calls.call_count,2)
            first,second=calls.call_args_list
            self.assertEqual(first.args[0].H[y],0)
            self.assertEqual(first.args[0].H[x],I.H[x])
            self.assertIs(second.args[0],I)
            self.assertEqual([s['capacity'] for s in r['branch_fill']['steps']],[4,4])
            self.assertEqual(r['x'],I.wire())

    def test_same_branch_skips_rule(self):
        I=two_branch_control()
        with patch.object(branch,'balanced_groups',side_effect=AssertionError('must skip')), \
             patch.object(fast,'solve_milp',wraps=fast.solve_milp) as fallback:
            r=fast.solve(I,'hybrid-fill-branches',fill_leaves=(3,4))
        self.assertEqual(r['branch_fill']['reason'],'same_root_branch')
        self.assertEqual(r['path'],'ordered')
        self.assertIs(fallback.call_args.args[0],I)

    def test_either_shortfall_returns_original(self):
        I=shortfall_control()
        for leaves,steps in (((4,6),1),((6,4),2)):
            with patch.object(fast,'solve_milp',wraps=fast.solve_milp) as fallback:
                r=fast.solve(I,'hybrid-fill-branches',fill_leaves=leaves)
            self.assertEqual((r['status'],r['path']),('feasible','ordered'))
            self.assertEqual(r['branch_fill']['reason'],'capacity_shortfall')
            self.assertEqual(len(r['branch_fill']['steps']),steps)
            self.assertIs(fallback.call_args.args[0],I)
            self.assertIs(fallback.call_args.args[2],True)

    def test_fixed_capacities_against_labeled_enumeration(self):
        # Independent enumeration of two labeled routes in each branch. Includes zero
        # demands, fractional fees, negative other costs and a negative budget.
        for weights,other,budget,ya,yb,hx,hy in itertools.product(
            ((Fraction(1,2),Fraction(3,2)),(Fraction(3,2),Fraction(1,2))),
            (Fraction(-1,2),Fraction(1,2)),(Fraction(-1,2),Fraction(1),Fraction(2)),
            ((0,2),(1,1),(2,0)),((0,2),(1,1),(2,0)),range(4),range(4)):
            if any(other*y>budget for y in ya+yb):continue
            wx,wy=weights
            I=fast.Instance.read(dict(root=0,parents=[0,0,0,1,1,2,2],H=[0,2,2,hx,2,hy,2],
                s=[0,0,0,str(wx),str(other),str(wy),str(other)],m=4,T=str(budget)))
            base=list(Counter([(0,1,0,0,y,0,0) for y in ya]+[(0,0,1,0,0,0,y) for y in yb]).items())
            def possible(h,w,ys):
                return any(w*x+other*ys[0]<=budget and w*(h-x)+other*ys[1]<=budget for x in range(h+1))
            expected=possible(hx,wx,ya) and possible(hy,wy,yb)
            reference={}
            for leaves,(precheck,reuse) in itertools.product(((3,5),(5,3)),((False,False),(True,False),(True,True))):
                cert,d=branch.complete_branch_leaves(I,leaves,base,precheck=precheck,reuse_capacities=reuse)
                if not precheck:reference[leaves]=cert
                else:self.assertEqual(cert,reference[leaves])
                self.assertEqual(cert is not None,expected)
                if cert is None:continue
                self.assertLessEqual(len(cert),len(base)+2)
                projected=Counter()
                for row,a in cert:
                    v=list(row);v[3]=v[5]=0;projected[tuple(v)]+=a
                self.assertEqual(projected,Counter(dict(base)))
                caps={3:sum((budget-other*y)//wx for y in ya),5:sum((budget-other*y)//wy for y in yb)}
                self.assertEqual({s['leaf']:s['capacity'] for s in d['steps']},caps)

    def test_huge_multiplicity_tight_bound(self):
        I=sparse_control(2**80)
        cert,d=branch.try_branch_fill(I,(3,4))
        self.assertEqual(d['base_patterns'],2)
        self.assertEqual(len(cert),4)
        self.assertEqual(sum(a for row,a in cert),I.m)

    def test_nonzero_root(self):
        I=two_branch_control(); perm=[6,1,2,3,4,5,0]
        ps=[0]*7;hs=[0]*7;ss=[0]*7
        for v in range(7):
            ps[perm[v]]=perm[I.tree.parent[v]];hs[perm[v]]=I.H[v];ss[perm[v]]=str(I.s[v])
        J=fast.Instance.read(dict(root=6,parents=ps,H=hs,s=ss,m=4,T=3))
        cert,d=branch.try_branch_fill(J,(3,5))
        self.assertIsNotNone(cert);self.assertEqual(d['branches'],[1,2])

    def test_bad_selection_and_invalid_base(self):
        I=two_branch_control()
        for leaves in (None,(),(3,),(3,5,6),(3,3),(True,5),(1,5),(0,5),(99,5)):
            with self.assertRaises(ValueError):branch.validate_pair(I,leaves)
        for fee in (0,-1):
            J=replace(I,s=I.s[:3]+(Fraction(fee),)+I.s[4:])
            with self.assertRaises(ValueError):branch.validate_pair(J,(3,5))
        with self.assertRaises(ValueError):fast.solve(I,'hybrid-retry',fill_leaves=(3,5))
        with self.assertRaises(ValueError):branch.complete_branch_leaves(I,(3,5),[((0,1,0,0,0,0,0),4)])

    def test_earlier_groups_and_reduced_grouping_failure(self):
        I=sparse_control(2)
        with patch.object(branch,'try_branch_fill',side_effect=AssertionError('groups solve first')):
            self.assertEqual(fast.solve(I,'hybrid-fill-branches',fill_leaves=(3,4))['path'],'groups')
            self.assertEqual(fast.solve(replace(I,m=I.m+1),'hybrid-fill-branches',fill_leaves=(3,4))['path'],'root_mass')
        J=two_branch_control()
        with patch.object(branch,'balanced_groups',return_value=None), \
             patch.object(fast,'solve_milp',wraps=fast.solve_milp) as fallback:
            r=fast.solve(J,'hybrid-fill-branches',fill_leaves=(3,5))
        self.assertEqual(r['branch_fill']['reason'],'reduced_grouping_failed')
        self.assertIs(fallback.call_args.args[0],J)


if __name__=='__main__':
    unittest.main()
