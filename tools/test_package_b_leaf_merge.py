"""Boundary regressions for exact sparse leaf compression."""
from dataclasses import replace
from fractions import Fraction
import unittest
from unittest.mock import patch

from check_package_b_leaf_merge import audit_lift, fixed_cases, hub
from tree_budget_fast import Instance
from tree_budget_leaf_merge import checked_patterns, merge_leaves, solve_merged


class LeafMergeTests(unittest.TestCase):
    def test_tight_bound_and_projection_coalescing(self):
        for d in (2,3,7):
            I=hub([1]*d,d,1,1);M=merge_leaves(I,range(2,d+2))
            source=[((0,1,1),d)];lifted=M.restore(source)
            self.assertEqual(len(lifted),d)
            self.assertEqual(M.project(lifted),source)
            audit_lift(M,source,lifted)

    def test_large_mass_no_route_expansion(self):
        name,I,leaves=next(c for c in fixed_cases() if c[0]=='large_multiplicity')
        M=merge_leaves(I,leaves);source=[((0,1,4),I.m)]
        lifted=M.restore(source)
        self.assertLessEqual(len(lifted),4)
        audit_lift(M,source,lifted)

    def test_partial_full_and_zero_capacity_classes(self):
        I=hub([5,13],7,1,5);M=merge_leaves(I,[2,3])
        source=[((0,1,0),1),((0,1,2),4),((0,1,5),2)]
        lifted=M.restore(source)
        self.assertEqual(len(lifted),4)
        audit_lift(M,source,lifted)
        I=hub([4,14],7,1,5);M=merge_leaves(I,[2,3]);lifted=M.restore(source)
        self.assertEqual(len(lifted),3)  # partial class, but t is divisible by a
        audit_lift(M,source,lifted)

    def test_empty_fleet_and_zero_demands(self):
        I=hub([0,0],0,-1,-99);M=merge_leaves(I,[2,3])
        self.assertEqual(M.project([]),[]);self.assertEqual(M.restore([]),[])
        I=hub([0,0],3,0,0);M=merge_leaves(I,[2,3]);source=[((0,1,0),3)]
        self.assertEqual(M.restore(source),[((0,1,0,0),3)])

    def test_renumbering_and_effective_fee(self):
        I=Instance.read(dict(root=3,parents=[2,2,3,3],H=[1,2,2,999],
                             s=['-5/6','-5/6','1/3',99],m=2,T=0))
        M=merge_leaves(I,[1,0])
        self.assertEqual(M.new_to_old,(1,2,3));self.assertEqual(M.old_to_new,(0,0,1,2))
        self.assertEqual(M.compressed.tree.root,2)
        self.assertEqual(M.compressed.tree.linear_weight(M.compressed.s,M.z),Fraction(-1,2))
        source=[((1,1,0),1),((2,1,0),1)]
        audit_lift(M,source,M.restore(source))

    def test_invalid_groups_and_exact_comparison(self):
        I=hub([1,1,1],3,1,1)
        for leaves in ([],[2],[2,2],[2,99],[True,2],[0,2],[1,2]):
            with self.assertRaises(ValueError):merge_leaves(I,leaves)
        J=Instance.read(dict(root=0,parents=[0,0,0],H=[0,1,1],s=[0,1,1],m=2,T=1))
        with self.assertRaises(ValueError):merge_leaves(J,[1,2])
        J=Instance.read(dict(root=0,parents=[0,0,1,2,1],H=[0,1,1,1,1],s=[0]*5,m=1,T=0))
        with self.assertRaises(ValueError):merge_leaves(J,[2,4])  # internal vertex
        with self.assertRaises(ValueError):merge_leaves(J,[3,4])  # different parents
        weights=list(I.s);weights[3]+=Fraction(1,10**30)
        with self.assertRaises(ValueError):merge_leaves(replace(I,s=tuple(weights)),[2,3])

    def test_reject_invalid_certificates(self):
        I=hub([1,1],2,1,1);M=merge_leaves(I,[2,3])
        for cert in ([((0,1,1),0)],[((0,1,-1),2)],[((0,1),2)],
                     [((1,1,1),2)],[((0,1,2),2)],[((0,0,1),2)]):
            with self.assertRaises(ValueError):M.restore(cert)
        self.assertEqual(checked_patterns(M.compressed,[((0,1,1),1),((0,1,1),1)]),[((0,1,1),2)])

    def test_wrapper_exports_original_instance(self):
        I=hub([1,1],2,1,1)
        r=solve_merged(I,[2,3]);self.assertEqual(r['x'],I.wire())
        self.assertEqual(r['merge_stats']['restored_patterns'],2)
        with patch('tree_budget_leaf_merge.solve',return_value={'status':'size_limit','path':'plain'}):
            r=solve_merged(I,[2,3],'plain')
        self.assertEqual(r['status'],'size_limit');self.assertNotIn('x',r)


if __name__=='__main__':
    unittest.main()
