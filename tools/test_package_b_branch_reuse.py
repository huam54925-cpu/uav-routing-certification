"""Query-local capacity identity across splits, exact output order and safe failures."""
from dataclasses import replace
from unittest.mock import patch
import unittest

from check_package_b_branch_fill import shortfall_control, sparse_control
from check_package_b_fill_auto import two_branch_control
import tree_budget_branch_fill as branch
import tree_budget_fast as fast


class BranchReuseTests(unittest.TestCase):
    def test_success_ordered_bits_and_no_uncached_completion(self):
        I=two_branch_control()
        for leaves in ((3,5),(5,3)):
            old=fast.solve(I,'hybrid-fill-branches',fill_leaves=leaves,branch_fill_precheck=True)
            with patch.object(branch,'complete_leaf',side_effect=AssertionError('must use saved capacities')), \
                 patch.object(fast,'solve_milp',side_effect=AssertionError('must skip MILP')):
                r=fast.solve(I,'hybrid-fill-branches',fill_leaves=leaves,branch_fill_reuse=True)
            self.assertEqual((r['x'],r['y']),(old['x'],old['y']))
            self.assertEqual(r['branch_fill']['capacity_cache_entries'],8)

    def test_failures_never_construct_and_fallback_is_original(self):
        I=shortfall_control()
        for leaves in ((4,6),(6,4)):
            with patch.object(branch,'_complete_cached_leaf',side_effect=AssertionError('must fail before construction')), \
                 patch.object(branch,'complete_leaf',side_effect=AssertionError('must not use uncached construction')), \
                 patch.object(fast,'solve_milp',wraps=fast.solve_milp) as fallback:
                r=fast.solve(I,'hybrid-fill-branches',fill_leaves=leaves,branch_fill_reuse=True)
            d=r['branch_fill']
            self.assertEqual((d['construction_calls'],d['pattern_splits'],d['steps']),(0,0,[]))
            self.assertEqual(d['shortfall_leaves'],[4])
            self.assertIs(fallback.call_args.args[0],I)

    def test_large_splits_keep_origin_ids_and_order(self):
        I=sparse_control(2**80)
        for leaves in ((3,4),(4,3)):
            expected,_=branch.try_branch_fill(I,leaves,precheck=True)
            with patch.object(branch,'_complete_cached_leaf',wraps=branch._complete_cached_leaf) as calls:
                cert,d=branch.try_branch_fill(I,leaves,reuse_capacities=True)
            self.assertEqual(cert,expected)
            self.assertEqual((len(cert),d['base_patterns'],d['pattern_splits']),(4,2,2))
            tracked=calls.call_args_list[1].args[2]
            self.assertEqual(len(tracked),3)
            self.assertEqual(len({origin for row,count,origin in tracked}),2)
            self.assertTrue(all(0 <= origin < 2 for row,count,origin in tracked))

    def test_cache_does_not_cross_queries(self):
        I=sparse_control(3)
        cert,d=branch.try_branch_fill(I,(3,4),reuse_capacities=True)
        self.assertIsNotNone(cert)
        cert,d=branch.try_branch_fill(replace(I,T=1),(3,4),reuse_capacities=True)
        self.assertIsNone(cert)
        self.assertEqual([c['capacity'] for c in d['capacity_precheck']],[3,3])
        cert,d=branch.try_branch_fill(I,(4,3),reuse_capacities=True)
        self.assertIsNotNone(cert)

    def test_exact_check_rejects_corrupted_saved_capacity(self):
        I=two_branch_control()
        # Artificially excessive capacity would put all four visits on one route.
        intermediate=branch.without_leaf_demand(I,5)
        reduced=branch.without_leaf_demand(intermediate,3)
        patterns=fast.balanced_groups(reduced,[I.tree.linear_weight(I.s,v) for v in range(I.tree.n)])
        tracked=[(row,count,i) for i,(row,count) in enumerate(patterns)]
        bad_caps=tuple(100 if row[1] else 0 for row,count in patterns)
        with self.assertRaises(ValueError):
            branch._complete_cached_leaf(intermediate,3,tracked,bad_caps)

    def test_default_and_invalid_options(self):
        I=two_branch_control()
        r=fast.solve(I,'hybrid-fill-branches',fill_leaves=(3,5))
        self.assertNotIn('capacity_reuse',r['branch_fill'])
        for flag in (None,1,'true'):
            with self.assertRaises(ValueError):fast.solve(I,'hybrid-fill-branches',fill_leaves=(3,5),branch_fill_reuse=flag)
        with self.assertRaises(ValueError):fast.solve(I,'hybrid-retry',branch_fill_reuse=True)

    def test_three_way_paired_grid_and_differences(self):
        from bench_package_b_branch_reuse import MODES, cases, WARM_INSTANCE, summarize
        selected=cases();rows=[]
        for c in selected:
            for mi,mode in enumerate(MODES):
                kw=dict(branch_fill_precheck=mode=='precheck',branch_fill_reuse=mode=='reuse')
                r=fast.solve(c['I'],'hybrid-fill-branches',fill_leaves=c['leaves'],**kw)
                w=fast.solve(WARM_INSTANCE,'hybrid-fill-branches',fill_leaves=(4,6),**kw)
                for rep in range(5):
                    rows.append(dict(case=c['name'],mode=mode,rep=rep,status='feasible',phase='query',exit_code=0,
                        path=r['path'],warmup_path='ordered',wall_ns=(10+rep+(0,3,1)[mi])*1000000,
                        details=dict(branch_fill=r['branch_fill'],patterns=r['patterns'],warmup_branch_fill=w['branch_fill'])))
        table=summarize(selected,list(reversed(rows)))
        for t in table.values():
            self.assertEqual(t['comparisons']['reuse_minus_precheck']['paired_delta_ms'],-2)
            self.assertEqual(t['comparisons']['reuse_minus_sequential']['paired_delta_ms'],1)
        for bad in (rows[:-1],rows[:-1]+[rows[0]]):
            with self.assertRaises(ValueError):summarize(selected,bad)
        rows[0]['status']='wall_limit'
        self.assertNotIn('comparisons',summarize(selected,rows)[rows[0]['case']])


if __name__=='__main__':
    unittest.main()
