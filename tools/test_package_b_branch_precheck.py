"""Capacity preflight must reject before completion and preserve original fallback."""
import unittest
from unittest.mock import patch

from check_package_b_branch_fill import shortfall_control, sparse_control
from check_package_b_fill_auto import two_branch_control
import tree_budget_branch_fill as branch
import tree_budget_fast as fast


class BranchPrecheckTests(unittest.TestCase):
    def test_both_orders_detect_shortfall_without_construction(self):
        I=shortfall_control()
        for leaves in ((4,6),(6,4)):
            with patch.object(branch,'complete_leaf',side_effect=AssertionError('must not construct')), \
                 patch.object(fast,'solve_milp',wraps=fast.solve_milp) as fallback:
                r=fast.solve(I,'hybrid-fill-branches',fill_leaves=leaves,branch_fill_precheck=True)
            d=r['branch_fill']
            self.assertEqual((r['status'],r['path']),('feasible','ordered'))
            self.assertEqual(d['shortfall_leaves'],[4])
            self.assertEqual({c['leaf']:(c['capacity'],c['demand']) for c in d['capacity_precheck']},
                             {4:(5,6),6:(4,4)})
            self.assertEqual((d['construction_calls'],d['pattern_splits'],d['steps']),(0,0,[]))
            self.assertEqual(fallback.call_count,1)
            self.assertIs(fallback.call_args.args[0],I)
            self.assertIs(fallback.call_args.args[2],True)

    def test_success_retains_original_certificate_and_order(self):
        I=two_branch_control()
        for leaves in ((3,5),(5,3)):
            old=fast.solve(I,'hybrid-fill-branches',fill_leaves=leaves)
            with patch.object(fast,'solve_milp',side_effect=AssertionError('must skip MILP')), \
                 patch.object(branch,'complete_leaf',wraps=branch.complete_leaf) as calls:
                new=fast.solve(I,'hybrid-fill-branches',fill_leaves=leaves,branch_fill_precheck=True)
            self.assertEqual((new['x'],new['y']),(old['x'],old['y']))
            self.assertEqual(new['patterns'],4)
            self.assertEqual([c.args[1] for c in calls.call_args_list],list(leaves))
            self.assertEqual(new['branch_fill']['shortfall_leaves'],[])

    def test_actual_two_splits_and_large_multiplicity(self):
        I=sparse_control(2**80)
        cert,d=branch.try_branch_fill(I,(3,4),precheck=True)
        self.assertEqual((d['base_patterns'],len(cert)),(2,4))
        self.assertEqual((d['construction_calls'],d['pattern_splits']),(2,2))

    def test_same_branch_still_skips(self):
        with patch.object(branch,'complete_leaf',side_effect=AssertionError('same branch')):
            r=fast.solve(two_branch_control(),'hybrid-fill-branches',fill_leaves=(3,4),branch_fill_precheck=True)
        self.assertEqual(r['branch_fill']['reason'],'same_root_branch')
        self.assertEqual(r['path'],'ordered')

    def test_default_sequential_mode_and_invalid_options(self):
        I=shortfall_control()
        old=fast.solve(I,'hybrid-fill-branches',fill_leaves=(6,4))
        self.assertEqual([s['reason'] for s in old['branch_fill']['steps']],['filled','capacity_shortfall'])
        self.assertNotIn('capacity_precheck',old['branch_fill'])
        with self.assertRaises(ValueError):fast.solve(I,'hybrid-retry',branch_fill_precheck=True)
        for flag in (1,'yes',None):
            with self.assertRaises(ValueError):fast.solve(I,'hybrid-fill-branches',fill_leaves=(6,4),branch_fill_precheck=flag)

    def test_precheck_summary_pairing_and_incomplete_grid(self):
        from bench_package_b_branch_precheck import cases, MODES, WARM_INSTANCE, summarize
        selected=cases();rows=[]
        for ci,c in enumerate(selected):
            for mi,mode in enumerate(MODES):
                r=fast.solve(c['I'],'hybrid-fill-branches',fill_leaves=c['leaves'],branch_fill_precheck=bool(mi))
                warm=fast.solve(WARM_INSTANCE,'hybrid-fill-branches',fill_leaves=(4,6),branch_fill_precheck=bool(mi))
                for rep in range(5):
                    rows.append(dict(case=c['name'],mode=mode,rep=rep,status='feasible',phase='query',exit_code=0,
                        path=r['path'],warmup_path='ordered',wall_ns=(10+rep+mi*(ci-1))*1000000,
                        details=dict(branch_fill=r['branch_fill'],patterns=r['patterns'],warmup_branch_fill=warm['branch_fill'])))
        table=summarize(selected,list(reversed(rows)))
        self.assertEqual([table[c['name']]['paired_delta_ms'] for c in selected],[-1,0,1])
        for bad in (rows[:-1],rows[:-1]+[rows[0]]):
            with self.assertRaises(ValueError):summarize(selected,bad)
        rows[0]['status']='wall_limit'
        self.assertNotIn('paired_delta_ms',summarize(selected,rows)[rows[0]['case']])

    def test_gate_rejects_nonzero_construction_on_failure(self):
        from bench_package_b_branch_precheck import check_result
        r=fast.solve(shortfall_control(),'hybrid-fill-branches',fill_leaves=(6,4),branch_fill_precheck=True)
        r['branch_fill']['construction_calls']=1
        with self.assertRaises(ValueError):check_result('shortfall_6_4','precheck',r)


if __name__=='__main__':
    unittest.main()
