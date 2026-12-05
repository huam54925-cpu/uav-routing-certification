"""Mechanism and transport regressions for the opt-in sibling-leaf retry."""
import asyncio
from dataclasses import replace
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import bench_package_b_native as bench
from bench_package_b_retry import WARM, WARM_DATA, cases, summarize
from package_b_local import ROOT
import tree_budget_fast as fast


def hub(fees, demand, budget):
    return fast.Instance.read(dict(root=0, parents=[0,0]+[1]*len(fees), H=[0,2,*demand],
                                   s=[0,0,*fees],m=2,T=budget))


def weights(I):
    return [I.tree.linear_weight(I.s,v) for v in range(I.tree.n)]


class RetryTests(unittest.TestCase):
    def test_four_sizes_recover_fixed_rows(self):
        f=json.loads((ROOT/'verification/fixtures/package_b_holdout_v1.json').read_text())['scale_family']
        for k in f['factors']:
            I=fast.Instance.read(dict(root=f['root'],parents=f['parents'],H=[k*h for h in f['H']],
                                      s=f['s'],m=k*f['m'],T=f['optimum']))
            with patch.object(fast,'solve_milp',side_effect=AssertionError('unexpected MILP')):
                r=fast.solve(I,'hybrid-retry')
            self.assertEqual(r['path'],'groups_retry')
            rows=fast.decode_records(I.tree.n,r['y'])
            self.assertEqual({tuple(row):count for count,row in rows},{tuple(row):k for row in f['base_rows']})
            self.assertEqual(r['x'],I.wire())

    def test_keep_first_success(self):
        I=hub([3,2,2,3,2],[1]*5,6)
        order=fast.sibling_leaf_order(I,weights(I))
        self.assertIsNone(fast.balanced_groups(replace(I,order=order),weights(I)))
        old=fast.solve(I,'hybrid')
        with patch.object(fast,'sibling_leaf_order',side_effect=AssertionError('first pass succeeded')):
            self.assertEqual(fast.solve(I,'hybrid-retry'),old)

    def test_eligibility_and_stability(self):
        I=fast.Instance.read(dict(root=0,parents=[0,0,0,1,1,1,1,1,1,8],
                                  H=[0,1,1,1,1,1,1,0,1,1],s=[0,2,99,0,3,3,-3,100,100,0],m=2,T=1000))
        self.assertEqual(fast.sibling_leaf_order(I,weights(I)),(0,1,2,4,5,3,6,7,8,9))

    def test_fallback_uses_original_and_skips_identical_order(self):
        for I, calls in [(hub([1,2],[4,1],3),2),(hub([2,1],[1,4],3),1)]:
            with patch.object(fast,'balanced_groups',wraps=fast.balanced_groups) as groups, \
                 patch.object(fast,'solve_milp',wraps=fast.solve_milp) as milp:
                r=fast.solve(I,'hybrid-retry')
                self.assertEqual(groups.call_count,calls)
                self.assertIs(milp.call_args.args[0],I)
                self.assertTrue(milp.call_args.args[2])
            self.assertEqual((r['status'],r['path']),('feasible','ordered'))
            self.assertEqual(r['x'],I.wire())
        self.assertEqual(fast.solve(I,'hybrid-plain')['path'],'plain')

    def test_frozen_new_pool_and_forced_milp_warmup(self):
        with tempfile.TemporaryDirectory() as d:
            pool=cases(Path(d),'new')
            self.assertEqual(len(pool),12)
            self.assertTrue(all(c['expected'] for c in pool))
            for method in ('hybrid','hybrid-retry'):
                command=[sys.executable,str(ROOT/'tools/bench_package_b_retry.py'),'--worker',method]
                r,y=asyncio.run(bench.trial(command,WARM,4,Path(d)/method,os.environ.copy(),
                                           warm=WARM,expected_warm_path='ordered'))
                self.assertEqual((r['status'],r['warmup_path'],r['path']),('feasible','ordered','ordered'))
                self.assertTrue(bench.valid_witness(WARM,y))
                self.assertTrue(bench.valid_witness(WARM,r['warmup_y']))

    def test_bad_warmup_does_not_start_query(self):
        I=fast.Instance.read(WARM_DATA)
        y=fast.export(I,[((0,1,3,0),1),((0,1,1,1),1)],'test')['y']
        code="import sys\ninput()\nprint('feasible\\tgroups\\t'+sys.argv[1],flush=True)\nassert not sys.stdin.readline()\n"
        with tempfile.TemporaryDirectory() as d:
            r,_=asyncio.run(bench.trial([sys.executable,'-c',code,y],WARM,4,Path(d)/'stderr',
                                       os.environ.copy(),warm=WARM,expected_warm_path='ordered'))
        self.assertEqual((r['status'],r['phase']),('protocol_error','warmup'))

    def test_incomplete_pairs_have_no_delta(self):
        records=[dict(case='x',method=m,rep=0,status='feasible',path='groups',expected_match=True,wall_ns=t)
                 for m,t in [('hybrid',100),('hybrid-retry',50)]]
        selected=[dict(name='x',expected=True)]
        self.assertEqual(summarize(selected,records,('hybrid','hybrid-retry'),1,True)['x']['paired']['old_over_new'],2)
        self.assertNotIn('paired',summarize(selected,records,('hybrid','hybrid-retry'),1,False)['x'])
        records[-1]['status']='wall_limit'
        self.assertNotIn('paired',summarize(selected,records,('hybrid','hybrid-retry'),1,True)['x'])
        with self.assertRaises(ValueError):
            summarize(selected,records+records[:1],('hybrid','hybrid-retry'),1,True)


if __name__=='__main__':
    unittest.main()
