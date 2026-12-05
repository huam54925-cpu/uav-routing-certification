"""Frozen family and complete-pair statistics checks."""
from copy import deepcopy
import unittest

from bench_package_b_merge_fallback import METHODS, REPS, TARGET_SHA256, fixed_cases, summarize
from package_b_local import digest, tsv
from tree_budget_leaf_merge import merge_leaves


class MergeFallbackTests(unittest.TestCase):
    def test_family_variables_and_original_witness(self):
        cc=list(fixed_cases())  # verifies both grouping orders fail and checks known witnesses
        self.assertEqual(len(cc),6)
        self.assertEqual(digest(tsv((c['name'],c['I'].wire(),','.join(map(str,c['leaves'])))
                                   for c in cc)),TARGET_SHA256)
        for c in cc:
            I=c['I'];J=merge_leaves(I,c['leaves']).compressed
            self.assertEqual(c['known']['x'],I.wire())
            self.assertEqual(I.m*(I.tree.n-1),c['variables']['original'])
            self.assertEqual(J.m*(J.tree.n-1),c['variables']['merged'])

    def records(self):
        return [dict(case='x',variant=v,rep=i,status='feasible',path='ordered',
                     exit_code=0,phase='query',wall_ns=t+i,
                     stages={k:10 for k in ('compress_ns','solve_ns','restore_ns','export_ns')})
                for i in range(REPS) for v,t in zip(METHODS,(100,50))]

    def test_complete_and_limited_pairs(self):
        cc=[dict(name='x',variables=dict(original=14,merged=8))];rr=self.records()
        r=summarize(cc,rr)['x'];self.assertTrue(r['complete'])
        self.assertEqual(r['delta_ms'],-50/1e6)
        for status,path in [('wall_limit','ordered'),('solver_limit','ordered'),('feasible','groups')]:
            changed=deepcopy(rr);changed[-1].update(status=status,path=path)
            result=summarize(cc,changed)['x']
            self.assertFalse(result['complete']);self.assertNotIn('delta_ms',result)
            self.assertEqual(sum(result['statuses']['merged'].values()),5)

    def test_missing_duplicate_unexpected_trial(self):
        cc=[dict(name='x',variables=dict(original=14,merged=8))];rr=self.records()
        wrong=deepcopy(rr);wrong[-1]['rep']=9
        for records in (rr[:-1],rr+rr[:1],wrong):
            with self.assertRaises(ValueError):summarize(cc,records)


if __name__=='__main__':
    unittest.main()
