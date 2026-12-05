"""Guard the three-way paired grid and avoid reporting incomplete measurements."""
import copy
import unittest

from bench_package_b_wrong_leaf import METHODS, summarize


def records():
    details = [None,
        dict(leaf=4,demand=6,capacity=5,base_patterns=2,reason='capacity_shortfall',attempts=1),
        dict(leaf=2,demand=4,capacity=4,base_patterns=2,reason='filled',result_patterns=2)]
    return [dict(rep=rep,method=method,status='feasible',phase='query',exit_code=0,
        warmup_path='ordered',path='leaf_fill' if j==2 else 'ordered',
        wall_ns=(10+rep+(2 if j==1 else -3 if j==2 else 0))*1000000,
        details=dict(leaf_fill=copy.deepcopy(details[j])))
        for rep in range(5) for j,method in enumerate(METHODS)]


class PairedSummaryTests(unittest.TestCase):
    def test_pairing_uses_rep_and_difference_sign(self):
        result=summarize(list(reversed(records())))
        self.assertTrue(result['complete'])
        self.assertEqual([r['auto_minus_retry_ms'] for r in result['rounds']],[2]*5)
        self.assertEqual([r['auto_minus_explicit_ms'] for r in result['rounds']],[5]*5)

    def test_duplicate_or_missing_rejected(self):
        rows=records()
        for bad in (rows[:-1],rows[:-1]+[rows[0]],rows+[rows[0]]):
            with self.assertRaises(ValueError):summarize(bad)

    def test_limit_suppresses_comparison(self):
        rows=records();rows[0]['status']='wall_limit'
        result=summarize(rows)
        self.assertFalse(result['complete'])
        self.assertNotIn('rounds',result)

    def test_wrong_candidate_or_missing_milp_warmup_rejected(self):
        rows=records();rows[1]['details']['leaf_fill']['leaf']=2
        with self.assertRaises(ValueError):summarize(rows)
        rows=records();rows[0]['warmup_path']='groups'
        with self.assertRaises(ValueError):summarize(rows)


if __name__=='__main__':
    unittest.main()
