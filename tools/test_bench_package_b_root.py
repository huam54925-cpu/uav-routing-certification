"""Paired signs, completeness and failures must survive benchmark aggregation."""
import unittest
from unittest.mock import patch

from bench_package_b_root import cases, MODES, summarize


def rows():
    return [dict(case=c['name'], mode=m, rep=i, status='feasible', phase='query', exit_code=0,
                 wall_ns=times[i]*1000000, warmup_path='ordered' if m == 'A' else 'root_split',
                 details=dict(warmup_result={}))
            for c in cases() for m, times in zip(MODES, ([10, 20, 30, 40, 50],
                 [9, 22, 27, 44, 45], [11, 18, 33, 36, 55])) for i in range(5)]


class SummaryTests(unittest.TestCase):
    def test_round_alignment_and_signs(self):
        with patch('bench_package_b_root.check_result'):
            table = summarize(list(reversed(rows())))
        for t in table.values():
            self.assertEqual(t['median_ms'], dict(A=30, B=27, C=33))
            self.assertEqual(t['comparisons']['B_minus_A'],
                             dict(per_round_delta_ms=[-1, 2, -3, 4, -5], median_delta_ms=-1))
            self.assertEqual(t['comparisons']['C_minus_B'],
                             dict(per_round_delta_ms=[2, -4, 6, -8, 10], median_delta_ms=2))

    def test_missing_duplicate_and_extra_rejected(self):
        original = rows()
        for bad in (original[:-1], original+[original[0]], original[:-1]+[original[0]]):
            with self.assertRaises(ValueError): summarize(bad)

    def test_limits_errors_and_nonquery_do_not_get_medians(self):
        for update in (dict(status='wall_limit'), dict(status='solver_limit'), dict(status='size_limit'),
                       dict(status='numeric_limit'), dict(status='worker_exit'), dict(exit_code=1), dict(phase='warmup')):
            data = rows(); data[0].update(update)
            with patch('bench_package_b_root.check_result'):
                table = summarize(data)
            t = table[data[0]['case']]
            self.assertFalse(t['complete']); self.assertNotIn('median_ms', t)

    def test_path_and_warmup_gate(self):
        data = rows(); data[0]['warmup_path'] = 'groups'
        with self.assertRaises(ValueError): summarize(data)
        data = rows()
        with patch('bench_package_b_root.check_result', side_effect=AssertionError('wrong path')):
            with self.assertRaises(AssertionError): summarize(data)


if __name__ == '__main__':
    unittest.main()
