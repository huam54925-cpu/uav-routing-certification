"""Guard against publishing unpaired, censored, or invented grid results."""
from copy import deepcopy
import unittest

from bench_package_b_group_grid import METHODS, frozen_cases, observed_summary


class GridReportTests(unittest.TestCase):
    def setUp(self):
        self.cases = [dict(name='cell')]
        self.records = []
        # Paired median is -1 ms; difference of medians is +1 ms.
        for rep, (a, b) in enumerate(zip((1, 2, 3, 100, 101), (4, 1, 2, 99, 102))):
            for method, value in zip(METHODS, (a, b)):
                self.records.append(dict(case='cell', method=method, rep=rep,
                                         status='feasible', expected_match=True,
                                         path='groups', wall_ns=value*1000000))

    def test_pairing_not_difference_of_medians(self):
        g = observed_summary(self.cases, self.records, True)['cell']
        self.assertEqual(g['paired']['new_minus_old_ms'], -1)
        self.assertEqual(g['paired']['delta_range_ms'], [-1, 3])
        self.assertEqual(g['hybrid']['median_ms'], 3)
        self.assertEqual(g['hybrid-retry']['median_ms'], 4)

    def test_missing_and_duplicate_rejected(self):
        for records in (self.records[:-1], self.records+[self.records[0]],
                        self.records[:-1]+[self.records[0]]):
            with self.assertRaises(ValueError):
                observed_summary(self.cases, records, True)

    def test_censored_or_rejected_cell_has_no_delta(self):
        for status in ('wall_limit', 'solver_limit', 'python_rejected', 'solver_infeasible'):
            records = deepcopy(self.records)
            records[0].update(status=status, expected_match=False)
            g = observed_summary(self.cases, records, True)['cell']
            self.assertNotIn('paired', g)
            self.assertEqual(g['hybrid']['completed'], 4)
        self.assertNotIn('paired', observed_summary(self.cases, self.records, False)['cell'])

    def test_mixed_paths_remain_observed(self):
        self.records[0]['path'] = 'ordered'
        g = observed_summary(self.cases, self.records, True)['cell']
        self.assertEqual(g['hybrid']['paths'], {'ordered': 1, 'groups': 4})

    def test_frozen_grid_is_exact_and_distinct(self):
        cases = frozen_cases()
        self.assertEqual(len({c['x'] for c in cases}), 16)
        self.assertEqual({c['m'] for c in cases}, {3, 6, 24, 96})
        self.assertEqual({(c['epsilon'], c['T']) for c in cases},
                         {('0', '4'), ('1/8', '9/2'), ('1/4', '5'), ('1/2', '6')})


if __name__ == '__main__':
    unittest.main()
