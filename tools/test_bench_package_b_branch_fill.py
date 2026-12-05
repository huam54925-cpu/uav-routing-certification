"""Guard configuration identity, paired differences and common warmup metadata."""
import copy
import unittest

from bench_package_b_branch_fill import METHODS, WARM_INSTANCE, cases, summarize
from tree_budget_fast import solve


def records():
    selected=cases();rows=[]
    warm={m:solve(WARM_INSTANCE,m,fill_leaves=(4,6) if m==METHODS[1] else None) for m in METHODS}
    for ci,c in enumerate(selected):
        for mi,m in enumerate(METHODS):
            r=solve(c['I'],m,fill_leaves=c['leaves'] if mi else None)
            for rep in range(5):
                rows.append(dict(case=c['name'],method=m,rep=rep,status='feasible',phase='query',exit_code=0,
                    path=r['path'],warmup_path='ordered',wall_ns=(10+rep+mi*(ci-1))*1000000,
                    details=dict(branch_fill=copy.deepcopy(r.get('branch_fill')),
                                 warmup_branch_fill=copy.deepcopy(warm[m].get('branch_fill')))))
    return selected,rows


class BranchBenchmarkTests(unittest.TestCase):
    def test_pairing_keeps_same_input_different_leaf_orders(self):
        selected,rows=records()
        self.assertEqual(selected[1]['I'].wire(),selected[2]['I'].wire())
        table=summarize(selected,list(reversed(rows)))
        self.assertEqual([table[c['name']]['paired_delta_ms'] for c in selected],[-1,0,1])

    def test_missing_duplicate_and_limit(self):
        selected,rows=records()
        for bad in (rows[:-1],rows[:-1]+[rows[0]],rows+rows[:1]):
            with self.assertRaises(ValueError):summarize(selected,bad)
        rows[0]['status']='wall_limit'
        self.assertNotIn('paired_delta_ms',summarize(selected,rows)[rows[0]['case']])

    def test_second_failure_must_include_first_success(self):
        selected,rows=records()
        r=next(r for r in rows if r['case']=='shortfall_6_4' and r['method']==METHODS[1])
        r['details']['branch_fill']['steps']=r['details']['branch_fill']['steps'][1:]
        with self.assertRaises(ValueError):summarize(selected,rows)

    def test_warmup_always_uses_first_failure_order(self):
        selected,rows=records()
        r=next(r for r in rows if r['case']=='shortfall_6_4' and r['method']==METHODS[1])
        r['details']['warmup_branch_fill']=copy.deepcopy(r['details']['branch_fill'])
        with self.assertRaises(ValueError):summarize(selected,rows)
        selected,rows=records();rows[0]['warmup_path']='groups'
        with self.assertRaises(ValueError):summarize(selected,rows)


if __name__=='__main__':
    unittest.main()
