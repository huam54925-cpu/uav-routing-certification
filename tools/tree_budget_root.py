"""Compact root-branch search; lift sparse local certificates to original columns.

Semantic reference: TreeBudgetRootFactorization / BranchCertificate / BranchSearch.
This Python compaction is independently checked, not extracted from those proofs.
"""
from dataclasses import dataclass
from time import perf_counter

import tree_budget_fast as fast
from tree_budget_leaf_merge import checked_patterns


class MilpBudget:
    """One query's cumulative MILP allowance, including model building/checking.

    Fast paths do not spend this allowance. A local backend gets only the amount
    remaining after earlier calls and its own model construction. No global timer.
    """
    def __init__(self, seconds):
        self.remaining = seconds
        self.started = None
        self.branch = None
        self.fallback_calls = 0
        self.models = []

    def model_allowance(self, shape, bounds_size):
        allowance = max(0., self.remaining - (perf_counter() - self.started))
        if shape[1] != bounds_size:
            raise AssertionError('model columns and bounds disagree')
        self.models.append(dict(root_child=self.branch, variables=shape[1],
                                constraints=shape[0], seconds=allowance,
                                backend_called=allowance > 0))
        return allowance

    def run(self, I, weights, ordered, max_vars):
        self.fallback_calls += 1
        if self.remaining <= 0:
            return dict(status='solver_limit',path='ordered' if ordered else 'plain',
                        message='shared MILP budget exhausted')
        self.started = perf_counter()
        try:
            return fast.solve_milp(I,weights,ordered,self.remaining,max_vars,_budget=self)
        finally:
            self.remaining = max(0.,self.remaining - (perf_counter()-self.started))
            self.started = None


@dataclass(frozen=True)
class RootBranch:
    original: fast.Instance
    local: fast.Instance
    child: int
    new_to_old: tuple
    old_to_new: tuple

    def restore(self, patterns):
        # Check the compact instance before lifting, then the whole instance at export.
        patterns = checked_patterns(self.local,patterns)
        result = []
        for row,count in patterns:
            lifted = [0]*self.original.tree.n
            for j,v in enumerate(self.new_to_old):
                lifted[v] = row[j]
            if self.original.tree.row_cost(self.original.s,lifted) != self.local.tree.row_cost(self.local.s,row):
                raise AssertionError('branch compaction changed exact row cost')
            result.append((tuple(lifted),count))
        return result


def compact_branch(I, child):
    if child not in I.tree.children(I.tree.root):
        raise ValueError('expected an original root child')
    subtree = [child]
    for v in subtree:
        subtree.extend(I.tree.children(v))
    # Monotone numbering preserves original-ID candidate ties and child traversal.
    vertices = tuple(sorted([I.tree.root]+subtree))
    inverse = [-1]*I.tree.n
    for j,v in enumerate(vertices):
        inverse[v] = j
    local = fast.Instance.read(dict(root=inverse[I.tree.root],
        parents=[inverse[I.tree.parent[v]] for v in vertices],
        H=[I.H[v] for v in vertices],s=[str(I.s[v]) for v in vertices],
        m=I.H[child],T=str(I.T)))
    for j,v in enumerate(vertices):
        if local.tree.linear_weight(local.s,j) != I.tree.linear_weight(I.s,v):
            raise AssertionError('branch compaction changed effective fee')
    return RootBranch(I,local,child,vertices,tuple(inverse))


def solve_by_root(I, seconds, max_vars, *, ordered=True):
    budget = MilpBudget(seconds)
    records = []

    def finish(result):
        return dict(result,root_split=dict(branches=records,milp_models=budget.models,
            fallback='ordered' if ordered else 'plain',
            milp_calls=sum(e['backend_called'] for e in budget.models),
            fallback_calls=budget.fallback_calls,milp_seconds_remaining=budget.remaining,
            whole_variables=I.m*(I.tree.n-1)))

    children = I.tree.children(I.tree.root)
    if sum(I.H[u] for u in children) != I.m:
        return finish(dict(status='infeasible_exact',path='root_mass'))
    patterns = []
    for child in children:
        branch = compact_branch(I,child)
        local = branch.local
        budget.branch = child
        r = fast.solve(local,'hybrid-fill-auto',seconds,max_vars,
                       _milp_budget=budget,_fallback_ordered=ordered)
        record = dict(root_child=child,new_to_old=branch.new_to_old,old_to_new=branch.old_to_new,
                      routes=local.m,variables=local.m*(local.tree.n-1),status=r['status'],path=r['path'])
        if 'fill_attempts' in r:
            record['fill_attempts'] = [dict(a,original_leaf=branch.new_to_old[a['leaf']])
                                       for a in r['fill_attempts']]
        records.append(record)
        if r['status'] != 'feasible':
            # Limit/error statuses remain undecided; no partial certificate escapes.
            return finish(dict(status=r['status'],path='root_split',failed_branch=child,
                               message=r.get('message',r['path'])))
        decoded = fast.decode_records(local.tree.n,r['y'])
        if decoded is None:
            raise AssertionError('local solver emitted invalid records')
        patterns.extend(branch.restore([(row,count) for count,row in decoded]))
        record['patterns'] = r['patterns']
    return finish(fast.export(I,patterns,'root_split'))
