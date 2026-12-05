"""Untimed prototype: fill two positive-fee leaves in disjoint root branches.

See docs/PACKAGE_B_BRANCH_FILL.md. Only sparse multiplicities are manipulated.
"""
from tree_budget_fast import balanced_groups
from tree_budget_leaf_fill import complete_leaf, validate_leaf, without_leaf_demand
from tree_budget_leaf_merge import checked_patterns


def root_branch(I, vertex):
    """The root child above a validated non-root vertex (root need not be 0)."""
    while I.tree.parent[vertex] != I.tree.root:
        vertex = I.tree.parent[vertex]
    return vertex


def validate_pair(I, leaves):
    if leaves is None:
        raise ValueError('select exactly two distinct positive-fee structural leaves')
    leaves = tuple(leaves)
    if len(leaves) != 2:
        raise ValueError('select exactly two distinct positive-fee structural leaves')
    for leaf in leaves:
        validate_leaf(I, leaf)
    if leaves[0] == leaves[1]:
        raise ValueError('select two distinct leaves')
    return leaves


def complete_branch_leaves(I, leaves, patterns, *, precheck=False):
    """Complete a fixed certificate with both demands removed, in the given order.

    Failure applies only to this fixed grouping, never to global feasibility.
    """
    x, y = validate_pair(I, leaves)
    branches = [root_branch(I, x), root_branch(I, y)]
    details = dict(leaves=[x,y], branches=branches, steps=[])
    if branches[0] == branches[1]:
        return None, dict(details, reason='same_root_branch')
    intermediate = without_leaf_demand(I, y)
    reduced = without_leaf_demand(intermediate, x)
    patterns = checked_patterns(reduced, patterns)
    base_count = len(patterns)
    details['base_patterns'] = base_count
    if precheck:
        # The base has both leaf columns zero. Disjoint branches use disjoint rows,
        # so both capacities can be checked before constructing any completion rows.
        costs = [I.tree.row_cost(I.s,row) for row,count in patterns]
        checks = []
        for leaf in (x,y):
            weight = validate_leaf(I,leaf)
            parent = I.tree.parent[leaf]
            capacity = sum(count*((I.T-cost)//weight) for (row,count),cost in zip(patterns,costs)
                           if row[parent])
            checks.append(dict(leaf=leaf,demand=I.H[leaf],capacity=capacity,
                               reason='capacity_ok' if capacity >= I.H[leaf] else 'capacity_shortfall'))
        shortfalls = [c['leaf'] for c in checks if c['capacity'] < c['demand']]
        details.update(capacity_precheck=checks,shortfall_leaves=shortfalls,
                       construction_calls=0,pattern_splits=0)
        if shortfalls:
            return None, dict(details,reason='capacity_shortfall')
    for target, leaf in ((intermediate,x),(I,y)):
        if precheck:
            details['construction_calls'] += 1
            before = len(patterns)
        patterns, step = complete_leaf(target, leaf, patterns)
        details['steps'].append(step)
        if patterns is None:
            return None, dict(details, reason=step['reason'])
        if precheck:
            # Input rows are distinct and have this leaf column zero; completing that
            # column cannot merge distinct rows. The increase counts actual splits.
            details['pattern_splits'] += len(patterns)-before
    if len(patterns) > base_count + 2:
        raise AssertionError('two fills exceeded r+2 sparse pattern bound')
    return patterns, dict(details, reason='filled', result_patterns=len(patterns))


def try_branch_fill(I, leaves, *, precheck=False):
    x, y = validate_pair(I, leaves)
    branches = [root_branch(I,x),root_branch(I,y)]
    details = dict(leaves=[x,y],branches=branches,steps=[])
    if branches[0] == branches[1]:
        return None, dict(details, reason='same_root_branch')
    reduced = without_leaf_demand(without_leaf_demand(I,y),x)
    weights = [I.tree.linear_weight(I.s,v) for v in range(I.tree.n)]
    patterns = balanced_groups(reduced, weights)
    if patterns is None:
        return None, dict(details, reason='reduced_grouping_failed')
    return complete_branch_leaves(I,(x,y),patterns,precheck=precheck)
