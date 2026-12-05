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


def complete_branch_leaves(I, leaves, patterns):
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
    for target, leaf in ((intermediate,x),(I,y)):
        patterns, step = complete_leaf(target, leaf, patterns)
        details['steps'].append(step)
        if patterns is None:
            return None, dict(details, reason=step['reason'])
    if len(patterns) > base_count + 2:
        raise AssertionError('two fills exceeded r+2 sparse pattern bound')
    return patterns, dict(details, reason='filled', result_patterns=len(patterns))


def try_branch_fill(I, leaves):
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
    return complete_branch_leaves(I,(x,y),patterns)
