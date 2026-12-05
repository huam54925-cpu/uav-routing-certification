"""Complete one positive-fee non-root-parent leaf in fixed sparse route patterns."""
from dataclasses import replace
from heapq import nsmallest

from tree_budget_fast import balanced_groups, natural
from tree_budget_leaf_merge import checked_patterns


def select_fill_leaf(I, weights=None):
    """One experimental candidate: demand descending, exact fee then vertex ascending."""
    candidates = select_fill_leaves(I, weights, limit=1)
    return candidates[0] if candidates else None


def select_fill_leaves(I, weights=None, *, limit=2):
    """Return at most limit candidates in the existing exact selection order."""
    if type(limit) is not int or limit not in (1, 2):
        raise ValueError('fill candidate limit must be 1 or 2')
    if weights is None:
        weights = [I.tree.linear_weight(I.s,v) for v in range(I.tree.n)]
    parents = {I.tree.parent[v] for v in I.order[1:]}
    candidates = (v for v in I.order[1:] if v not in parents
                  and I.tree.parent[v] != I.tree.root and I.H[v] > 0 and weights[v] > 0)
    return nsmallest(limit, candidates, key=lambda v: (-I.H[v],weights[v],v))


def validate_leaf(I, leaf):
    if (not natural(leaf) or leaf >= I.tree.n or leaf == I.tree.root
            or I.tree.parent[leaf] == I.tree.root or I.tree.children(leaf)):
        raise ValueError('fill leaf must be a structural leaf of a non-root parent')
    weight = I.tree.linear_weight(I.s, leaf)
    if weight <= 0:
        raise ValueError('fill leaf must have strictly positive effective fee')
    return weight


def without_leaf_demand(I, leaf):
    validate_leaf(I, leaf)
    H = list(I.H); H[leaf] = 0
    return replace(I, H=tuple(H))


def complete_leaf(I, leaf, patterns):
    """Necessary/sufficient capacity test for these fixed other columns, not for I globally.

    Return (None, details) on capacity shortage. Natural counts are never expanded.
    """
    weight = validate_leaf(I, leaf)
    reduced = without_leaf_demand(I, leaf)
    patterns = checked_patterns(reduced, patterns)
    parent = I.tree.parent[leaf]
    capacities = []
    for row, count in patterns:
        cost = I.tree.row_cost(I.s, row)
        cap = (I.T-cost)//weight if row[parent] else 0
        capacities.append(cap)
    total = sum(count*cap for (_,count),cap in zip(patterns,capacities))
    details = dict(leaf=leaf,demand=I.H[leaf],capacity=total,base_patterns=len(patterns))
    if total < I.H[leaf]:
        return None, dict(details,reason='capacity_shortfall')
    remaining = I.H[leaf]
    result = []
    for (row,count),cap in zip(patterns,capacities):
        take = min(remaining,count*cap)
        remaining -= take
        h,b = divmod(take,count)
        for a,value in ((count-b,h),(b,h+1)):
            if a:
                new = list(row);new[leaf] = value
                result.append((tuple(new),a))
    if remaining or len(result) > len(patterns)+1:
        raise AssertionError('leaf fill violated mass or one-split bound')
    result = checked_patterns(I,result)
    return result, dict(details,reason='filled',result_patterns=len(result))


def try_leaf_fill(I, leaf):
    reduced = without_leaf_demand(I,leaf)
    weights = [I.tree.linear_weight(I.s,v) for v in range(I.tree.n)]
    patterns = balanced_groups(reduced,weights)
    if patterns is None:
        return None, dict(leaf=leaf,reason='reduced_grouping_failed')
    return complete_leaf(I,leaf,patterns)
