"""Auxiliary lower bounds and propagation for raw hitting sets.

Each row is a positive integer mask of words. Groups from a disjoint packing
are independent, so a certified second required word in any group is additive.
The input contains no marker or shift information.
"""

from __future__ import annotations


def blocks(rows):
    used = 0
    result = []
    for r in rows:
        if not (r & used):
            used |= r
            result.append(r)
    return result, used


def demand(rows, base, used, stop):
    """Augment disjoint groups. The estimate is safe even if it is incomplete."""
    cost = len(base)
    common = list(base)
    added = [0] * cost
    for row in rows:
        owner = row & used
        if not owner:
            continue
        first = owner & -owner
        for j, mask in enumerate(base):
            if first & mask:
                break
        if not common[j] or (owner & mask) != owner or (row & common[j]) == common[j]:
            continue
        common[j] &= row
        added[j] |= row & ~used
    taken = 0
    for j, mask in enumerate(common):
        if mask or taken & added[j]:
            continue
        cost += 1
        taken |= added[j]
        if cost >= stop:
            break
    return cost


def force(rows, base, used):
    """When the budget is tight, any row confined to one group restricts it."""
    allowed = list(base)
    for row in rows:
        cut = row & used
        if not cut:
            return 0
        b = cut & -cut
        for j, mask in enumerate(base):
            if mask & b:
                if mask & cut == cut:
                    allowed[j] &= cut
                    if not allowed[j]:
                        return 0
                break
    return sum(allowed)  # Disjoint masks.


def solve(form, limit, max_calls):
    visits = branches = 0

    def branch(rows, left):
        nonlocal visits, branches
        visits += 1
        if visits > max_calls:
            raise RuntimeError("Node limit reached. No decision.")
        fixed = 0
        while rows:
            if left == 0 or rows[0] == 0:
                return None
            units = 0
            for r in rows:
                if r & (r - 1):
                    break
                units |= r
            if units:
                left -= units.bit_count()
                if left < 0:
                    return None
                fixed |= units
                rows = [r for r in rows if not r & units]
                continue
            groups, used = blocks(rows)
            if len(groups) > left:
                return None
            if len(groups) == left:
                choose = force(rows, groups, used)
                if not choose:
                    return None
                if choose != used or any(r & ~used for r in rows):
                    rows = sorted(
                        {r & choose for r in rows}, key=lambda r: (r.bit_count(), r)
                    )
                    continue
            elif len(groups) > 1 and demand(rows, groups, used, left + 1) > left:
                return None
            # On each subproblem check the smallest clause first. Equal supports
            # or a subset of another word's support can be pruned.
            break
        if not rows:
            return fixed
        candidates = {}
        mask = rows[0]
        while mask:
            b = mask & -mask
            mask ^= b
            flags = 0
            for j, row in enumerate(rows):
                if row & b:
                    flags |= 1 << j
            candidates[flags] = b
        kept = []
        for flags in sorted(candidates, key=lambda f: (-f.bit_count(), f)):
            if any(f & flags == flags for f in kept):
                continue
            b = candidates[flags]
            kept.append(flags)
            branches += 1
            sub = branch([row for row in rows if not row & b], left - 1)
            if sub is not None:
                return fixed | b | sub
        return None

    answer = branch(form, limit)
    return answer, branches, visits
