"""Small exact set-cover oracle operating on the raw text alone.

It constructs one clause per character from all complete substrings, with no
knowledge of marker names, target offsets, external constraints or row order.
"""

from __future__ import annotations

from dataclasses import dataclass

from proof_search import solve as solve_clauses


@dataclass(frozen=True)
class Result:
    dictionary: tuple | None
    branches: int
    calls: int
    words: int
    clauses: int
    pack: int


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def clauses(text, k, *, stride=None, free=(), sampled=None):
    """A two-stack queue computes the OR of all word choices covering each position."""
    if not 1 <= k <= len(text):
        raise ValueError("Invalid length")
    stride = k if stride is None else stride
    if not 1 <= stride <= k:
        raise ValueError("Invalid stride")
    available = frozenset(free)
    words = {}
    required = set()
    left, right = [], []
    back = 0
    for p in range(len(text) - k + stride):
        if p >= stride:
            if not left:
                acc = 0
                while right:
                    acc |= right.pop()
                    left.append(acc)
                back = 0
            left.pop()
        if p + k <= len(text):
            word = text[p : p + k]
            choice = (
                1 if word in available else (2 << words.setdefault(word, len(words)))
            )
            back |= choice
            right.append(choice)
        mask = (left[-1] if left else 0) | back
        if not mask & 1:
            required.add(mask >> 1)
            if sampled is not None and (
                p in (0, len(text) - k + stride - 1) or p % 8 == 3
            ):
                sampled.add(mask >> 1)
    return tuple(words), sorted(required, key=lambda v: (v.bit_count(), v))


def trim(rows):
    """Drop only proper supersets of a shorter clause.

    Rows are sorted and distinct. Equal-sized rows cannot contain one another.
    Index the shorter kept rows by one of their bits. Any superset must contain
    that bit, so skipping all other buckets is exact.
    """
    seen = {}
    keys = 0
    keep = []
    pending = []
    size = -1
    for item in rows:
        current = item.bit_count()
        if current > size:
            for prior in pending:
                b = 1 << (prior.bit_length() - 1)
                seen.setdefault(b, []).append(prior)
                keys |= b
            pending = []
            size = current
        if any((old & item) == old for b in bits(item & keys) for old in seen[b]):
            continue
        keep.append(item)
        pending.append(item)
    return keep


def decide(rows, sampled, budget, node_limit, lower):
    """Try a necessary subset before solving the full hitting set.

    Ignoring positions can certify infeasibility. For a positive result every
    original clause still has to be checked. No assumption on text or alphabet.
    """
    calls = branches = 0
    if len(rows) >= 2000 and lower < budget and sampled and node_limit >= 4:
        relaxed = trim(sorted(sampled, key=lambda v: (v.bit_count(), v)))
        allowance = min(node_limit // 2, 500)
        try:
            solution, branches, calls = solve_clauses(relaxed, budget, allowance)
        except RuntimeError as exc:
            if str(exc) != "Node limit reached. No decision.":
                raise
            calls = allowance
            branches = allowance
        else:
            if solution is None or all(solution & row for row in rows):
                return solution, branches, calls
    answer, full_b, full_c = solve_clauses(rows, budget, node_limit - calls)
    return answer, branches + full_b, calls + full_c


def packing(rows):
    used = 0
    count = 0
    for item in rows:
        if not (item & used):
            used |= item
            count += 1
    return count, used


def cover(text, k, budget, *, node_limit=100000, stride=None, free=()):
    """Decide the exact distinct-word bound by branching over a necessary clause."""
    sampled = set() if len(text) > 2000 else None
    words, raw = clauses(text, k, stride=stride, free=free, sampled=sampled)
    if budget < 0 or 0 in raw:
        raise ValueError("Invalid budget or missing clause")
    form = trim(raw)
    bound, _ = packing(form)
    found, branches, calls = decide(form, sampled, budget, node_limit, bound)
    if found is None:
        answer = None
    else:
        if found.bit_count() > budget or not all(found & x for x in raw):
            raise ArithmeticError("Invalid solution")
        answer = tuple(words[b.bit_length() - 1] for b in bits(found))
    return Result(answer, branches, calls, len(words), len(form), bound)


def literal(text, k, dictionary, *, stride=None, free=()):
    """A separate word-by-word check, deliberately independent of the queue."""
    farthest = 0
    starts = []
    selected = set(dictionary).union(free)
    stride = k if stride is None else stride
    for s in range(len(text) - k + 1):
        if s > farthest:
            raise ArithmeticError("Hole in oracle solution")
        if text[s : s + k] in selected:
            starts.append(s)
            farthest = s + stride
    if farthest != len(text) - k + stride:
        raise ArithmeticError("Missing tail")
    return starts
