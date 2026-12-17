"""Reduce a finite relation system to a one-file append with one-sixth overlap.

The proof in the companion paper uses no properties of any tokenizer or model.
The old file and the hard suffix can be kept implicit. All indices start at zero.
"""

from __future__ import annotations

import bisect
from dataclasses import dataclass
from itertools import pairwise

from reduction import FRAME, LEFT, RIGHT, WIDE_LEFT, WIDE_RIGHT, Problem, index, need


def ceiling(n, d):
    return (n + d - 1) // d


def window_check(starts, n, width, step):
    need(n >= width > step > 0, "Invalid geometry")
    need(bool(starts) and starts[0] == 0 and starts[-1] == n - width, "Bad endpoints")
    need(all(type(x) is int for x in starts), "Non-integer start")
    need(all(0 < y - x <= step for x, y in pairwise(starts)), "Stride violation")


@dataclass(frozen=True)
class Geometry:
    n: int
    m: int

    @property
    def T(self):
        return 2 * self.n * self.m

    @property
    def width(self):
        return 12 * self.T

    @property
    def stride(self):
        return 10 * self.T

    @property
    def overlap(self):
        return 2 * self.T

    @property
    def distance(self):
        return 4 * self.T + self.n

    def low(self, i):
        return 3 * self.T + 2 * self.n * i

    def high(self, i):
        return self.low(i) + self.distance

    def value(self, w):
        return 6 * self.T + w

    def forward(self, i, v):
        return self.width - self.low(i) - self.n + v

    def reverse(self, i, v):
        return 4 * self.T + self.low(i) - v

    def guards(self, broad):
        return (
            (6 * self.T, 6 * self.T)
            if broad
            else (9 * self.T - 1, 5 * self.T - self.n - 1)
        )


@dataclass(frozen=True)
class Core:
    problem: Problem
    g: Geometry
    pos: tuple[int, ...]
    letters: tuple[int, ...]

    @property
    def length(self):
        return self.pos[-1] + self.g.T

    @property
    def labels(self):
        return 6 + self.problem.variables + len(self.problem.relations)

    @property
    def budget(self):
        return self.labels + len(self.problem.relations)

    def expand(self, limit=5_000_000):
        need(self.length <= limit, "Use the sparse representation")
        out = [0] * self.length
        for p, x in zip(self.pos, self.letters, strict=True):
            out[p] = x
        return tuple(out)

    def word(self, start):
        need(index(start, self.length - self.g.width + 1), "Illegal window")
        i = bisect.bisect_left(self.pos, start)
        j = bisect.bisect_left(self.pos, start + self.g.width, lo=i)
        return tuple((self.pos[t] - start, self.letters[t]) for t in range(i, j))

    def choices(self, values):
        need(self.problem.valid(values), "Invalid assignment")
        g = self.g
        p, q = g.guards(False)
        u, v = g.guards(True)
        shifts = {
            FRAME: (g.T, 11 * g.T),
            LEFT: (p,),
            RIGHT: (q,),
            WIDE_LEFT: (u,),
            WIDE_RIGHT: (v,),
        }
        for j, w in enumerate(values):
            shifts[6 + j] = (g.value(w),)
        for j, rel in enumerate(self.problem.relations):
            row = rel.rows.index((values[rel.u], values[rel.v]))
            shifts[6 + self.problem.variables + j] = (g.low(row), g.high(row))
        return shifts

    def place(self, values):
        shifts = self.choices(values)
        selected = set()
        for p, x in zip(self.pos, self.letters, strict=True):
            for a in shifts[x]:
                s = p - a
                if index(s, self.length - self.g.width + 1) and self.word(s) == (
                    (a, x),
                ):
                    selected.add(s)
        result = tuple(sorted(selected))
        need(len(result) <= 2 * len(self.pos), "More than two windows per marker")
        need(self.read(result) == tuple(values), "Lost the values")
        return result

    def read(self, starts):
        window_check(starts, self.length, self.g.width, self.g.stride)
        words = {self.word(x) for x in starts}
        need(len(words) == self.budget, "Unexpected dictionary size")
        shifts = {}
        for word in words:
            need(len(word) == 1, "Every paid word must have exactly one marker")
            ((a, x),) = word
            shifts.setdefault(x, set()).add(a)
        need(shifts.get(FRAME) == {self.g.T, 11 * self.g.T}, "Frame offsets")
        need(
            all(
                len(shifts.get(x, ())) == 1
                for x in range(LEFT, 6 + self.problem.variables)
            ),
            "Missing solo",
        )
        values = tuple(
            min(shifts[6 + j]) - 6 * self.g.T for j in range(self.problem.variables)
        )
        need(self.problem.valid(values), "No valid assignment decoded")
        for j, rel in enumerate(self.problem.relations):
            row = rel.rows.index((values[rel.u], values[rel.v]))
            expected = {self.g.low(row), self.g.high(row)}
            need(shifts[6 + self.problem.variables + j] == expected, "Wrong row")
        return values


def construct_core(problem):
    g = Geometry(problem.size, max((len(e.rows) for e in problem.relations), default=1))
    r = problem.variables
    pos, letters = [g.T], [FRAME]

    def add(distance, x):
        need(distance > 0, "Marker ordering")
        pos.append(pos[-1] + distance)
        letters.append(x)

    def emit(first, *others):
        add(g.width, first)
        for d, x in others:
            add(d, x)
        add(g.width, FRAME)

    def interval(x, lo, hi, broad=False):
        need(0 <= lo <= hi < g.width, "Inverted interval")
        p, q = (WIDE_LEFT, WIDE_RIGHT) if broad else (LEFT, RIGHT)
        emit(p, (hi + 1, x), (g.width - lo, q))

    for x in range(LEFT, 6 + r + len(problem.relations)):
        emit(x)
    for j in range(r):
        interval(6 + j, g.value(0), g.value(g.n - 1))
    for j, rel in enumerate(problem.relations):
        a = 6 + r + j
        emit(a, (g.stride - g.distance, a))
        emit(a, (g.stride + g.distance, a))
        last = len(rel.rows) - 1
        interval(a, g.low(0), g.low(last))
        interval(a, g.high(0), g.high(last))
        for i in range(last):
            interval(a, g.low(i + 1), g.high(i), True)
        for i, row in enumerate(rel.rows):
            for u, v in zip((rel.u, rel.v), row, strict=True):
                emit(a, (g.forward(i, v), 6 + u))
                emit(6 + u, (g.reverse(i, v), a))
    return Core(problem, g, tuple(pos), tuple(letters))


@dataclass(frozen=True)
class Append:
    """Old file Y X[:O], new file Y X, X the prescribed core text."""

    core: Core

    @property
    def rows(self):
        return 200 * len(self.core.pos) + 100 * ceiling(
            self.core.length, self.core.g.stride
        )

    @property
    def border(self):
        return self.rows * self.core.g.stride

    @property
    def old_length(self):
        return self.border + self.core.g.overlap

    @property
    def length(self):
        return self.border + self.core.length

    @property
    def cap(self):
        minimum = 1 + ceiling(self.length - self.core.g.width, self.core.g.stride)
        return minimum + minimum // 100

    def old_starts(self):
        return range(0, self.border, self.core.g.stride)

    def expand(self, limit=5_000_000):
        need(self.length <= limit, "Use the implicit prefix")
        base = self.core.labels
        seq = tuple(range(base, base + self.border)) + self.core.expand(limit)
        return seq[: self.old_length], seq

    def project(self, starts):
        """Drop the free side of the cut and clamp to the endpoint of X."""
        g = self.core.g
        window_check(starts, self.length, g.width, g.stride)
        need(len(starts) <= self.cap, "Row budget exceeded")
        z = tuple(
            sorted(
                {max(0, x - self.border) for x in starts if x > self.border - g.stride}
            )
        )
        window_check(z, self.core.length, g.width, g.stride)
        return z

    def read(self, starts):
        # First letters in Y are all unique. Exactly the old front starts are free.
        z = self.project(starts)
        paid = sum(x < self.border and x % self.core.g.stride != 0 for x in starts)
        paid += len(
            {self.core.word(x - self.border) for x in starts if x >= self.border}
        )
        need(paid <= self.core.budget, "Fresh budget exceeded")
        return self.core.read(z)

    def place(self, values, max_rows=1_000_000):
        need(self.cap <= max_rows, "Raise max_rows to materialize a large instance")
        out = tuple(self.old_starts()) + tuple(
            self.border + x for x in self.core.place(values)
        )
        need(100 * (self.length - self.old_length) <= self.old_length, "Large edit")
        need(self.read(out) == tuple(values), "Append lost the assignment")
        return out
