"""Construct equal-length word-cover instances from finite binary relations.

Zero is the filler. Input values are 0,...,N-1. Text positions and shifts start
at zero. This module uses only the Python standard library.
"""

from __future__ import annotations

from bisect import bisect_left
from dataclasses import dataclass
from itertools import combinations, pairwise, product


def need(condition, why):
    if not condition:
        raise ValueError(why)


def index(x, size):
    return type(x) is int and 0 <= x < size


@dataclass(frozen=True)
class Relation:
    u: int
    v: int
    rows: tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class Problem:
    size: int
    variables: int
    relations: tuple[Relation, ...]

    def __post_init__(self):
        need(type(self.size) is int and self.size > 0, "Empty domain")
        need(type(self.variables) is int and self.variables > 0, "Empty variable set")
        for e in self.relations:
            need(
                index(e.u, self.variables) and index(e.v, self.variables) and e.u != e.v,
                "Expected distinct endpoints",
            )
            need(len(e.rows) > 0, "An empty relation is an immediate no")
            need(
                all(index(i, self.size) and index(j, self.size) for i, j in e.rows),
                "Value outside domain",
            )
            need(len(set(e.rows)) == len(e.rows), "Duplicate row")

    def valid(self, assignment):
        return (
            len(assignment) == self.variables
            and all(index(v, self.size) for v in assignment)
            and all((assignment[e.u], assignment[e.v]) in e.rows for e in self.relations)
        )

    def assignments(self):
        for a in product(range(self.size), repeat=self.variables):
            if self.valid(a):
                yield a

    @classmethod
    def clique(cls, order, edges, size):
        """The graph has vertices 0,...,order-1. Ask for a clique of size size."""
        directions = set()
        for u, v in edges:
            need(index(u, order) and index(v, order) and u != v, "Invalid edge")
            directions.update([(u, v), (v, u)])
        pairs = tuple(sorted(directions))
        return cls(
            order, size, tuple(Relation(i, j, pairs) for i, j in combinations(range(size), 2))
        )


@dataclass(frozen=True)
class Scale:
    n: int
    m: int

    @property
    def step(self):
        return 2 * self.n

    @property
    def t(self):
        return self.step * self.m

    @property
    def k(self):
        return 4 * self.t + 1

    @property
    def delta(self):
        return 2 * self.t + self.n

    def low(self, i):
        return self.t + self.step * i

    def high(self, i):
        return self.low(i) + self.delta

    def value(self, x):
        return 2 * self.t + x

    def forward(self, i, x):
        """Distance from a tuple marker to a variable marker."""
        return self.k - (self.low(i) + self.n - x)

    def reverse(self, i, x):
        """Distance from a variable marker to a tuple marker."""
        return 1 + self.high(i) - self.n - x


FRAME, LEFT, RIGHT, WIDE_LEFT, WIDE_RIGHT = range(1, 6)


def single(letter, shift):
    return ((shift, letter),)


@dataclass(frozen=True)
class Instance:
    problem: Problem
    scale: Scale
    positions: tuple[int, ...]
    letters: tuple[int, ...]
    frames: tuple[tuple[int, str], ...]
    locks: tuple[tuple[int, int], ...]
    padding: int

    @property
    def length(self):
        return self.positions[-1] + 1

    @property
    def budget(self):
        return 6 + self.problem.variables + 2 * len(self.problem.relations) + len(self.locks)

    @property
    def width(self):
        return self.scale.k

    @property
    def slots(self):
        base = (self.length + self.width - 1) // self.width
        return base + base // 100 if self.padding else None

    @property
    def labels(self):
        return 6 + self.problem.variables + len(self.problem.relations) + 2 * len(self.locks)

    def b(self, j):
        return 6 + j

    def a(self, e):
        return self.b(self.problem.variables + e)

    def expand(self, limit=10_000_000):
        need(self.length <= limit, "Use sparse positions or explicitly raise the limit")
        seq = [0] * self.length
        for p, v in zip(self.positions, self.letters, strict=True):
            seq[p] = v
        return tuple(seq)

    def word(self, start):
        """Full word identity from nonzero symbols. No hashes are used for equality."""
        need(index(start, self.length - self.width + 1), "Invalid start")
        first = bisect_left(self.positions, start)
        last = bisect_left(self.positions, start + self.width, lo=first)
        return tuple((self.positions[j] - start, self.letters[j]) for j in range(first, last))

    def dictionary(self, starts):
        starts = tuple(starts)
        need(
            starts and starts[0] == 0 and starts[-1] + self.width == self.length,
            "Uncovered endpoint",
        )
        need(all(0 < y - x <= self.width for x, y in pairwise(starts)), "Illegal advance")
        need(self.slots is None or len(starts) <= self.slots, "Too many occurrences")
        distinct = {self.word(p) for p in starts}
        need(len(distinct) <= self.budget, "Too many distinct words")
        return frozenset(distinct)

    def choices(self, assignment):
        z, p = self.scale, self.problem
        need(p.valid(assignment), "Assignment fails at least one relation")
        shifts = {
            FRAME: (0, z.k - 1),
            LEFT: (3 * z.t,),
            RIGHT: (z.t - z.n,),
            WIDE_LEFT: (2 * z.t - z.n,),
            WIDE_RIGHT: (2 * z.t + z.n,),
        }
        for j, value in enumerate(assignment):
            shifts[self.b(j)] = (z.value(value),)
        for f, e in enumerate(p.relations):
            i = e.rows.index((assignment[e.u], assignment[e.v]))
            shifts[self.a(f)] = (z.low(i), z.high(i))
        return shifts

    def intended(self, assignment):
        sol = {
            single(letter, s) for letter, group in self.choices(assignment).items() for s in group
        }
        for u, v in self.locks:
            sol.add(((0, u), (self.width - 1, v)))
        return frozenset(sol)

    def place(self, assignment):
        """Use the specified shifts where they fit. Later padding uses one tile per block."""
        shifts = self.choices(assignment)
        chosen = []
        first = {u for u, _ in self.locks}
        for i, (p, a) in enumerate(zip(self.positions, self.letters, strict=True)):
            if i >= len(self.letters) - self.padding:
                chosen.append(p - self.width + 1)
            elif a in first:
                chosen.append(p)
            else:
                for u in shifts.get(a, ()):
                    s = p - u
                    if index(s, self.length - self.width + 1) and self.word(s) == single(a, u):
                        chosen.append(s)
        starts = tuple(sorted(set(chosen)))
        need(self.dictionary(starts) == self.intended(assignment), "Witness misses a word")
        return starts

    def read(self, starts):
        """Recover the labels from any admissible layout, without guessing its rows."""
        words = self.dictionary(starts)
        groups = {}
        for seq in words:
            if len(seq) == 1:
                ((shift, letter),) = seq
                groups.setdefault(letter, []).append(shift)
        values = []
        for j in range(self.problem.variables):
            u = groups.get(self.b(j), [])
            need(len(u) == 1, "Variable needs a single offset")
            values.append(u[0] - 2 * self.scale.t)
        assignment = tuple(values)
        need(self.problem.valid(assignment), "Decoded values violate constraints")
        for f, rel in enumerate(self.problem.relations):
            i = rel.rows.index((assignment[rel.u], assignment[rel.v]))
            need(
                sorted(groups.get(self.a(f), [])) == [self.scale.low(i), self.scale.high(i)],
                "Tuple offsets disagree",
            )
        return assignment


def construct(problem, *, shortest=False, one_percent=False):
    """Build the sparse ordered text. Both optional restrictions can be combined."""
    r, q = problem.variables, len(problem.relations)
    z = Scale(problem.size, max((len(e.rows) for e in problem.relations), default=1))
    k = z.k
    pos, names = [0], [FRAME]
    frames = []

    def add(distance, symbol):
        need(distance > 0, "Invalid marker gap")
        pos.append(pos[-1] + distance)
        names.append(symbol)

    def frame(label, first, *tail):
        # An initial width-k prefix followed by self-contained blocks.
        add(k if not frames else 1, FRAME)
        frames.append((pos[-1], label))
        add(k, first)
        for gap, letter in tail:
            add(gap, letter)
        add(k, FRAME)

    def interval(a, left, right, broad=False):
        need(0 <= left <= right < k, "Invalid interval")
        first, last = (WIDE_LEFT, WIDE_RIGHT) if broad else (LEFT, RIGHT)
        frame(f"{a} in [{left}, {right}]", first, (right + 1, a), (k - left, last))

    # Reserve one single-marker word for each guard and variable.
    for f in range(LEFT, 6 + r):
        frame(f"single {f}", f)
    for j in range(r):
        interval(6 + j, z.value(0), z.value(z.n - 1))

    for f, e in enumerate(problem.relations):
        a = 6 + r + f
        last = len(e.rows) - 1
        frame(f"single {a}", a)
        frame(f"close {a}", a, (k - z.delta, a))
        interval(a, z.low(0), z.low(last))
        interval(a, z.high(0), z.high(last))
        frame(f"separation {a}", a, (k + z.delta, a))
        for i in range(last):
            interval(a, z.low(i + 1), z.high(i), broad=True)
        for i, row in enumerate(e.rows):
            for j, v in zip((e.u, e.v), row, strict=True):
                b = 6 + j
                frame(f"{a}[{i}] implies {b} >= {v}", a, (z.forward(i, v), b))
                frame(f"{a}[{i}] implies {b} <= {v}", b, (z.reverse(i, v), a))

    locks = []
    if shortest:
        for j in range(6 + r + 2 * q + 1):
            u = 6 + r + q + 2 * j
            locks.append((u, u + 1))
            frame(f"length {j}", u, (k - 1, u + 1))

    # Close with a width-k suffix, which fixes the opposite frame word.
    add(k, FRAME)
    # Every original marker contributes at most two selected starts.
    steps = 200 * len(pos) if one_percent else 0
    for _ in range(steps):
        add(k, FRAME)
    return Instance(problem, z, tuple(pos), tuple(names), tuple(frames), tuple(locks), steps)


def bit_width(labels):
    return 8 + 4 * max(1, (labels - 1).bit_length())


def recode(text, labels):
    """Encode labels 0 through labels-1 using a phase marker and two copies of the payload."""

    def block(x):
        need(index(x, labels), "Unrecognized letter")
        bits = max(1, (labels - 1).bit_length())
        payload = "".join(b + "0" for b in format(x, f"0{bits}b"))
        return ("1110" + payload + "0000" + payload).encode("ascii")

    codes = tuple(block(x) for x in range(labels))
    return b"".join(codes[v] for v in text)


def validate(text, width, starts, *, bound=None, slots=None):
    """Check any materialized text directly. Return the number of different full slices."""
    need(0 < width <= len(text), "Invalid width")
    need(starts and starts[0] == 0 and starts[-1] == len(text) - width, "Endpoint missing")
    need(all(index(i, len(text) - width + 1) for i in starts), "Invalid index")
    need(all(0 < j - i <= width for i, j in pairwise(starts)), "Gap or bad order")
    cost = len({text[i : i + width] for i in starts})
    need(bound is None or cost <= bound, "Distinct budget exceeded")
    need(slots is None or len(starts) <= slots, "Occurrence budget exceeded")
    return cost


def from_bits(problem, starts, *, limit=10_000_000):
    """Verify a raw binary layout and extract its original solution."""
    width = bit_width(problem.labels)
    need(problem.length * width <= limit, "Increase the expansion limit to check this layout")
    bits = recode(problem.expand(limit=limit), problem.labels)
    cost = validate(bits, width * problem.width, starts, bound=problem.budget, slots=problem.slots)
    decoded = sorted({(i // width + (2 * (i % width) > width)) for i in starts})
    need(len(problem.dictionary(decoded)) <= cost, "Decoding increased word count")
    return problem.read(decoded)
