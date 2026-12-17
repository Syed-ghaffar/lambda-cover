"""Finite checks for the reduction and the independent raw-text decision procedure.

Only deterministic counts and SHA-256 values enter the report.
"""

from __future__ import annotations

import argparse
import json
import random
from collections import Counter
from hashlib import sha256
from itertools import combinations, pairwise, product
from pathlib import Path

import oracle
from reduction import (
    Problem,
    Relation,
    Scale,
    bit_width,
    construct,
    from_bits,
    need,
    recode,
    validate,
)

ROOT = Path(__file__).resolve().parent


def enumerate_cost(text, width):
    """Unrestricted enumeration of actual subsets of all admissible starts."""
    possible = list(range(len(text) - width + 1))
    # Both ends are mandatory. Every subset of the interior is considered.
    best = len(text) + 1
    for bits in product((False, True), repeat=max(0, len(possible) - 2)):
        starts = [0] + [s for s, take in enumerate(bits, 1) if take]
        if len(possible) > 1:
            starts.append(possible[-1])
        if all(j - i <= width for i, j in pairwise(starts)):
            best = min(best, len({text[i : i + width] for i in starts}))
    return best


def small_oracle(out, quick):
    for n in range(1, (5 if quick else 9) + 1):
        for text in product(range(2), repeat=n):
            for k in range(1, n + 1):
                optimum = enumerate_cost(text, k)
                need(
                    oracle.cover(text, k, optimum - 1).dictionary is None,
                    "Overoptimistic oracle",
                )
                found = oracle.cover(text, k, optimum).dictionary
                need(
                    found is not None and len(found) == optimum, "Oracle misses optimum"
                )
                starts = oracle.literal(text, k, found)
                need(validate(text, k, starts) == optimum, "Wrong oracle witness")
                out["raw_oracle_pairs"] += 1


def bridge(h, d, left, right):
    """Actual integer reachability of a pair including inactive shifts."""
    for x in left:
        if h - x >= d:
            continue
        for y in right:
            if d - y <= 0:
                continue
            if d - y <= h - x + 1:
                return True
    return False


def geometry(out, quick):
    for n in range(1, (3 if quick else 9) + 1):
        for m in range(1, (3 if quick else 12) + 1):
            z = Scale(n, m)
            h = z.k - 1
            lower, upper = z.low(0), z.low(m - 1)
            admissible = {(z.low(i), z.high(i)) for i in range(m)}
            actual = set()
            checks = [
                (lower, upper, 3 * z.t, z.t - z.n),
                (lower + z.delta, upper + z.delta, 3 * z.t, z.t - z.n),
                (z.value(0), z.value(n - 1), 3 * z.t, z.t - z.n),
            ]
            for i in range(m - 1):
                checks.append((z.low(i + 1), z.high(i), 2 * z.t - z.n, 2 * z.t + z.n))
            for l, r, p, q in checks:
                need(
                    0 <= l <= r <= h
                    and h - r <= p <= h - (r - l)
                    and r - l <= q <= h - l,
                    (n, m, l, r, p, q),
                )
                out["guard_intervals"] += 1
            for x in range(lower, upper + 1):
                for y in range(lower + z.delta, upper + z.delta + 1):
                    out["shift_pairs"] += 1
                    if not (
                        bridge(h, z.k - z.delta, (x, y), (x, y))
                        and bridge(h, z.k + z.delta, (x, y), (x, y))
                    ):
                        continue
                    if all(z.low(i + 1) <= x or y <= z.high(i) for i in range(m - 1)):
                        actual.add((x, y))
            need(admissible == actual, (n, m, "grid"))
            for i, j, v, w in product(range(m), range(m), range(n), range(n)):
                L, R = (z.low(j), z.high(j)), (z.value(w),)
                ge = bridge(h, z.forward(i, v), L, R)
                le = bridge(h, z.reverse(i, v), R, L)
                need(
                    ge == (i != j or w >= v) and le == (i != j or w <= v),
                    (n, m, i, j, v, w),
                )
                out["row_implications"] += 1


def raw_solve(out, case, expected, *, binary=False):
    text = bytes(case.expand())
    width = case.width
    if binary:
        text = recode(text, case.labels)
        width *= bit_width(case.labels)
    result = oracle.cover(text, width, case.budget)
    yes = result.dictionary is not None
    need(yes == bool(expected), (case.problem, binary, "raw feasibility", result.calls))
    if yes:
        starts = oracle.literal(text, width, result.dictionary)
        need(validate(text, width, starts) == case.budget, "Unexpectedly cheap cover")
        a = from_bits(case, starts) if binary else case.read(starts)
        need(a in expected, "Oracle layout could not be decoded")
        less = oracle.cover(text, width, case.budget - 1)
        need(less.dictionary is None, "Cheaper solution exists")
        out["rejected_smaller"] += 1
    mode = "binary" if binary else "ordinary"
    out[mode + ("_yes" if yes else "_no")] += 1
    out[mode + "_starts"] += len(text) - width + 1
    out[mode + "_nodes"] += result.calls


def table_cases(quick):
    pairs = tuple(product(range(2), repeat=2))
    choices = [row for m in range(1, 5) for row in combinations(pairs, m)]
    for row in choices[:4] if quick else choices:
        yield Problem(2, 2, (Relation(0, 1, row),))
    for a, b in product(choices[:3] if quick else choices, repeat=2):
        yield Problem(2, 2, (Relation(0, 1, a), Relation(1, 0, b)))
    balanced = [v for v in choices if len(v) == 2]
    for a, b, c in product(balanced[:2] if quick else balanced, repeat=3):
        yield Problem(2, 3, (Relation(0, 1, a), Relation(1, 2, b), Relation(2, 0, c)))
    rng = random.Random(368537)
    for _ in range(1 if quick else 16):
        # Nonuniform relation sizes and arbitrary row orders.
        domain = list(product(range(3), repeat=2))
        yield Problem(
            3,
            3,
            tuple(
                Relation(u, v, tuple(rng.sample(domain, rng.randint(1, 3))))
                for u, v in [(0, 1), (0, 2), (1, 2)]
            ),
        )


def sets(out, quick):
    for z in table_cases(quick):
        answers = set(z.assignments())
        case = construct(z)
        text = bytes(case.expand())
        for a in answers:
            starts = case.place(a)
            cost = validate(text, case.width, starts)
            need(cost == case.budget and case.read(starts) == a, "Lost a solution")
            out["direct_witnesses"] += 1
        raw_solve(out, case, answers)


def harder(out, quick):
    # Direct binary decisions and a lock on the admissible length.
    yes = Problem(1, 2, (Relation(0, 1, ((0, 0),)),))
    no = Problem(2, 2, (Relation(0, 1, ((1, 0),)), Relation(1, 0, ((1, 0),))))
    for z in (yes, no):
        answers = set(z.assignments())
        if not quick:
            raw_solve(out, construct(z), answers, binary=True)
        locked = construct(z, shortest=True)
        text = bytes(locked.expand())
        raw_solve(out, locked, answers)
        if not quick or z is yes:
            for k in range(1, locked.width):
                trial = oracle.cover(text, k, locked.budget)
                need(trial.dictionary is None, "Shorter cover")
                out["shorter_widths"] += 1
        if not quick:
            for a in answers:
                starts = locked.place(a)
                need(locked.read(starts) == a, "Lock damaged feasibility")
        case = construct(z)
        if not quick:
            for k in (case.width,):
                L = bit_width(case.labels)
                # For every possible bit start, compare equality against its rounded word.
                bits = recode(case.expand(), case.labels)
                original = bytes(case.expand())
                words = {}
                for pos in range(len(bits) - k * L + 1):
                    start = pos // L + int((pos % L) * 2 > L)
                    raw = original[start : start + k]
                    old = words.setdefault(bits[pos : pos + k * L], raw)
                    need(raw == old and len(raw) == k, "Recoding collision")
                    out["unaligned_bit_starts"] += 1


def graphs(out, quick):
    # All nonempty labelled graphs on four vertices, with both orders per edge.
    edges = tuple(combinations(range(4), 2))
    for mask in range(1, 8 if quick else 1 << len(edges)):
        selected = {e for i, e in enumerate(edges) if mask & (1 << i)}
        for r in (2, 3, 4):
            actual = {
                group
                for group in combinations(range(4), r)
                if all(edge in selected for edge in combinations(group, 2))
            }
            z = Problem.clique(4, selected, r)
            need({tuple(sorted(v)) for v in z.assignments()} == actual, "Bad source")
            case = construct(z)
            for a in z.assignments():
                starts = case.place(a)
                need(case.read(starts) == a, "Graph lift or decoding failed")
                out["clique_assignments"] += 1
            out["clique_instances"] += 1
    for n in [2] if quick else [1, 2, 3, 4, 5, 7, 11, 16, 31]:
        z = Problem(n, 2, (Relation(0, 1, ((0, n - 1),)),))
        case = construct(z, one_percent=True, shortest=True)
        cert = case.place((0, n - 1))
        need(case.read(cert) == (0, n - 1), "Padded instance")
        if case.length <= 1000000:
            validate(
                bytes(case.expand()),
                case.width,
                cert,
                slots=case.slots,
                bound=case.budget,
            )
        out["one_percent"] += 1


def example():
    # The same row order and bounds as the small executable Lean example.
    return Problem(2, 2, (Relation(0, 1, ((1, 1), (0, 0))),))


def run(quick=False):
    out = Counter()
    for test in (small_oracle, geometry, sets, harder, graphs):
        print(test.__name__, flush=True)
        test(out, quick)
    words = construct(example())
    witness = words.place((1, 1))
    code = {
        name: sha256((ROOT / name).read_bytes()).hexdigest()
        for name in ("oracle.py", "reduction.py", "check.py", "proof_search.py")
    }
    return {
        "code": code,
        "tests": dict(sorted(out.items())),
        "example": {
            "n": words.length,
            "k": words.width,
            "lambda": words.budget,
            "symbols": sha256(bytes(words.expand())).hexdigest(),
            "starts": list(witness),
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    result = run(args.quick)
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        with args.out.open("x", encoding="utf8", newline="\n") as dest:
            json.dump(result, dest, indent=2, sort_keys=True)
            dest.write("\n")
    print(json.dumps(result["tests"], sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
