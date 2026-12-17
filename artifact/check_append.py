"""Independent finite checks of coverage under a stride limit and a cached prefix."""

from __future__ import annotations

import argparse
import json
import random
from array import array
from collections import Counter
from hashlib import sha256
from itertools import pairwise, product
from pathlib import Path

import check
import oracle
import proof_search
from reduction import Problem, Relation, bit_width, need, recode
from revision_case import Append, Geometry, construct_core, window_check

ROOT = Path(__file__).resolve().parent


def test_solver(stats, quick):
    """Exercise arbitrary clause systems with direct enumeration of subsets."""
    rng = random.Random(719924)

    def check_one(n, rows):
        best = min(t.bit_count() for t in range(1 << n) if all(t & r for r in rows))
        base, used = proof_search.blocks(rows)
        estimate = proof_search.demand(rows, base, used, n + 1)
        need(estimate <= best, "Excess lower bound")
        seen = False
        for c in (best - 1, best):
            if c < 0:
                continue
            ans, _, _ = proof_search.solve(rows, c, 100000)
            if ans is not None:
                need(
                    ans.bit_count() <= c and all(r & ans for r in rows),
                    "Bad hitting set",
                )
                seen = True
            need((ans is not None) == (c >= best), "Different hitting-set decision")
        need(seen, "No solution")
        stats["clause_sets"] += 1

    for mask in range(1 << 7):
        check_one(3, [j + 1 for j in range(7) if mask >> j & 1])
    for _ in range(50 if quick else 6000):
        n = rng.randint(2, 10)
        rows = sorted(
            {rng.randrange(1, 1 << n) for _ in range(rng.randint(2, 25))},
            key=lambda x: (x.bit_count(), x),
        )
        check_one(n, rows)


def all_starts(text, k, step, free):
    """A literal enumeration of starts. No hitting-set representation."""
    end = len(text) - k
    if not end:
        return int(text not in free)
    result = end + 2
    for mask in range(1 << (end - 1)):
        selected = [0] + [j for j in range(1, end) if mask >> (j - 1) & 1] + [end]
        if any(y - x > step for x, y in pairwise(selected)):
            continue
        charge = len({text[x : x + k] for x in selected} - free)
        result = min(result, charge)
    return result


def test_starts(stats, quick):
    for n in range(2, (5 if quick else 8) + 1):
        for seq in product(range(2), repeat=n):
            text = bytes(seq)
            for k in range(2, n + 1):
                for step in range(1, k):
                    for free in (set(), {text[:k]}, {text[-k:], bytes(k)}):
                        opt = all_starts(text, k, step, free)
                        ans = oracle.cover(text, k, opt, stride=step, free=free)
                        need(ans.dictionary is not None, "Lost layout")
                        take = oracle.literal(
                            text, k, ans.dictionary, stride=step, free=free
                        )
                        window_check(take, n, k, step)
                        need(
                            len({text[j : j + k] for j in take} - free) == opt,
                            "Incorrect raw cost",
                        )
                        if opt:
                            smaller = oracle.cover(
                                text, k, opt - 1, stride=step, free=free
                            )
                            need(smaller.dictionary is None, "Impossible raw witness")
                        stats["overlap_oracles"] += 1


def fits(g, a, b, d):
    """Read geometry from the two literal windows, including minimum overlap."""
    left = -a
    right = d - b
    return (
        0 <= a < g.width
        and 0 <= b < g.width
        and left + g.width <= d
        and right > 0
        and 0 < right - left <= g.stride
    )


def test_geometry(stats, quick):
    for n in range(1, (3 if quick else 10) + 1):
        for m in range(1, (3 if quick else 10) + 1):
            g = Geometry(n, m)
            t = g.T
            need(g.stride + g.overlap == g.width == 6 * g.overlap, "Width")
            rows = {(g.low(i), g.high(i)) for i in range(m)}
            l, r = g.low(0), g.low(m - 1)
            gap = g.distance
            for x in range(l, r + 1):
                # Once the two gap tests force the separation, test every shift.
                y = x + gap
                interval_ok = all(
                    any(g.low(i + 1) <= z <= g.high(i) for z in (x, y))
                    for i in range(m - 1)
                )
                need(interval_ok == ((x, y) in rows), "Wrong selected shifts")
                stats["grid_offsets"] += 1
            for a, b in rows:
                need(
                    fits(g, b, a, g.stride - gap) and fits(g, a, b, g.stride + gap),
                    "Close or far",
                )
                for z in (a, b):
                    need(3 * t <= z <= 9 * t, "Frame spacing")
            intervals = [
                (l, r, False),
                (l + gap, r + gap, False),
                (g.value(0), g.value(n - 1), False),
            ]
            intervals.extend((g.low(i + 1), g.high(i), True) for i in range(m - 1))
            for lo, hi, broad in intervals:
                p, q = g.guards(broad)
                need(3 * t <= p <= 9 * t and 3 * t <= q <= 9 * t, "Guard spacing")
                for shift in range(lo, hi + 1):
                    need(
                        fits(g, p, shift, hi + 1) and fits(g, shift, q, g.width - lo),
                        "Guard gap",
                    )
                    stats["guard_shifts"] += 1
            for i, j, v, w in product(range(m), range(m), range(n), range(n)):
                b = g.value(w)
                offsets = (g.low(j), g.high(j))
                f = any(fits(g, a, b, g.forward(i, v)) for a in offsets)
                rtest = any(fits(g, b, a, g.reverse(i, v)) for a in offsets)
                need(
                    f == (i != j or w >= v) and rtest == (i != j or w <= v),
                    "Implication failure",
                )
                stats["comparisons"] += 1


def test_core(stats, quick):
    for z in check.table_cases(quick):
        c = construct_core(z)
        text = bytes(c.expand())
        for values in z.assignments():
            starts = c.place(values)
            window_check(starts, c.length, c.g.width, c.g.stride)
            need(
                len({text[x : x + c.g.width] for x in starts}) == c.budget,
                "Changed word count",
            )
            need(c.read(starts) == values, "Decode failed")
            stats["witnesses"] += 1
        stats["tables"] += 1


def yes_no():
    for n in (1, 2, 3):
        yield Problem(n, 2, (Relation(0, 1, ((0, n - 1),)),))
        if n > 1:
            yield Problem(
                n, 2, (Relation(0, 1, ((0, 0),)), Relation(1, 0, ((n - 1, 0),)))
            )
    yield check.example()


def test_raw(stats, quick):
    """All starts are offered to a generic solver, including mixed old/new words."""
    for i, problem in enumerate(yes_no()):
        if quick and i not in (0, 2):
            continue
        c = construct_core(problem)
        w, s, o = c.g.width, c.g.stride, c.g.overlap
        answers = set(problem.assignments())
        hard = bytes(c.expand())
        for previous in (0, 1):
            prefix = bytes(range(c.labels, c.labels + s)) if previous else b""
            text = prefix + hard
            free = {text[:w]} if previous else set()
            need(not previous or len(prefix) + o == w, "Old endpoint")
            result = oracle.cover(text, w, c.budget, stride=s, free=free)
            cost = result.dictionary
            need((cost is not None) == bool(answers), ("Raw answer", i, previous))
            if cost is not None:
                starts = oracle.literal(text, w, cost, stride=s, free=free)
                window_check(starts, len(text), w, s)
                projected = sorted(
                    {max(0, j - len(prefix)) for j in starts if not previous or j > 0}
                )
                need(c.read(projected) in answers, "Raw solution failed to decode")
                need(
                    oracle.cover(text, w, c.budget - 1, stride=s, free=free).dictionary
                    is None,
                    "Smaller feasible dictionary",
                )
            stats["raw_yes" if cost is not None else "raw_no"] += 1
            stats["raw_starts"] += len(text) - w + 1
            stats["raw_nodes"] += result.calls


def test_bits(stats, quick):
    """Check unaligned windows and cache hits on the short instances."""
    for i, problem in enumerate(yes_no()):
        if i not in ((0,) if quick else (0, 1, 2, 5)):
            continue
        c = construct_core(problem)
        w, s = c.g.width, c.g.stride
        text = bytes(range(c.labels, c.labels + s)) + bytes(c.expand())
        labels = c.labels + s
        L = bit_width(labels)
        bits = recode(text, labels)
        bw = w * L
        free = bits[:bw]
        # An occurrence of 111 sets the phase. Keep one phase in memory at a time.
        for phase in range(L):
            same = {}
            for q in range(phase, len(bits) - bw + 1, L):
                iden = bits[q : q + bw]
                need(iden.find(b"111") == (-phase) % L, "Wrong phase")
                start = q // L + int(2 * phase > L)
                word = text[start : start + w]
                need(
                    len(word) == w and same.setdefault(iden, word) == word,
                    "Inconsistent rounding",
                )
                if iden == free:
                    need(word == text[:w], "Lost free input")
                stats["bit_starts"] += 1
        for values in problem.assignments():
            positions = [0] + [L * (s + x) for x in c.place(values)]
            window_check(positions, len(bits), bw, s * L)
            need(
                len({bits[y : y + bw] for y in positions} - {free}) == c.budget,
                "Scaled cost",
            )
            stats["bit_layouts"] += 1


def example_192():
    problem = Problem(4, 2, (Relation(0, 1, ((1, 1), (0, 0))),))
    return Append(construct_core(problem))


def test_long(stats, quick):
    """Check the complete one-percent construction as actual integer windows."""
    case = example_192()
    c = case.core
    w, s = c.g.width, c.g.stride
    need((w, s) == (192, 160), "Unexpected benchmark width")
    starts = case.place((1, 1))
    if not quick:
        new = array("I", range(c.labels, c.labels + case.border))
        new.extend(c.expand())
        need(len(new) == case.length, "Expansion size")
        raw = memoryview(new)
        old = raw[: case.old_length]
        prior = {old[i : i + w].tobytes() for i in range(0, len(old) - w + 1, s)}
        chosen = {raw[i : i + w].tobytes() for i in starts}
        need(len(prior) == case.rows and prior.issubset(chosen), "Cache contents")
        need(len(chosen - prior) == c.budget, "Distinct bill")
        need(raw[: len(old)] == old and raw[len(old) :], "Prefix mismatch")
    need(len(starts) <= case.cap and case.read(starts) == (1, 1), "Append failed")
    stats.update(
        {
            "old_length": case.old_length,
            "new_length": case.length,
            "old_rows": case.rows,
            "final_rows": len(starts),
            "row_cap": case.cap,
            "new_distinct": c.budget,
            "appended": case.length - case.old_length,
        }
    )


def run(quick=False):
    stats = Counter()
    for fn in (
        test_solver,
        test_starts,
        test_geometry,
        test_core,
        test_raw,
        test_bits,
        test_long,
    ):
        print(fn.__name__, flush=True)
        fn(stats, quick)
    return {
        "tests": dict(sorted(stats.items())),
        "code": {
            k: sha256((ROOT / k).read_bytes()).hexdigest()
            for k in (
                "revision_case.py",
                "proof_search.py",
                "check_append.py",
                "oracle.py",
                "check.py",
                "reduction.py",
            )
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--demo", action="store_true", help="Show the implicit 192/32 example"
    )
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.demo:
        case = example_192()
        layout = case.place((1, 1))
        print("Synthetic integer sequence. No model runs.")
        print(
            "Window width", case.core.g.width, ". Minimum overlap", case.core.g.overlap
        )
        print(
            "Original length",
            case.old_length,
            ". Appended",
            case.length - case.old_length,
        )
        print("Prior rows", case.rows, ". Final rows", len(layout), ". Limit", case.cap)
        print(
            "Different new inputs",
            case.core.budget,
            ". Recovered values",
            case.read(layout),
        )
        raise SystemExit(0)
    result = run(args.quick)
    print(result["tests"], flush=True)
    if args.out is not None:
        with args.out.open("x", encoding="utf8", newline="\n") as stream:
            json.dump(result, stream, indent=2, sort_keys=True)
            stream.write("\n")
