"""Inspect an equal-length word cover constructed from a small table problem.

The built-in examples require only Python. Use --input to supply JSON in the
format shown in README.md. No model, solver service or network is used.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from oracle import cover, literal
from reduction import (
    Problem,
    Relation,
    bit_width,
    construct,
    from_bits,
    need,
    recode,
    validate,
)


def read(file):
    spec = json.loads(Path(file).read_bytes())
    rels = tuple(
        Relation(e["u"], e["v"], tuple(tuple(row) for row in e["rows"])) for e in spec["relations"]
    )
    return Problem(spec["size"], spec["variables"], rels)


def demo(z, *, binary=False, shortest=False, padded=False, out=None, values=None, solve=False):
    if z.variables > 3000 or sum(len(e.rows) for e in z.relations) > 3000:
        raise ValueError("Use the constructor directly for larger inputs")
    if shortest and binary:
        raise ValueError("The shortest-length corollary uses the larger alphabet")
    if solve and padded:
        raise ValueError("The raw oracle has no occurrence cap. Use --values with --padded.")
    if solve and values is not None:
        raise ValueError("Choose a supplied witness or an independent decision")
    case = construct(z, shortest=shortest, one_percent=padded)
    unit = bit_width(case.labels) if binary else 1
    n, k = case.length * unit, case.width * unit
    print("Text length", n, "  Word length", k, "  Distinct budget", case.budget)
    if case.slots is not None:
        print("Maximum number of occurrences", case.slots)
    if binary and values is not None and n > 10_000_000:
        raise ValueError("The binary witness checker expects a smaller demonstration")
    data = {
        "n": n,
        "k": k,
        "lambda": case.budget,
        "slots": case.slots,
        "alphabet": "binary" if binary else "integers",
    }
    text = None
    if solve or out:
        need(n <= 2_000_000, "Too large for this interactive demonstration")
        raw = case.expand()
        text = recode(raw, case.labels) if binary else raw
    if out:
        data["text"] = text.decode("ascii") if binary else text
    witness = None
    if solve:
        need(n * k <= 20_000_000 and n <= 100000, "Use a smaller instance for the exact oracle")
        ans = cover(text, k, case.budget)
        data["decision"] = ans.dictionary is not None
        print(
            "Independent decision", "YES" if data["decision"] else "NO", "  Search nodes", ans.calls
        )
        if ans.dictionary is not None:
            witness = literal(text, k, ans.dictionary)
    elif values is not None:
        witness = [i * unit for i in case.place(values)]
    if witness is not None:
        if text is not None:
            validate(text, k, witness, bound=case.budget, slots=case.slots)
        decoded = from_bits(case, witness) if binary else case.read(witness)
        need(values is None or tuple(values) == decoded, "Decode mismatch")
        data.update(starts=witness, assignment=decoded)
        print("Decoded assignment", list(decoded))
    if out:
        with out.open("x", encoding="utf8", newline="\n") as dest:
            json.dump(data, dest, separators=(",", ":"))
            dest.write("\n")
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--input", type=Path)
    p.add_argument("--out", type=Path)
    p.add_argument("--binary", action="store_true")
    p.add_argument("--shortest", action="store_true")
    p.add_argument("--padded", action="store_true")
    p.add_argument("--values", nargs="+", type=int)
    p.add_argument("--solve", action="store_true")
    args = p.parse_args()
    if not args.input:
        if args.out or args.binary or args.shortest or args.padded or args.values:
            p.error("Provide --input with custom options")
        yes = Problem(2, 2, (Relation(0, 1, ((1, 1), (0, 0))),))
        no = Problem(2, 2, (Relation(0, 1, ((1, 0),)), Relation(1, 0, ((1, 0),))))
        print("One equality constraint")
        need(demo(yes, solve=True)["decision"], "Expected yes")
        print("Two inconsistent constraints")
        need(not demo(no, solve=True)["decision"], "Expected no")
        return
    demo(
        read(args.input),
        binary=args.binary,
        shortest=args.shortest,
        padded=args.padded,
        values=args.values,
        solve=args.solve,
        out=args.out,
    )


if __name__ == "__main__":
    main()
