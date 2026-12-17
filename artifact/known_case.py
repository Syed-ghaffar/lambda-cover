"""Audit the portable edit comparison on a synthetic case with a known optimum.

This command never sends input anywhere. It uses the two optional local programs
only when explicitly requested and only if their byte digests match this study.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from hashlib import sha256
from itertools import islice
from pathlib import Path

import oracle
from check_append import example_192
from reduction import need
from revision_case import window_check

APPS = {
    "compare-edits.pyz": "da891a7612352db09ac9e2584d7abea2f9905b192d457c942df062eae258ec5d",
    "verify-work.pyz": "045fedc0cfaed52ba3a3007cfcf3d430d679e10c014c6aaefe7ceed356ee0645",
}


def exact():
    """Check every start on X. No marker information enters the decision solver."""
    edit = example_192()
    c = edit.core
    work = bytes(c.expand())
    w, s = c.g.width, c.g.stride
    need(c.read(c.place((1, 1))) == (1, 1), "Missing upper bound")
    smaller = oracle.cover(work, w, c.budget - 1, stride=s)
    need(smaller.dictionary is None, "Unexpected cheap answer")
    # A fresh search must actually find a dictionary at the budget.
    right = oracle.cover(work, w, c.budget, stride=s)
    need(right.dictionary is not None, "No answer")
    starts = oracle.literal(work, w, right.dictionary, stride=s)
    window_check(starts, c.length, w, s)
    values = c.read(starts)
    raw = tuple(edit.old_starts()) + tuple(x + edit.border for x in starts)
    # Using all occurrences is unnecessary. A left-to-right pass keeps the
    # farthest eligible choice until the endpoint is reached.
    chosen = [0]
    prev = 0
    for a in raw[1:]:
        if a > chosen[-1] + s:
            need(prev > chosen[-1], "Uncovered position")
            chosen.append(prev)
        prev = a
    if chosen[-1] != prev:
        chosen.append(prev)
    need(edit.read(chosen) == values, "Case decode")
    return {
        "fresh": c.budget,
        "solver_rows": len(chosen),
        "recovered": list(values),
        "lower_calls": smaller.calls,
        "upper_calls": right.calls,
        "choices": right.words,
        "clauses": right.clauses,
        "suffix_starts": len(work) - w + 1,
    }


def ids(path, source):
    source = iter(source)
    with path.open("x", encoding="ascii", newline="\n") as f:
        while seq := list(islice(source, 4096)):
            f.write(" ".join(map(str, seq)))
            f.write("\n")


def packet(folder):
    app = {k: folder.resolve() / k for k in APPS}
    for k, path in app.items():
        need(
            sha256(path.read_bytes()).hexdigest() == APPS[k],
            "Different application " + k,
        )
    edit = example_192()
    c = edit.core
    text = bytes(c.expand())
    w = c.g.width
    positions = edit.place((1, 1))
    expected = {}
    for j in range(len(text) - w + 1):
        expected.setdefault(text[j : j + w], []).append(edit.border + j)
    groups = sorted(v for v in expected.values() if len(v) > 1)

    with tempfile.TemporaryDirectory(prefix="known-words-") as tmp:
        root = Path(tmp)
        a, b = root / "before.ids", root / "after.ids"
        old = range(c.labels, c.labels + edit.border)
        from itertools import chain

        ids(a, chain(old, text[: c.g.overlap]))
        ids(b, chain(old, text))
        out = root / "out"

        def run(name, *args):
            p = subprocess.run(
                [sys.executable, "-I", "-B", "-S", app[name], *args],
                cwd=root,
                check=False,
                capture_output=True,
                encoding="utf8",
                timeout=900,
            )
            if p.returncode:
                raise RuntimeError(p.stderr + p.stdout)
            return json.loads(p.stdout)

        report = run(
            "compare-edits.pyz", "--offline", "--json", "--ids", a, b, "--out", out
        )
        need(
            report == json.loads((out / "summary.json").read_bytes()),
            "Summary mismatch",
        )
        need(report["before_rows"] == edit.rows, "Wrong old row count")
        for key in ("minimum", "allowed"):
            file = out / (key + ".json")
            data = json.loads(file.read_bytes())
            (doc,) = data["documents"]
            need(
                doc["matches"] == list(edit.old_starts())
                and sorted(doc["duplicates"]) == groups,
                "Not the supplied equality data",
            )
            need(doc["tokens"] == edit.length, "Wrong length")
            checked = run("verify-work.pyz", "--certificate", file, "--json")
            checked = checked["supplied"]
            need(
                checked.pop("sha256") == sha256(file.read_bytes()).hexdigest(),
                "Digest mismatch",
            )
            need(checked == report[key]["check"], "Different verifier result")
            if key == "allowed":
                need(
                    checked["cap"] == edit.cap
                    and checked["lower"] <= c.budget <= checked["distinct"],
                    "Known solution outside the interval",
                )
                # Replace just the upper witness and recheck the resulting lower bound.
                doc["layout"] = list(positions)
                data["interval"][1] = c.budget
                sample = root / "known.json"
                sample.write_text(json.dumps(data), encoding="ascii")
                new = run("verify-work.pyz", "--certificate", sample, "--json")
                new = new["supplied"]
                need(
                    new["distinct"] == c.budget and new["rows"] == len(positions),
                    "Witness mismatch",
                )
                need(
                    new.pop("sha256") == sha256(sample.read_bytes()).hexdigest(),
                    "Witness digest",
                )
        return {
            "apps": APPS,
            "report": report,
            "known": new,
            "groups": len(groups),
            "candidates": edit.length - w + 1,
            "prior": edit.old_length,
            "appended": edit.length - edit.old_length,
        }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--apps", type=Path, help="Directory containing both portable study programs"
    )
    p.add_argument("--out", type=Path)
    a = p.parse_args()
    z = exact() if a.apps is None else packet(a.apps)
    print(json.dumps(z, sort_keys=True))
    if a.out:
        with a.out.open("x", encoding="ascii", newline="\n") as f:
            json.dump(z, f, indent=2, sort_keys=True)
            f.write("\n")
