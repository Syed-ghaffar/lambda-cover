"""Verify the equal-length cover package and, optionally, rerun Lean locally."""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import tempfile
from hashlib import sha256
from pathlib import Path

import check
import check_append
import known_case
from reduction import construct, need

HERE = Path(__file__).resolve().parent
ORDER = (
    "Blocks",
    "Markers",
    "Slots",
    "Choices",
    "Reduction",
    "Input",
    "Append",
    "Example",
)


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def manifests():
    seen = set()
    for line in (HERE / "SHA256SUMS").read_text("ascii").splitlines():
        value, key = line.split("  ", 1)
        file = HERE / key
        need(
            key not in seen
            and file.resolve().is_relative_to(HERE)
            and not file.is_symlink(),
            "Invalid file list",
        )
        need(digest(file) == value, "Changed file " + key)
        seen.add(key)
    print(len(seen), "files match the included manifest.", flush=True)


def match_output(text):
    k, amount, word = text.strip().split("\n", 2)
    raw = json.loads(word)
    if isinstance(raw, str):
        raw = json.loads(raw)
    case = construct(check.example())
    need((int(k), int(amount)) == (case.width, case.budget), "Width or budget mismatch")
    need(tuple(raw) == case.expand(), "The example encodings differ")
    return {
        "length": len(raw),
        "width": int(k),
        "budget": int(amount),
        "symbols": sha256(bytes(raw)).hexdigest(),
    }


def proof(lean):
    result = {}
    with tempfile.TemporaryDirectory(prefix="word-check-") as temp:
        env = os.environ.copy()
        env["LEAN_PATH"] = temp
        ver = subprocess.check_output(
            [lean, "--version"], cwd=HERE, env=env, encoding="utf8"
        )
        print(ver.strip(), flush=True)
        need("version 4.21.0" in ver, "Use Lean 4.21.0 to compare the logs")
        for item in ORDER:
            path = HERE / (item + ".lean")
            contents = path.read_text("utf8")
            need(not re.search(r"\b(?:sorry|admit|unsafe|axiom)\b", contents), item)
            checked = subprocess.run(
                [
                    lean,
                    "-j1",
                    "-DwarningAsError=true",
                    "-o",
                    Path(temp) / (item + ".olean"),
                    path.name,
                ],
                cwd=HERE,
                check=False,
                env=env,
                capture_output=True,
                encoding="utf8",
                timeout=600,
            )
            if checked.returncode:
                print(checked.stdout, checked.stderr, flush=True)
                checked.check_returncode()
            need(not checked.stderr.strip(), item + " compiler output")
            if item == "Example":
                body = match_output(checked.stdout)
                print(
                    item,
                    body["length"],
                    "of",
                    body["length"],
                    "characters agree.",
                    flush=True,
                )
            else:
                lines = checked.stdout.strip().splitlines()
                need(
                    len(lines) > 0 and len(lines) == contents.count("#print axioms"),
                    item + " declarations",
                )
                for line in lines:
                    if line.endswith("does not depend on any axioms"):
                        continue
                    need(
                        "depends on axioms:" in line and line.endswith("]"),
                        item + " output",
                    )
                    axioms = set(line.rsplit("[", 1)[-1][:-1].split(", "))
                    need(
                        axioms <= {"propext", "Classical.choice", "Quot.sound"},
                        "Unexpected axioms in " + item,
                    )
                body = {"axioms": lines}
                print(item, len(lines), "declarations.", flush=True)
            result[item] = {"source": digest(path), **body}
    return result


def check_run(quick, lean):
    manifests()
    sample = check.run(quick)
    baseline = json.loads((HERE / "evidence/finite.json").read_bytes())
    need(
        sample["code"] == baseline["code"] and sample["example"] == baseline["example"],
        "Different code or sample",
    )
    if not quick:
        need(sample == baseline, "Different finite test counts")
    print(sample["tests"], flush=True)
    append = check_append.run(quick)
    archived = json.loads((HERE / "evidence/append.json").read_bytes())
    need(append["code"] == archived["code"], "Append test code differs")
    if not quick:
        need(append == archived, "Different overlap test counts")
    print(append["tests"], flush=True)
    actual = known_case.exact()
    need(
        actual == json.loads((HERE / "evidence/known.json").read_bytes()),
        "Known input result",
    )
    apps = json.loads((HERE / "evidence/apps.json").read_bytes())
    bounds = apps["report"]["allowed"]["check"]
    need(
        apps["apps"] == known_case.APPS
        and apps["known"]["distinct"] == actual["fresh"]
        and bounds["lower"] <= actual["fresh"] <= bounds["distinct"],
        "Application result",
    )
    print(
        "Width 192, exact count",
        actual["fresh"],
        "fresh words. Portable applications use stored results.",
        flush=True,
    )
    report = json.loads((HERE / "evidence/lean.json").read_bytes())
    need(report["Example"]["symbols"] == sample["example"]["symbols"], "Wrong example")
    for item in ORDER:
        need(
            report[item]["source"] == digest(HERE / (item + ".lean")),
            item + " source mismatch",
        )
    if lean:
        need(proof(lean) == report, "Proof checks differ from the recorded output")
    else:
        print("Lean was not run. Supply --lean to replay the source checks.")
    print("Selected checks complete.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean", nargs="?", const="lean", help="Lean 4.21.0 executable"
    )
    parser.add_argument("--quick", action="store_true", help="Smaller finite test sets")
    args = parser.parse_args()
    check_run(args.quick, args.lean)
