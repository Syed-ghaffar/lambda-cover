# Equal-Length λ-Cover Is W[1]-Hard on Binary Strings

**Syed Ahsan Ghaffar** · Independent researcher · Preprint v1.0.0 · 16 December 2026

Zenodo DOI [10.5281/zenodo.25311060](https://doi.org/10.5281/zenodo.25311060)

[Read the paper](paper/lambda-cover.pdf) · [LaTeX source](paper/lambda-cover.tex) · [Exact-cardinality proof](supplement/Exact.lean) · [Verification log](supplement/logs/verify.txt)

A dictionary can reuse each word wherever it occurs. Can a small dictionary cover an entire text when all its words must have the same specified length? The paper shows that the number of distinct words alone is a hard parameter, even on a binary alphabet.

## Main result

The prescribed-length decision problem is W[1]-hard in the number λ of distinct words. An FPT algorithm would therefore imply FPT = W[1]. Under ETH, the paper rules out time f(λ) n^{o(λ/log λ)} for any computable f. Here k may grow with the input. For constant k, a branching algorithm is fixed-parameter tractable in λ.

This addresses the decision interpretation of [Radoszewski and Straszyński’s question, ESA 2020, §6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol173-esa2020/LIPIcs.ESA.2020.77/LIPIcs.ESA.2020.77.pdf#page=14). A separate corollary addresses shortest common length over a growing alphabet. The paper makes no claim about enumeration delay.

## Try the two examples

Run these commands at the repository root with Python 3.11 or later. No packages are needed for these examples.

```sh
python -B artifact/demo.py --input artifact/relation.json --solve
python -B artifact/demo.py --input supplement/conflict.json --solve
```

| Instance | Text length | Width | Budget | Expected decision |
| --- | ---: | ---: | ---: | --- |
| Two variables must agree | 1,992 | 33 | 10 | YES |
| They must agree and disagree | 3,312 | 33 | 12 | NO |

An input has a domain size, a number of zero-based variables, and a list of binary relations. Each relation specifies endpoints `u`, `v` and the allowed ordered pairs in `rows`. See [the example](artifact/relation.json). Use nonempty tables with distinct rows.

## Reproduce the evidence

Install [Lean 4.21.0](https://github.com/leanprover/lean4/releases/tag/v4.21.0) to reproduce the formal checks. Use the following commands from the root. The first command runs the short Python checks on its own. The second runs the full suite and builds the proofs in temporary directories.

```sh
python -B artifact/review.py --quick
python -B -X utf8 verify.py lean
```

If Lean is outside your PATH, replace `lean` with the full path to its executable. The optional second solver and arithmetic checks use Python-SAT and Z3. Use a fresh Python environment. The recorded run uses Python 3.14.

```sh
python -m pip install -r requirements-checks.txt
python -B supplement/independent.py
python -B supplement/inequalities.py
```

| Claim | Code and scope |
| --- | --- |
| Finite constraints reduce to actual text coverage | [Input.lean](artifact/Input.lean) proves equivalence and a tight budget. [Blocks.lean](artifact/Blocks.lean) defines occurrences and global coverage. |
| Exactly λ distinct occurring words | [Exact.lean](supplement/Exact.lean) removes absent and repeated words and proves `EqualCover.Input.exact_answer`. |
| Arbitrary bit offsets | [Binary.lean](supplement/binary/Binary.lean) recovers the payload and [Phase.lean](supplement/binary/Phase.lean) checks the rounding inequalities. |
| Computational evidence | The [SAT checks](supplement/logs/sat.txt) compare 52 decisions with direct enumeration and reject 36 smaller budgets and 64 shorter widths. [Z3](supplement/logs/inequalities.txt) checks 29 arithmetic implications. |
| Mathematical arguments | Sections 5–6 of the paper give the composition of the binary encoding, graph reduction, growth estimates, ETH consequence and shortest-length argument. |

The main mathematical claim is a preprint result. The formal checks cover the statements identified above. Independent peer review and priority assessment remain open.

The [artifact directory](artifact/README.md) also includes tests and proofs for an auxiliary cached-document problem. The main reduction does not depend on that application. The SAT checker uses the same text constructor and a separate decision procedure. It adds coverage clauses for missed positions until every position is covered or the problem is infeasible.

## Build the paper

From the repository root, run `tectonic paper/lambda-cover.tex` with [Tectonic](https://tectonic-typesetting.github.io/). The TeX source contains both figures and the bibliography. The first build may download standard TeX packages. The checked PDF is included.

## Contributions

Syed Ahsan Ghaffar initiated and directed the research project on efficient document indexing and requested investigation and verification of the resulting string-cover problem. OpenAI Codex agents developed the mathematical construction and proof arguments, wrote the Lean and Python code, ran the computational checks, searched the literature and prepared the manuscript and figures. The supplementary exact-cardinality proof, binary checks, SAT comparison and arithmetic checks also used these tools. The reported counts come from executions of the included programs. The author is responsible for the claims and attribution in this preprint.

## Citation and license

Ghaffar, S. A. (2026). *Equal-Length λ-Cover Is W[1]-Hard on Binary Strings* (Version 1.0.0) [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.25311060](https://doi.org/10.5281/zenodo.25311060)

[CITATION.cff](CITATION.cff) provides the citation in machine-readable form.

The manuscript, figures and documentation are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code, formal proofs and test data use the [MIT license](LICENSE).
