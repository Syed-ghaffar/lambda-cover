# Finite reduction and auxiliary tests

Run commands from the [repository root](../README.md). See [relation.json](relation.json) for the input schema. The two endpoints index variables starting at zero, and each row gives one allowed value for each endpoint.

## Check the core construction

- `reduction.py` constructs the text. `demo.py` produces an example or reads a relation file.
- `oracle.py` and `proof_search.py` use actual factors of a text for the dictionary decision. `check.py` compares them with enumeration and exercises the construction.
- The formal dependency order is Blocks, Markers, Slots, Choices, Reduction and Input. The top-level `verify.py` also checks the [extension to exactly λ words](../supplement/Exact.lean).
- `Example.lean` produces the 1,992-symbol text for comparison with Python.
- `review.py` checks the SHA-256 manifest of 23 program and evidence files. It compares test results against the saved counts and the Lean axiom reports against the recorded inventory. The manifest excludes itself and this guide.

## Auxiliary cached-document variant

This variant charges for distinct new windows outside an old cache and limits how far consecutive windows may advance. It has an auxiliary prefix transfer proof in [Append.lean](Append.lean). It is separate from the statement of Theorem 1.

`revision_case.py`, `check_append.py` and `known_case.py` exercise this model. Run `python -B artifact/check_append.py --demo` for a synthetic width-192 instance. The standard suite recomputes the known optimum of ten fresh words and checks consistency with the stored application outputs in `evidence/apps.json`. The external application timings are historical measurements. Their executables are outside this distribution.
