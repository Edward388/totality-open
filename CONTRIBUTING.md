# Contributing

This repository accepts only Lean proofs, through pull requests, and keeps no discussion space; acceptance is decided by the automatic checks alone.

1. Pick an entry of `OPEN.md` that has a statement file. Its statement is a `Prop` in `Open/` (for example `Open.PNP.O7`).
2. Add one file `Contrib/<Id>_<your-handle>.lean` containing
   `theorem <Id>_proof : Open.<File>.<Id> := ...`
   (see `ci/selftest/Example_selftest.lean` for a complete example).
   You may add any lemmas you need in that file or in new files under `Contrib/`.
3. A proof pull request changes nothing outside `Contrib/` (in particular `Open/`, `found/`, `lib/`, `ci/`, `.github/`). A pull request that does is closed.
4. Rules checked automatically (a failing pull request is closed):
   - `lake build` succeeds (Lean version pinned in `lean-toolchain`, Lean 4 core only, no Mathlib);
   - `#print axioms <Id>_proof` reports no axioms (not even `propext`, `Quot.sound`, `Classical.choice`);
   - the theorem's type is exactly the statement in `Open/` (checked by `example : Open.<File>.<Id> := <Id>_proof` and by comparing `Open/` with the base branch);
   - none of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` appears;
   - comments, docstrings and names are in English (no Hangul or other non-Latin scripts).
5. After the checks pass, the author reviews the proof and merges it into the main chain. The section of the main text then names the contributor and links the pull request, and the result is credited to the contributor.

Errors in a definition or statement: open a pull request that corrects them. Such a pull request changes only files in `Open/` (and `OPEN.md`), and nothing in `Contrib/`. It is checked automatically: `lake build` succeeds, none of the forbidden words above appears in `Open/`, and comments and names are in English. A pull request that changes `Open/` together with `Contrib/`, or any other path, is closed.

## Rights

Rights. Contributors retain full authorship and copyright of their own proofs, and are free to publish or reuse them anywhere. Two conditions apply: (1) by submitting a pull request, the contributor licenses the submission under the Apache License 2.0 and permits the proof to be included in this work and distributed with it, with attribution; (2) when the proof is published or presented elsewhere, this work and the repository must be cited as the source of the statement and the surrounding chain.

License: Apache License 2.0 (`LICENSE`); sources and attribution: `NOTICE`.
