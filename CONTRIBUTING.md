# Contributing

Only Lean files are accepted, and only through pull requests.

1. Pick an entry of `OPEN.md` that has a statement file. Its statement is a `Prop` in `Open/` (for example `Open.PNP.O7`).
2. Add one file `Contrib/<Id>_<your-handle>.lean` containing
   `theorem <Id>_proof : Open.<File>.<Id> := ...`
   (see `ci/selftest/Example_selftest.lean` for a complete example).
   You may add any lemmas you need in that file or in new files under `Contrib/`.
3. Change nothing outside `Contrib/` (in particular `Open/`, `found/`, `lib/`, `ci/`, `.github/`). A pull request that does is closed.
4. Rules checked automatically (a failing pull request is closed):
   - `lake build` succeeds (Lean version pinned in `lean-toolchain`, Lean 4 core only, no Mathlib);
   - `#print axioms <Id>_proof` reports no axioms (not even `propext`, `Quot.sound`, `Classical.choice`);
   - the theorem's type is exactly the statement in `Open/` (checked by `example : Open.<File>.<Id> := <Id>_proof` and by comparing `Open/` with the base branch);
   - none of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` appears;
   - comments, docstrings and names are in English (no Hangul or other non-Latin scripts).
5. After the checks pass, the author reviews the proof and merges it into the main chain. The section of the main text then names the contributor and links the pull request, and the result is credited to the contributor.

Issues: use the templates (question, error in a definition or statement, proof idea). Open-ended discussion belongs in Discussions.
