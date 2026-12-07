# Contributing

This repository accepts only Lean proofs, through pull requests, and keeps no discussion space; acceptance is decided by the automatic checks alone.

We accept both constructive and classical proofs. Proofs may use Lean's three standard axioms (propext, Classical.choice, Quot.sound), as Mathlib does; a proof with zero axioms is recorded as a constructive result. A pull request that passes the checks is labelled `constructive` (`#print axioms` reports no axioms) or `classical` (it uses some of the three; the label comment lists which).

1. Pick an entry of `OPEN.md` that has a statement file. Its statement is a `Prop` in `Open/` (for example `Open.PNP.O7`).
2. Add one file `Contrib/<Id>_<your-handle>.lean` containing
   `theorem <Id>_proof : <Statement> := ...`
   where `<Statement>` is the name written in the Statement column of `OPEN.md`, exactly as it is there
   (for example `Open.PNP.O7`, `Open.NS.NSFull`, `Open.NS.G795cn`; the namespace need not be the file name).
   (see `ci/selftest/Example_selftest.lean` for a complete example).
   You may add any lemmas you need in that file or in new files under `Contrib/`.
3. A proof pull request changes nothing outside `Contrib/` (in particular `Open/`, `found/`, `lib/`, `W1/`–`W3/`, `ci/`, `.github/`). A pull request that does is closed.
4. Rules checked automatically (a failing pull request is closed):
   - `lake build` succeeds (Lean version pinned in `lean-toolchain`, Lean 4 core only, no Mathlib);
   - `#print axioms <Id>_proof` lists no axiom beyond Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), as Mathlib does;
   - the theorem's type is exactly the statement in `Open/` (checked by `example : <Statement> := <Id>_proof`, with `<Statement>` the name in the Statement column of `OPEN.md`, and by comparing `Open/` with the base branch);
   - none of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` appears;
   - comments, docstrings and names are in English (no Hangul or other non-Latin scripts).
5. In the description of the pull request, write one line `Name: ...` with the name to be shown: your real name, your GitHub handle (`@handle`), or `anonymous`. Without this line your GitHub handle is used.
6. After the checks pass, the author reviews the proof and may merge it.

## What happens after your PR is merged

- The merged Lean file is copied into the main chain, next to the entry it proves, with the name you chose added to the `Authors` line of its header (Mathlib style; `Anonymous contributor` if you chose `anonymous`).
- The section of the main text that holds the entry gets a subsection with your name, a link to the pull request and the full Lean file; it appears both in the PDF and in the web edition (https://yoonsulee.org).
- `CONTRIBUTORS.md` of the main chain gets a row: entry, contributor, pull request, date, track (`constructive`, or `classical (uses: ...)`); the subsection in the main text states the same track.
- A later constructive proof of an entry already merged as classical is recorded as a separate constructive result, with full credit to its contributor; a prize is paid only once per entry.
- Whether and when a merged proof is brought into the main chain is decided by the author.

Errors in a definition or statement: open a pull request that corrects them. Such a pull request changes only files in `Open/` (and `OPEN.md`), and nothing in `Contrib/`. It is checked automatically: `lake build` succeeds, none of the forbidden words above appears in `Open/`, and comments and names are in English. A pull request that changes `Open/` together with `Contrib/`, or any other path, is closed.

## Rights

Rights. Contributors retain full authorship and copyright of their own proofs, and are free to publish or reuse them anywhere. Two conditions apply: (1) by submitting a pull request, the contributor licenses the submission under the Apache License 2.0 and permits the proof to be included in this work and distributed with it, with attribution; (2) when the proof is published or presented elsewhere, the repository must be cited as the source of the statement (how to cite: [CITATION.cff](CITATION.cff)).

License: Apache License 2.0 (`LICENSE`); sources and attribution: `NOTICE`.

Problems in the main chain: if you find a problem in a proof, a definition or the text of the main chain (not a statement in Open/), write to yoonlee9302@gmail.com with the file or section and a short description. Corrections to statements in Open/ are still made by pull request.
