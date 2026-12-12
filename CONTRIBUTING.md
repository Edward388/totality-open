# Contributing

Full chain: [github.com/Edward388/totality-chain](https://github.com/Edward388/totality-chain) holds every committed Lean file of the main chain (one Lake project per working copy, the same version as the paper's Lean appendix); clone it and run `lake build` to check any proof and `#print axioms` to see its axioms.

This repository accepts only Lean files, through pull requests; acceptance is decided by the automatic checks alone. Discussions: [Q&A](https://github.com/Edward388/totality-open/discussions/categories/q-a) for questions, [Working on](https://github.com/Edward388/totality-open/discussions/categories/working-on) to say in one line which statement or map step you are doing (so that work does not overlap), [Ideas](https://github.com/Edward388/totality-open/discussions/categories/ideas) for suggestions.

Contributions form a parallel world next to the main chain. Each contributor has a folder `Contrib/<your GitHub name>/`, and results are built up step by step: a pull request does not have to prove a whole statement of `OPEN.md` — a single lemma toward it is merged as well. Merged results can be imported by everyone, so contributors build on each other's work.

We accept both constructive and classical proofs. `#print axioms` of every theorem is recorded as it is: a theorem with no axioms is recorded as constructive, one that uses some of Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), as Mathlib does, as classical.

## Your folder

Your folder is `Contrib/<your GitHub name>/`, where a `-` of your GitHub name becomes `_` and a name that starts with a digit gets `u_` in front (Lean module names): for the account `jane-doe` it is `Contrib/jane_doe/`. Put any number of `.lean` files there, in subfolders if you like; folder and file names are Lean module names (letters, digits, `_`, a letter first). The build includes every file under `Contrib/` automatically: you never edit `lakefile.toml`.

A file may import
- the chain: `found/`, `lib/`, `FTAChain.lean` (and `W1/`–`W3/`), read-only copies of the main chain;
- the statements in `Open/`;
- merged files of any contributor, yours or others': `import Contrib.<name>.<File>`.

Map step. The first comment of each file names the step of a map in [`maps/`](maps/) it works on, in one line `Map step: <MAP>/<step>` (for example `Map step: PNP/O1`, `Map step: LANGLANDS/T5`, `Map step: YM/W-pos`; `<MAP>` is the file name in `maps/`), or `Map step: none` when it belongs to no step; the check requires this line. The flow: pick an open step in `maps/`, post one line in [Working on](https://github.com/Edward388/totality-open/discussions/categories/working-on), write the file with its `Map step:` line, fill in the pull request template (`Map step`, `Working on`). After the merge the step shows your contribution: [CONTRIBUTIONS.md](CONTRIBUTIONS.md) and https://yoonsulee.org/contributions.html carry the step, and the table of `maps/<MAP>.md` gets your name and file in its Contributions column (the map files of the main chain themselves are not changed).

Contributions must be new. Work that redoes, restates, renames or rearranges something already proved — in the main chain (see "Proved along the way" in maps/) or in an earlier merged contribution — may still be merged, but it is excluded when prize shares are computed. If two contributors prove the same step independently, the earlier merged one counts. The panel decides disputed cases. The record marks such files: `ci/contrib_deps.py` and [CONTRIBUTIONS.md](CONTRIBUTIONS.md) show *excluded (already proved)* or *excluded (step first done by #n)* next to them.

Besides, at the top of each file you may say what it works toward, in a comment with one or more lines `Target: ...`: an entry of `OPEN.md` (for example `Target: Open.PNP.O7`) or a step of a map in `maps/` (for example `Target: maps/PNP.md, O1`). The record shows it next to your theorems. An example file: `Warmup/ContribExample.lean` (see GETTING_STARTED.md, step 7).

## Checks

A pull request is checked automatically, and merged automatically when every check passes:
- every changed file has a line `Map step: <MAP>/<step>` or `Map step: none` in its first comment;
- every changed path is a `.lean` file under your own folder `Contrib/<your GitHub name>/`: `Open/`, other contributors' folders and every other path stay as they are;
- `lake build` succeeds for all of `Contrib/` (Lean version pinned in `lean-toolchain`, Lean 4 core only, no Mathlib);
- none of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` appears;
- `#print axioms` of each theorem lists nothing beyond Lean's three standard axioms; the result is recorded, and the pull request is labelled `constructive` (no theorem uses an axiom) or `classical`;
- comments, docstrings and names are in English (no Hangul or other non-Latin scripts).

A pull request that fails is closed with a link to the log: fix it and open a new one. A draft pull request is checked but not merged; mark it ready for review when you want it merged. A pull request that passes the check but changes any path other than `.lean` files under your own `Contrib/<your GitHub name>/` (for example `ci/`, `.github/`, `Open/`, `lakefile.toml`, `scripts/`, documentation or another contributor's folder) is never merged automatically: it is labelled `needs review`. This rule is applied by the workflow on `main`, which a pull request cannot change.

In the description of the pull request, write one line `Name: ...` with the name to be shown: your real name, your GitHub handle (`@handle`), or `anonymous`. Without this line your GitHub handle is used.

## Complete proofs of a statement

A theorem named `<Id>_proof`, for an entry of `OPEN.md` with a statement file, must have exactly the type written in the Statement column (for example `theorem O7_proof : Open.PNP.O7 := ...`; checked by `example : <Statement> := <Id>_proof`). Only such a complete proof changes the status of the entry in `OPEN.md` (to `proved`). Partial results never change `OPEN.md`; do not name them `<Id>_proof`.

## After the merge

- The contribution is listed, with your name (linked to your GitHub account), the theorems, their `#print axioms`, the target, the date and a link to the source, in [CONTRIBUTIONS.md](CONTRIBUTIONS.md), in `Contributions.pdf` (release [contributions](https://github.com/Edward388/totality-open/releases/tag/contributions), one chapter per contributor) and on https://yoonsulee.org/contributions.html. All three are made from `Contrib/` alone and rebuilt whenever `main` changes there.
- Merged contributions are not part of the main chain (the five parts of the work and the main text) and do not enter it automatically. The author may bring a merged result into the main chain; it then goes in separately, under the contributor's name (`Authors` line of the Lean header, a subsection of the main text with a link to the pull request, and a row of `CONTRIBUTORS.md` of the main chain with the track `constructive` or `classical (uses: ...)`).
- Prize: the conditions are those of [PRIZE.md](PRIZE.md). Partial results are welcome and count toward the prize. The prize is paid once the complete statement is proved, and it is then divided among all contributors whose merged work the final proof depends on, as recorded by its import graph (`python3 ci/contrib_deps.py Contrib.<name>.<File>` lists them). The shares are decided by an independent panel, not by the author. Work published elsewhere does not qualify. A later constructive proof of an entry already proved classically is recorded as a separate constructive result, with full credit; a prize is paid only once per entry. The author's own merged work counts in the import graph like anyone else's; the author's share is simply not paid out. The more of the ladder others build, the larger their share — and if the author's chain completes the proof alone, no prize is paid.

## Maps

[`maps/`](maps/) is where to see what is open: it holds, read-only, the open steps of the maps of the parts of the work (P versus NP, Langlands, standard conjectures, Yang–Mills, ...), kept up to date from the main chain. They show which lemmas are missing; they are not statements, and work in `Contrib/` does not change them. The steps are not split into statement files: name the step in your `Target:` line.

## Corrections of statements

Errors in a definition or statement: open a pull request that corrects them. Such a pull request changes only files in `Open/` (and `OPEN.md`), and nothing in `Contrib/`. It is checked automatically (`lake build` succeeds, none of the forbidden words above appears in `Open/`, comments and names are in English) and is not merged automatically. A pull request that changes `Open/` together with `Contrib/`, or any other path, is closed.

## Rights

Rights. Contributors retain full authorship and copyright of their own proofs, and are free to publish or reuse them anywhere. Two conditions apply: (1) by submitting a pull request, the contributor licenses the submission under the Apache License 2.0 and permits the proof to be included in this work and distributed with it, with attribution; (2) when the proof is published or presented elsewhere, the repository must be cited as the source of the statement (how to cite: [CITATION.cff](CITATION.cff)).

License: Apache License 2.0 (`LICENSE`); sources and attribution: `NOTICE`.

Problems in the main chain: if you find a problem in a proof, a definition or the text of the main chain (not a statement in Open/), write to yoonlee9302@gmail.com with the file or section and a short description. Corrections to statements in Open/ are still made by pull request.
