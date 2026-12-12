# Prize

Prize statements: LGL and SC + MOT (each is fixed as a Lean statement in `Open/` on the definitions of the chain; until then its status is "statement in progress — pull requests cannot be checked yet"). SC is fixed: its prize statement is `Open.SCF.SC` in [Open/SCF.lean](Open/SCF.lean) (statement ready). LGL is still in progress:

The LGL prize statement will be fixed as a Lean proposition in Open/ before any claim can be made. Until then no submission for the LGL prize can be checked.

Nature of the two prize statements. SC asks whether each of the four forms (B, C, I, D) holds, so, like the Millennium Prize Problems, it is settled as true or false; the definitions it speaks of (Weil cohomology, algebraic cycles, homological and numerical equivalence) must first be built in the chain. LGL asserts that a correspondence exists, so formally it too is true or false, but a proof has to construct the correspondence, and its range is every number field F and every n, so no single case suffices. The check is the same for both: a submission is a Lean term whose type is the proposition fixed in `Open/`. The automatic checks do not distinguish between deciding and constructing; they check only that the proposition is proved.

| Id | File | Statement | Status |
|----|------|-----------|--------|
| LGL | `Open/Langlands.lean` | general Langlands reciprocity for GL_n over every number field | statement in progress — pull requests cannot be checked yet |
| SC | `Open/SCF.lean` (`Open.SCF.SC`) | Grothendieck's standard conjectures B, C, I, D over ℂ for the classical (Betti) Weil cohomology | statement ready |
| MOT | `Open/Motives.lean` | the category of pure motives over ℂ for the classical (Betti) Weil cohomology (prize together with SC) | statement in progress — pull requests cannot be checked yet |

A prize of USD 200,000 is offered for Lean proofs of both Grothendieck's standard conjectures over ℂ for the classical (Betti) Weil cohomology (entry SC) and the category of pure motives over ℂ for the same cohomology (entry MOT), under the same conditions as the Langlands prize. The amount is for the two entries together and is awarded once, after proofs of both SC and MOT have been accepted. Positive characteristic is not included. This covers the part of Grothendieck's unfinished programme on motives.

Both prizes (LGL and SC + MOT): Partial results are welcome and count toward the prize. The prize is paid once the complete statement is proved, and it is then divided among all contributors whose merged work the final proof depends on, as recorded by its import graph. The shares are decided by an independent panel, not by the author. Work published elsewhere does not qualify. The list of contributors a proof depends on is produced by `ci/contrib_deps.py` from the import graph of the final theorem. The author's own merged work counts in the import graph like anyone else's; the author's share is simply not paid out. The more of the ladder others build, the larger their share — and if the author's chain completes the proof alone, no prize is paid. Contributions must be new. Work that redoes, restates, renames or rearranges something already proved — in the main chain (see "Proved along the way" in maps/) or in an earlier merged contribution — may still be merged, but it is excluded when prize shares are computed. If two contributors prove the same step independently, the earlier merged one counts. The panel decides disputed cases.

Classical proofs, using only Lean's three standard axioms, qualify for the prize. A constructive proof with zero axioms is recorded as such; a later constructive proof of an entry already proved classically receives full credit but no second prize.

## Rights

Rights. Contributors retain full authorship and copyright of their own proofs, and are free to publish or reuse them anywhere. Two conditions apply: (1) by submitting a pull request, the contributor licenses the submission under the Apache License 2.0 and permits the proof to be included in this work and distributed with it, with attribution; (2) when the proof is published or presented elsewhere, the repository must be cited as the source of the statement (how to cite: [CITATION.cff](CITATION.cff)).

License: Apache License 2.0 (`LICENSE`); sources and attribution: `NOTICE`.

The category of pure motives (MOT) is part of the SC prize: the prize requires accepted proofs of both SC and MOT.
