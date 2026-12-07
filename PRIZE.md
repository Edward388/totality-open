# Prize

Prize statements: LGL and SC (each is fixed as a Lean statement in `Open/` on the definitions of the chain; until then its status is "statement in progress — pull requests cannot be checked yet"):

The prize statement will be fixed as a Lean proposition in Open/ before any claim can be made. Until then no submission for the prize can be checked.

Nature of the two prize statements. SC asks whether each of the four forms (B, C, I, D) holds, so, like the Millennium Prize Problems, it is settled as true or false; the definitions it speaks of (Weil cohomology, algebraic cycles, homological and numerical equivalence) must first be built in the chain. LGL asserts that a correspondence exists, so formally it too is true or false, but a proof has to construct the correspondence, and its range is every number field F and every n, so no single case suffices. The check is the same for both: a submission is a Lean term whose type is the proposition fixed in `Open/`. The automatic checks do not distinguish between deciding and constructing; they check only that the proposition is proved.

| Id | File | Statement | Status |
|----|------|-----------|--------|
| LGL | `Open/Langlands.lean` | general Langlands reciprocity for GL_n over every number field | statement in progress — pull requests cannot be checked yet |
| SC | `Open/StandardConj.lean` | Grothendieck's standard conjectures B, C, I, D over ℂ for the classical (Betti) Weil cohomology | statement in progress — pull requests cannot be checked yet |

A prize of USD 15,000 is offered for a Lean proof of Grothendieck's standard conjectures over ℂ for the classical (Betti) Weil cohomology (entry SC), under the same conditions as the Langlands prize. Positive characteristic is not included. The prize also covers the category of motives (entry MOT), which follows from SC inside the chain — Grothendieck's unfinished programme included.

Classical proofs, using only Lean's three standard axioms, qualify for the prize. A constructive proof with zero axioms is recorded as such; a later constructive proof of an entry already proved classically receives full credit but no second prize.

## Rights

Rights. Contributors retain full authorship and copyright of their own proofs, and are free to publish or reuse them anywhere. Two conditions apply: (1) by submitting a pull request, the contributor licenses the submission under the Apache License 2.0 and permits the proof to be included in this work and distributed with it, with attribution; (2) when the proof is published or presented elsewhere, this work and the repository must be cited as the source of the statement and the surrounding chain (how to cite: [CITATION.cff](CITATION.cff)).

License: Apache License 2.0 (`LICENSE`); sources and attribution: `NOTICE`; how to cite this work and the repository (condition 2): Yoonsu Lee, *The Totality Theorem: Resolution of the Closed Universe Paradox through Observer-Universe Equivalence*, doi:[10.5281/zenodo.18439957](https://doi.org/10.5281/zenodo.18439957), and this repository (`CITATION.cff`).

The category of pure motives (MOT) is an open entry in `OPEN.md`, not a prize statement: once SC is proved it follows inside the chain.
