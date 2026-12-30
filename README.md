# Open Problems

After cloning: run `scripts/get_cache.sh`, then `lake build` (about 20 seconds). Then open [Warmup/OnePlusOne.lean](Warmup/OnePlusOne.lean).

New here? [GETTING_STARTED.md](GETTING_STARTED.md) walks through a first pull request on a practice file in a few minutes. AI agents: read [AGENTS.md](AGENTS.md) (also as [CLAUDE.md](CLAUDE.md)).

**Contributions so far: [yoonsulee.org/contributions.html](https://yoonsulee.org/contributions.html)** ([CONTRIBUTIONS.md](CONTRIBUTIONS.md), [Contributions.pdf](https://github.com/Edward388/totality-open/releases/download/contributions/Contributions.pdf)) · Where it is open: [maps/](maps/) · Discussions: [Q&A](https://github.com/Edward388/totality-open/discussions/categories/q-a), [Working on](https://github.com/Edward388/totality-open/discussions/categories/working-on), [Ideas](https://github.com/Edward388/totality-open/discussions/categories/ideas)

Contributions are built up step by step, in parallel to the main chain: each contributor has a folder `Contrib/<GitHub name>/`, a single lemma toward an open statement is merged as well, and merged results can be imported by everyone. Merged contributions do not enter the main chain automatically; the author may bring one in, under the contributor's name.

Open collaboration. We accept both constructive and classical proofs. This work is a single dependency chain built from the bottom, and it is too large for me to complete alone. The open Millennium Prize problems and general Langlands reciprocity in the chain are published as Lean statements at https://github.com/Edward388/totality-open. Anyone may submit a Lean proof; proofs that compile are merged into the work, with full credit to the contributor. Proofs may use Lean's three standard axioms (propext, Classical.choice, Quot.sound), as Mathlib does; a proof with zero axioms is recorded as a constructive result. Where each classical principle is derived in the chain: [AXIOM_SOURCES.md](AXIOM_SOURCES.md). Only Lean files are accepted — the automated check verifies compilation, that #print axioms lists no axiom beyond these three, and that the statement matches the posted one. By working together, we may ultimately be able to achieve the grand unification of mathematics, the dream of every mathematician.

Mathlib bridge: [github.com/Edward388/totality-bridge](https://github.com/Edward388/totality-bridge) matches the chain's definitions to Mathlib's; Mathlib results enter the chain as hypotheses-to-conclusions ("C → X"), with the source of each principle in [AXIOM_SOURCES.md](AXIOM_SOURCES.md).

Full chain: [github.com/Edward388/totality-chain](https://github.com/Edward388/totality-chain) holds every committed Lean file of the main chain (one Lake project per working copy, the same version as the paper's Lean appendix); clone it and run `lake build` to check any proof and `#print axioms` to see its axioms.

Prize. A prize of USD 1,100,000 is offered for a Lean proof of complete general Langlands reciprocity contributed to this chain — submitted as a pull request to the repository and merged after passing the automated check. The statement is fixed as a Lean proposition in the repository; the automated check decides, not publication in a journal unlike the Clay Institute. AI-generated and AI-assisted proofs are absolutely and unconditionally welcome; only the automated check decides. Classical proofs, using only Lean's three standard axioms, qualify for the prize. A constructive proof with zero axioms is recorded as such; a later constructive proof of an entry already proved classically receives full credit but no second prize. Partial results are welcome and count toward the prize. The prize is paid once the complete statement is proved, and it is then divided among all contributors whose merged work the final proof depends on, as recorded by its import graph. The shares are decided by an independent panel, not by the author. The panel has not yet been appointed; its members will be announced here once decided. Work published elsewhere does not qualify. Each of the other open problems in the repository, apart from the Millennium problems, will carry its own prize, to be announced. A prize of USD 200,000 is offered for Lean proofs of both Grothendieck's standard conjectures over ℂ for the classical (Betti) Weil cohomology (entry SC) and the category of pure motives over ℂ for the same cohomology (entry MOT), under the same conditions as the Langlands prize. The amount is for the two entries together and is awarded once, after proofs of both SC and MOT have been accepted. Positive characteristic is not included. This covers the part of Grothendieck's unfinished programme on motives. Full terms: [PRIZE.md](PRIZE.md). No prize is attached to the Millennium problems listed here; those already carry the Clay Institute's. Thus, a contributor who proves one may pursue the Clay Institute's prize for it. The author's own merged work counts in the import graph like anyone else's; the author's share is simply not paid out. The more of the ladder others build, the larger their share — and if the author's chain completes the proof alone, no prize is paid.

Rights. Contributors retain full authorship and copyright of their own proofs, and are free to publish or reuse them anywhere. Two conditions apply: (1) by submitting a pull request, the contributor licenses the submission under the Apache License 2.0 and permits the proof to be included in this work and distributed with it, with attribution; (2) when the proof is published or presented elsewhere, the repository must be cited as the source of the statement (how to cite: [CITATION.cff](CITATION.cff)).

Rules. Contributions come only as pull requests. Discussions: [Q&A](https://github.com/Edward388/totality-open/discussions/categories/q-a) for questions, [Working on](https://github.com/Edward388/totality-open/discussions/categories/working-on) to say in one line which statement or map step you are doing (so that work does not overlap), [Ideas](https://github.com/Edward388/totality-open/discussions/categories/ideas) for suggestions. An error in a definition or statement is reported by a pull request that corrects it. Entries marked “statement in progress” have no fixed Lean statement yet, so pull requests for them cannot be checked yet. A problem in a proof, a definition or the text of the main chain (not a statement in Open/) is reported to yoonlee9302@gmail.com, with the file or section and a short description.

- Open problems: [OPEN.md](OPEN.md)
- Rules and checks: [CONTRIBUTING.md](CONTRIBUTING.md)
- License: Apache License 2.0 ([LICENSE](LICENSE)); sources: [NOTICE](NOTICE); rights of contributors: [CONTRIBUTING.md](CONTRIBUTING.md#rights), [PRIZE.md](PRIZE.md)
- Main text: https://yoonsulee.org
- Contributions: [CONTRIBUTIONS.md](CONTRIBUTIONS.md), [Contributions.pdf](https://github.com/Edward388/totality-open/releases/download/contributions/Contributions.pdf), https://yoonsulee.org/contributions.html
- Where it is open: [maps/](maps/) (open steps of each part, read-only, updated from the main chain)
- Layout: `Open/` statements, `Contrib/<GitHub name>/` contributions (one folder per contributor), `maps/` open steps, `found/`, `lib/`, `FTAChain.lean` (and `W1/`, `W2/`, `W3/` for the statements of the other parts of the chain) read-only copies of the main chain (the whole chain: [totality-chain](https://github.com/Edward388/totality-chain)) (Lean 4 core, no Mathlib).

<!-- ttcorr -->
## Corrections

- v2026.12.25: the Lean appendix (and this repository) listed totality5/work/imported/NoSelfVerify.lean, the original version whose cantor_inj uses Classical.em, as checked with no axioms; the checked axiom-free version is totality5/work/found/NoSelfVerify.lean (the only one any module imports). Corrected in the next release.
<!-- /ttcorr -->

<!-- ttcite -->
## How to cite

Cite this repository (GitHub's "Cite this repository" gives the same, from [CITATION.cff](CITATION.cff)); the paper
it belongs to is on Zenodo, doi:10.5281/zenodo.18439957.

```bibtex
@software{lee_totality_open,
  author  = {Lee, Yoonsu},
  title   = {The Totality Theorem: Lean 4 open problems},
  version = {v2026.12.30},
  date    = {2026-12-30},
  url     = {https://github.com/Edward388/totality-open},
  license = {Apache-2.0}
}
```
<!-- /ttcite -->
