# Open problems of the chain

New here? [GETTING_STARTED.md](GETTING_STARTED.md) walks through a first pull request on a practice file in a few minutes.

Partial results are merged too: each contributor builds up results step by step in `Contrib/<GitHub name>/` (see [CONTRIBUTING.md](CONTRIBUTING.md)); the status below changes only when a statement is proved completely. Merged work: [CONTRIBUTIONS.md](CONTRIBUTIONS.md); open steps: [maps/](maps/); who works on what: [Working on](https://github.com/Edward388/totality-open/discussions/categories/working-on).

Each entry with a statement file is a Lean `Prop` in `Open/`. A complete proof is a theorem `<Id>_proof` in
`Contrib/<GitHub name>/` (see `CONTRIBUTING.md`). We accept both constructive and classical proofs: a proof may use Lean's three standard axioms (propext, Classical.choice, Quot.sound), as Mathlib does, and a proof with zero axioms is recorded as a constructive result. Where each classical principle is derived in the chain: [AXIOM_SOURCES.md](AXIOM_SOURCES.md). The definitions and tools the statements use are read-only copies of
the main chain (`found/`, `lib/`, `FTAChain.lean`; `W1/`, `W2/`, `W3/` for the statements of the other parts of the chain). Links point to the sections of the main text at
https://yoonsulee.org (page names follow the current build of the text).

Full chain: [github.com/Edward388/totality-chain](https://github.com/Edward388/totality-chain) holds every committed Lean file of the main chain (one Lake project per working copy, the same version as the paper's Lean appendix); clone it and run `lake build` to check any proof and `#print axioms` to see its axioms.

## Entries with a Lean statement (pull requests accepted)

| Id | Status | Area | Statement | One line | Main text |
|----|--------|------|-----------|----------|-----------|
| O0 | statement ready | P vs NP | `Open.PNP.O0` (or the other answer `Open.PNP.O0eq`) | Some language in NP_RM is not in P_RM, for the register machines of the chain (`found/Pnp20`, `found/Owf4`). | [Section 85, P versus NP](https://yoonsulee.org/ref/sec-pnp.html) |
| O7 | statement ready | P vs NP | `Open.PNP.O7` | Average-case hardness of the time-bounded description threshold with bounded advice (`found/Owf343.KtAvgHardB`) for some decoder. In the chain it is equivalent to one-way functions and to pseudorandom generators (`found/Owf443`) and implies O0 (`found/Owf447`). | [Section 85, P versus NP](https://yoonsulee.org/ref/sec-pnp.html) |
| Example | statement ready | P vs NP | `Open.PNP.Example` | Already proved in the chain (`found/Pnp86.s2drm`); it shows the submission format. | [Section 85](https://yoonsulee.org/ref/sec-pnp.html) |
| G758 | statement ready | Hodge | `Open.Hodge.G758` | The length-5 seed at m = 72 is algebraic (in AlgStd). | [Section 82, Hodge](https://yoonsulee.org/ref/sec-hodge.html) |
| G510b | statement ready | Hodge | `Open.Hodge.G510b` | The remaining length-5 seeds at m = 48 and m = 72 are algebraic. | [Section 82, Hodge](https://yoonsulee.org/ref/sec-hodge.html) |
| G479c | statement ready | Hodge | `Open.Hodge.G479c` | Every unreached length-6 orbit at m = 140 and m = 144 is algebraic. | [Section 82, Hodge](https://yoonsulee.org/ref/sec-hodge.html) |
| G479cQ | statement ready | Hodge | `Open.Hodge.G479cQ` | Every unreached length-6 orbit at m = 140 and m = 144 is rationally algebraic. | [Section 82, Hodge](https://yoonsulee.org/ref/sec-hodge.html) |
| HodgeConjR | statement ready | Hodge | `Open.HodgeF.HodgeConjR` | Every smooth projective complex variety has a triangulation, and for every triangulation every rational Hodge class is a rational linear combination of classes of algebraic cycles, with all the integrals that compare them existing. | [Section 82, Hodge](https://yoonsulee.org/ref/sec-hodge.html) |
| HodgeConjR2 | statement ready | Hodge | `Open.HodgeF.HodgeConjR2` | No smooth projective complex variety is without a triangulation, and for every triangulation every rational Hodge class is a rational linear combination of classes of algebraic cycles, with all the integrals that compare them existing. | [Section 82, Hodge](https://yoonsulee.org/ref/sec-hodge.html) |
| NSFull | statement ready | Navier–Stokes | `Open.NS.NSFull` | Clay form (B), period 2π, ν = 1: every smooth real divergence-free datum on the three-dimensional torus has a global smooth solution of the Navier–Stokes equations. | [Section 80, Navier–Stokes](https://yoonsulee.org/ref/sec-ns.html) |
| G795 | statement ready | Navier–Stokes | `Open.NS.G795` | Truncation- and step-uniform enstrophy bound for the concrete Galerkin scheme. | [Section 80, Navier–Stokes](https://yoonsulee.org/ref/sec-ns.html) |
| G795cnR | statement ready | Navier–Stokes | `Open.NS.G795cnR` | Approximate CN runs exist, and every one has a truncation- and step-uniform enstrophy bound. | [Section 80, Navier–Stokes](https://yoonsulee.org/ref/sec-ns.html) |
| T39a | statement ready | BSD | `Open.BSD.T39a` | Tunnell's criterion: a rational point with y ≠ 0 forces A = 2B. | [Section 81, Birch–Swinnerton-Dyer](https://yoonsulee.org/ref/sec-bsd.html) |
| T39b | statement ready | BSD | `Open.BSD.T39b` | The converse, the BSD direction for E_n: A = 2B gives a rational point with y ≠ 0. | [Section 81, Birch–Swinnerton-Dyer](https://yoonsulee.org/ref/sec-bsd.html) |
| T39 | statement ready | BSD | `Open.BSD.T39` | N squarefree is congruent (E_n has a point with y ≠ 0) exactly when A = 2B. | [Section 81, Birch–Swinnerton-Dyer](https://yoonsulee.org/ref/sec-bsd.html) |
| T39fullOrdR | statement ready | BSD | `Open.BSDF.T39fullOrdR` | Every elliptic curve over ℚ has a minimal model E′, L(E′, s) is entire and ord_{s=1} L(E′, s) = rank E′(ℚ). | [Section 81, Birch–Swinnerton-Dyer](https://yoonsulee.org/ref/sec-bsd.html) |
| T39fullR | statement ready | BSD | `Open.BSDF.T39fullR` | The Birch and Swinnerton-Dyer conjecture with the leading-coefficient formula, for a minimal model E′ of every elliptic curve E over ℚ, with #Ш ≥ 1. | [Section 81, Birch–Swinnerton-Dyer](https://yoonsulee.org/ref/sec-bsd.html) |
| T45 | statement ready | Yang–Mills | `Open.YangMills.T45` | Four-dimensional SU(2) Yang–Mills: along couplings beta_k → ∞ (lattice spacing 2^(-k), physical box side 2^(m_k + 1) with m_k ≥ k), the lattice Wilson theory has a continuum limit S of the renormalised action-density field which satisfies the Osterwalder–Schrader axioms, is non-trivial, and has a mass gap. (the SU(2) case; the Clay statement is T45C) | [Section 93, Yang–Mills](https://yoonsulee.org/v2se2.html) |
| T45C | statement ready | Yang–Mills | `Open.YangMillsC.T45C` | Yang–Mills for every compact simple gauge group G (Clay form): there are a Haar integral of G, couplings beta_k → ∞, volumes m_k ≥ k, renormalisation constants for every local gauge-invariant observable shape and Schwinger functions S of the labelled fields such that the lattice Wilson correlations converge to S, S satisfies OS0–OS3 (with a linear action of the rotations on the labels, geometric on the hypercubic group), is non-trivial, non-degenerate on every fluctuating shape, and has a mass gap on the whole vacuum-orthogonal space. | [Section 93, Yang–Mills](https://yoonsulee.org/v2se2.html) |
| T21 | statement ready | Langlands | `Open.Langlands.T21` | At every prime π of prime norm in O_d (d = 1, 2, 7, 11) the relation matrix of Γ₀(π) loses rank only along the cuspidal and Eisenstein directions. | [Section 95, the determinant condition](https://yoonsulee.org/ref/sec-det.html) |
| G4b2 | statement ready | Langlands | `Open.Langlands.G4b2` | For every n ≥ 1 the n-th coefficient of η(z)²η(11z)² equals the n-th L-series coefficient of 11a. | [Section 95, the determinant condition](https://yoonsulee.org/ref/sec-det.html) |
| SC | statement ready (prize, together with MOT) | Motives | `Open.SCF.SC` | Grothendieck's standard conjectures over ℂ for the classical (Betti) Weil cohomology: Lefschetz type (B), Künneth type (C), Hodge type (I), and homological = numerical equivalence (D); positive characteristic (ℓ-adic) is out of scope. | [Section 84, Standard Conjectures](https://yoonsulee.org/ref/sec-sc.html) |

## Entries whose Lean statement is in progress

The objects these problems speak about (number fields, adeles, automorphic representations, l-adic Galois representations, Weil cohomology theories, motives) are
being defined inside the chain (Lean 4 core, no axioms). Each entry gets a fixed statement file in `Open/`
on the concrete definitions of the chain; until then pull requests for it cannot be checked.

| Id | Status | Area | One line | Main text |
|----|--------|------|----------|-----------|
| LGL | statement in progress — pull requests cannot be checked yet (prize) | Langlands | General reciprocity: for every number field F and every n, regular algebraic cuspidal automorphic representations of GL_n over F correspond to irreducible geometric l-adic Galois representations of F, with matching Frobenius and Satake polynomials at almost all places. The definitions (number fields, adeles, automorphic forms, absolute Galois groups, l-adic representations) are being built in the chain. | [Section 79, General Reciprocity](https://yoonsulee.org/ref/sec-general-reciprocity.html) |
| MOT | statement in progress — pull requests cannot be checked yet (prize, together with SC) | Motives | The category of pure motives over ℂ (characteristic 0), for the classical (Betti) Weil cohomology: a semisimple abelian rigid tensor category of motives with morphisms the numerical correspondences, through which the Betti cohomology factors by an exact faithful tensor realization; once the standard conjectures (SC) are proved, this follows inside the chain; the prize requires a proof of this entry as well as of SC. | [Section 83, Motives Ladder](https://yoonsulee.org/ref/sec-mot.html) |

Problems in the main chain: if you find a problem in a proof, a definition or the text of the main chain (not a statement in Open/), write to yoonlee9302@gmail.com with the file or section and a short description. Corrections to statements in Open/ are still made by pull request.
