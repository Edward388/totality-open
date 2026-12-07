# Open problems of the chain

New here? [GETTING_STARTED.md](GETTING_STARTED.md) walks through a first pull request on a practice file in a few minutes.

Each entry with a statement file is a Lean `Prop` in `Open/`. A contribution proves it as a theorem in
`Contrib/` (see `CONTRIBUTING.md`). We accept both constructive and classical proofs: a proof may use Lean's three standard axioms (propext, Classical.choice, Quot.sound), as Mathlib does, and a proof with zero axioms is recorded as a constructive result. Where each classical principle is derived in the chain: [AXIOM_SOURCES.md](AXIOM_SOURCES.md). The definitions and tools the statements use are read-only copies of
the main chain (`found/`, `lib/`, `FTAChain.lean`; `W1/`, `W2/`, `W3/` for the statements of the other parts of the chain). Links point to the sections of the main text at
https://yoonsulee.org (page names follow the current build of the text).

## Entries with a Lean statement (pull requests accepted)

| Id | Status | Area | Statement | One line | Main text |
|----|--------|------|-----------|----------|-----------|
| O0 | statement ready | P vs NP | `Open.PNP.O0` (or the other answer `Open.PNP.O0eq`) | Some language in NP_RM is not in P_RM, for the register machines of the chain (`found/Pnp20`, `found/Owf4`). | [Section 82, P versus NP](https://yoonsulee.org/v1se82.html) |
| O7 | statement ready | P vs NP | `Open.PNP.O7` | Average-case hardness of the time-bounded description threshold with bounded advice (`found/Owf343.KtAvgHardB`) for some decoder. In the chain it is equivalent to one-way functions and to pseudorandom generators (`found/Owf443`) and implies O0 (`found/Owf447`). | [Section 82, P versus NP](https://yoonsulee.org/v1se82.html) |
| Example | statement ready | P vs NP | `Open.PNP.Example` | Already proved in the chain (`found/Pnp86.s2drm`); it shows the submission format. | [Section 82](https://yoonsulee.org/v1se82.html) |
| HodgeConj | statement under revision — a corrected version (HodgeConjR) replaces it | Hodge | `Open.HodgeF.HodgeConj` | The Hodge conjecture: on every smooth projective complex variety, every rational Hodge class is a rational linear combination of classes of algebraic cycles. | [Section 81, Hodge](https://yoonsulee.org/v1se81.html) |
| G758 | statement ready | Hodge | `Open.Hodge.G758` | The length-5 seed at m = 72 is algebraic (in AlgStd). | [Section 81, Hodge](https://yoonsulee.org/v1se81.html) |
| G510b | statement ready | Hodge | `Open.Hodge.G510b` | The remaining length-5 seeds at m = 48 and m = 72 are algebraic. | [Section 81, Hodge](https://yoonsulee.org/v1se81.html) |
| G479c | statement ready | Hodge | `Open.Hodge.G479c` | Every unreached length-6 orbit at m = 140 and m = 144 is algebraic. | [Section 81, Hodge](https://yoonsulee.org/v1se81.html) |
| G479cQ | statement ready | Hodge | `Open.Hodge.G479cQ` | Every unreached length-6 orbit at m = 140 and m = 144 is rationally algebraic. | [Section 81, Hodge](https://yoonsulee.org/v1se81.html) |
| HodgeConjR | statement ready | Hodge | `Open.HodgeF.HodgeConjR` | Every smooth projective complex variety has a triangulation, and for every triangulation every rational Hodge class is a rational linear combination of classes of algebraic cycles, with all the integrals that compare them existing. | [Section 81, Hodge](https://yoonsulee.org/v1se81.html) |
| NSFull | statement ready | Navier–Stokes | `Open.NS.NSFull` | Clay form (B), period 2π, ν = 1: every smooth real divergence-free datum on the three-dimensional torus has a global smooth solution of the Navier–Stokes equations. | [Section 79, Navier–Stokes](https://yoonsulee.org/v1se79.html) |
| G795 | statement ready | Navier–Stokes | `Open.NS.G795` | Truncation- and step-uniform enstrophy bound for the concrete Galerkin scheme. | [Section 79, Navier–Stokes](https://yoonsulee.org/v1se79.html) |
| G795cn | statement under revision — a corrected version (G795cnR) replaces it | Navier–Stokes | `Open.NS.G795cn` | Truncation- and step-uniform enstrophy bound for every Crank–Nicolson run. | [Section 79, Navier–Stokes](https://yoonsulee.org/v1se79.html) |
| G795cnR | statement ready | Navier–Stokes | `Open.NS.G795cnR` | Approximate CN runs exist, and every one has a truncation- and step-uniform enstrophy bound. | [Section 79, Navier–Stokes](https://yoonsulee.org/v1se79.html) |
| T39full | statement under revision — a corrected version (T39fullR) replaces it | BSD | `Open.BSDF.T39full` | The Birch and Swinnerton-Dyer conjecture with the leading-coefficient formula: for every elliptic curve E over ℚ: L(E, s) is entire, ord_{s=1} L(E, s) = r = rank E(ℚ), Ш(E/ℚ) is finite, and L^{(r)}(E, 1)/r! = Ω_E · Reg(E) · #Ш(E/ℚ) · Π_p c_p / #E(ℚ)_tors². | [Section 80, Birch–Swinnerton-Dyer](https://yoonsulee.org/v1se80.html) |
| T39fullOrd | statement under revision — a corrected version (T39fullOrdR) replaces it | BSD | `Open.BSDF.T39fullOrd` | L(E, s) is entire and ord_{s=1} L(E, s) = rank E(ℚ), for every elliptic curve E over ℚ. | [Section 80, Birch–Swinnerton-Dyer](https://yoonsulee.org/v1se80.html) |
| T39a | statement ready | BSD | `Open.BSD.T39a` | Tunnell's criterion: a rational point with y ≠ 0 forces A = 2B. | [Section 80, Birch–Swinnerton-Dyer](https://yoonsulee.org/v1se80.html) |
| T39b | statement ready | BSD | `Open.BSD.T39b` | The converse, the BSD direction for E_n: A = 2B gives a rational point with y ≠ 0. | [Section 80, Birch–Swinnerton-Dyer](https://yoonsulee.org/v1se80.html) |
| T39 | statement ready | BSD | `Open.BSD.T39` | N squarefree is congruent (E_n has a point with y ≠ 0) exactly when A = 2B. | [Section 80, Birch–Swinnerton-Dyer](https://yoonsulee.org/v1se80.html) |
| T39fullOrdR | statement ready | BSD | `Open.BSDF.T39fullOrdR` | Every elliptic curve over ℚ has a minimal model E′, L(E′, s) is entire and ord_{s=1} L(E′, s) = rank E′(ℚ). | [Section 80, Birch–Swinnerton-Dyer](https://yoonsulee.org/v1se80.html) |
| T39fullR | statement ready | BSD | `Open.BSDF.T39fullR` | The Birch and Swinnerton-Dyer conjecture with the leading-coefficient formula, for a minimal model E′ of every elliptic curve E over ℚ, with #Ш ≥ 1. | [Section 80, Birch–Swinnerton-Dyer](https://yoonsulee.org/v1se80.html) |
| T45 | statement ready | Yang–Mills | `Open.YangMills.T45` | Four-dimensional SU(2) Yang–Mills: along couplings beta_k → ∞ (lattice spacing 2^(-k), physical box side 2^(m_k + 1) with m_k ≥ k), the lattice Wilson theory has a continuum limit S of the renormalised action-density field which satisfies the Osterwalder–Schrader axioms, is non-trivial, and has a mass gap. | [Section 90, Yang–Mills](https://yoonsulee.org/v2se2.html) |
| T21 | statement ready | Langlands | `Open.Langlands.T21` | At every prime π of prime norm in O_d (d = 1, 2, 7, 11) the relation matrix of Γ₀(π) loses rank only along the cuspidal and Eisenstein directions. | [Section 92, the determinant condition](https://yoonsulee.org/v15se1.html) |
| G4b2 | statement ready | Langlands | `Open.Langlands.G4b2` | For every n ≥ 1 the n-th coefficient of η(z)²η(11z)² equals the n-th L-series coefficient of 11a. | [Section 92, the determinant condition](https://yoonsulee.org/v15se1.html) |

## Entries whose Lean statement is in progress

The objects these problems speak about (number fields, adeles, automorphic representations, l-adic Galois representations, Weil cohomology theories, motives) are
being defined inside the chain (Lean 4 core, no axioms). Each entry gets a fixed statement file in `Open/`
on the concrete definitions of the chain; until then pull requests for it cannot be checked.

| Id | Status | Area | One line | Main text |
|----|--------|------|----------|-----------|
| LGL | statement in progress — pull requests cannot be checked yet (prize) | Langlands | General reciprocity: for every number field F and every n, regular algebraic cuspidal automorphic representations of GL_n over F correspond to irreducible geometric l-adic Galois representations of F, with matching Frobenius and Satake polynomials at almost all places. The definitions (number fields, adeles, automorphic forms, absolute Galois groups, l-adic representations) are being built in the chain. | [Section 78, General Reciprocity](https://yoonsulee.org/v1se78.html) |
| SC | statement in progress — pull requests cannot be checked yet (prize) | Motives | Grothendieck's standard conjectures over ℂ for the classical (Betti) Weil cohomology: Lefschetz type (B), Künneth type (C), Hodge type (I), and homological = numerical equivalence (D); positive characteristic (ℓ-adic) is out of scope. | [Section 746.15, Motives over Z](https://yoonsulee.org/v15se655.html#x656-19332000746.15) |
| MOT | statement in progress — pull requests cannot be checked yet (covered by the SC prize) | Motives | The category of pure motives: for every field, a semisimple abelian rigid tensor category of motives with morphisms the numerical correspondences, through which every Weil cohomology factors by an exact faithful tensor realization; once the standard conjectures (SC) are proved, this follows inside the chain. | [Section 746.15, Motives over Z](https://yoonsulee.org/v15se655.html#x656-19332000746.15) |
| G4(b2) | statement in progress — pull requests cannot be checked yet | Langlands | Modularity of 11a for every n: the eta product eta(z)^2 eta(11z)^2 has the L-series coefficients of y^2 + y = x^3 - x^2 (the congruence a(n) = sigma(n) = b(n) mod 5 for 11 not dividing n is proved, `lang/G4Cong11`). | [Section 78.224, the L-series of 11a modulo 5](https://yoonsulee.org/v1se78.html#x80-127200078.224) |

Problems in the main chain: if you find a problem in a proof, a definition or the text of the main chain (not a statement in Open/), write to yoonlee9302@gmail.com with the file or section and a short description. Corrections to statements in Open/ are still made by pull request.
