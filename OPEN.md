# Open problems of the chain

Each entry with a statement file is a Lean `Prop` in `Open/`. A contribution proves it as a theorem in
`Contrib/` (see `CONTRIBUTING.md`). The definitions and tools the statements use are read-only copies of
the main chain (`found/`, `lib/`, `FTAChain.lean`). Links point to the sections of the main text at
https://yoonsulee.org (page names follow the current build of the text).

## Entries with a Lean statement (pull requests accepted)

| Id | Status | Area | Statement | One line | Main text |
|----|--------|------|-----------|----------|-----------|
| O0 | statement ready | P vs NP | `Open.PNP.O0` (or the other answer `Open.PNP.O0eq`) | Some language in NP_RM is not in P_RM, for the register machines of the chain (`found/Pnp20`, `found/Owf4`). | [Section 82, P versus NP](https://yoonsulee.org/v1se82.html) |
| O7 | statement ready | P vs NP | `Open.PNP.O7` | Average-case hardness of the time-bounded description threshold with bounded advice (`found/Owf343.KtAvgHardB`) for some decoder. In the chain it is equivalent to one-way functions and to pseudorandom generators (`found/Owf443`) and implies O0 (`found/Owf447`). | [Section 82, P versus NP](https://yoonsulee.org/v1se82.html) |
| Example | statement ready | P vs NP | `Open.PNP.Example` | Already proved in the chain (`found/Pnp86.s2drm`); it shows the submission format. | [Section 82](https://yoonsulee.org/v1se82.html) |

## Entries whose Lean statement is in progress

The objects these problems speak about (algebraic cycles, Navier--Stokes solutions, modular forms, continuum Yang--Mills measures, L-functions of elliptic curves) are
being defined inside the chain (Lean 4 core, no axioms). Each entry gets a fixed statement file in `Open/`
on the concrete definitions of the chain; until then pull requests for it cannot be checked.

| Id | Status | Area | One line | Main text |
|----|--------|------|----------|-----------|
| LGL | statement in progress — pull requests cannot be checked yet (prize) | Langlands | General reciprocity: for every number field F and every n, regular algebraic cuspidal automorphic representations of GL_n over F correspond to irreducible geometric l-adic Galois representations of F, with matching Frobenius and Satake polynomials at almost all places. The definitions (number fields, adeles, automorphic forms, absolute Galois groups, l-adic representations) are being built in the chain. | [Langlands](https://yoonsulee.org) |
| SC | statement in progress — pull requests cannot be checked yet (prize) | Motives | Grothendieck's standard conjectures for every field, every smooth projective variety and every Weil cohomology: Lefschetz type (B), Kuenneth type (C), Hodge type (I), and homological = numerical equivalence (D); the statement names the four forms it contains. | [Langlands](https://yoonsulee.org) |
| MOT | statement in progress — pull requests cannot be checked yet | Motives | The category of pure motives: for every field, a semisimple abelian rigid tensor category of motives with morphisms the numerical correspondences, through which every Weil cohomology factors by an exact faithful tensor realization; once the standard conjectures (SC) are proved, this follows inside the chain. | [Langlands](https://yoonsulee.org) |
| T45 | statement in progress — pull requests cannot be checked yet | Yang--Mills | Four-dimensional SU(2) Yang--Mills: the continuum limit of the lattice Wilson theory exists as a four-dimensional theory satisfying the Osterwalder--Schrader axioms, and that theory has a mass gap Delta > 0. | [Section 90, Yang--Mills](https://yoonsulee.org/v2se2.html) |
| T39 | statement in progress — pull requests cannot be checked yet | BSD | For every elliptic curve E over Q, ord_{s=1} L(E,s) = rank E(Q), with the leading-coefficient formula; open parts: for analytic rank r >= 2, rank E(Q) >= r and the finiteness of Sha (R2-gap, R2-gap'), and the p-part of the leading-coefficient formula at every prime p for analytic rank <= 1 (R1-gap). | [Section 80, Birch--Swinnerton-Dyer](https://yoonsulee.org/v1se80.html) |
| G758 | statement in progress — pull requests cannot be checked yet | Hodge | Algebraicity of the length-5 Hodge character seed [2,10,50,54,64] at m = 72 (= 2 * [1,5,25,27,32] at m = 36); the seed is irreducible (`AvgIndec.seed72`) and has no affine family of degree D <= 24. It waits on G758a, the algebraicity of Hodge characters of length <= 6 proved inside the chain. | [Section 81, Hodge](https://yoonsulee.org/v1se81.html) |
| G479c | statement in progress — pull requests cannot be checked yet | Hodge | Families (decompositions) for the remaining sporadic Hodge character orbits of Fermat varieties: 5 orbits at m = 140 and 47 orbits at m = 144 (each orbit is irreducible; affine families of small degree were searched without success). | [Section 81, Hodge](https://yoonsulee.org/v1se81.html) |
| G510b | statement in progress — pull requests cannot be checked yet | Hodge | The remaining irreducible length-5 seeds at m = 48 and m = 72 (the m = 72 seed is [2,10,50,54,64]): no relation of size <= 6, no twisted family; a new family is needed. | [Section 81, Hodge](https://yoonsulee.org/v1se81.html) |
| G795 | statement in progress — pull requests cannot be checked yet | Navier--Stokes | Closeness on [0, T*] between the Crank--Nicolson scheme and the solution, uniformly in the step and the truncation (the blocker of the convergence chain after eventual regularity; equivalent to a truncation-uniform enstrophy bound through the bad steps). | [Section 79, Navier--Stokes](https://yoonsulee.org/v1se79.html) |
| T21 | statement in progress — pull requests cannot be checked yet | Langlands | The determinant condition det d != 0 for l0 = 1, stated as the determinant of the H^1--H^2 pairing of the Bianchi groups; Smith-form certificates for H_1 and the Hecke action on H^2 are proved, the link to the statement "det d != 0" is open. | [Section 92, the determinant condition](https://yoonsulee.org/v15se1.html) |
| G4(b2) | statement in progress — pull requests cannot be checked yet | Langlands | Modularity of 11a for every n: the eta product eta(z)^2 eta(11z)^2 has the L-series coefficients of y^2 + y = x^3 - x^2 (the congruence a(n) = sigma(n) = b(n) mod 5 for 11 not dividing n is proved, `lang/G4Cong11`). | [Section 78.224, the L-series of 11a modulo 5](https://yoonsulee.org/v1se78.html#x80-127200078.224) |
