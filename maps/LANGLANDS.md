<!-- Read-only: the section 'Open steps (English, exported to the annex)' of the map LANGLANDS_MAP.md of the main chain, updated automatically. Pull requests that change maps/ are closed. Work toward a step goes in Contrib/<your GitHub name>/ with a line `Target: maps/LANGLANDS.md, <step>`. -->

# Langlands: open steps

## Langlands (window 1): open steps (copied read-only to the open repository as maps/LANGLANDS.md)

The statement under construction is LGL: regular algebraic cuspidal automorphic representations of GL_n over a number
field F correspond to geometric irreducible ℓ-adic Galois representations, with matching Hecke and Frobenius data.
Built so far: number fields and places (`lang/NumField`, `lang/GalFin`), adeles and levels K(N) (`lang/AdeleQ`,
`lang/LevelK`), cusp forms (`lang/Cusp`, `lang/AutForm`, `lang/CuspForm`), regular algebraic and Hecke eigen
conditions over Q (`lang/RegAlg`, `lang/HeckeGLn`), Galois representations with coefficients Z_ℓ[y]/(h)
(`lang/GalRepW`), the automorphic-to-Galois direction as a definition (`lang/LGLAut`, `lang/LGLGeo`). Proved cases: GL_1
over Q with the cyclotomic character and the quadratic characters (`lang/CycPkMatch`, `lang/GL1Qd`, `lang/GL1Triv`).

| Step | Statement | Status | Blocked on | Material needed | Modules |
|------|-----------|--------|------------|-----------------|---------|
| P2d-0 (TowerExists) | an algebraic closure of Q_ℓ exists as a tower of finite Galois layers (needed so that LGL is not vacuous) | in progress | T4 primitive element: GcdBeta/PrimBeta need a field with a decidable zero test, which ℓ-adic layers lack; number-field model started (RatFieldT: Q and Q[y]/(h) as fields; AdjRoot: adjoining a root); next: factorisation over number fields to build splitting fields — Kronecker over Z deciding NumField.IrrQ (K1 divisor lists: KronDivs; K2 Newton interpolation: KronInterp; K3 uniqueness: KronZero; K4 nodes: KronNodes; K5 candidates: KronEval, KronSDivs, KronCand, K5d interpolant uniqueness: KronUniq; K6 decision: K6a cast Z -> Q and integrality test: KronCast; K6b division by a monic candidate: KronMap, KronRemQ, KronDivZ; K6c search: KronNodes2, KronTrunc, KronSearch and KronComplete (in check); K6d IrrQ decision: KronQuot, KronIrr (in check)), then Trager norms; then the minimal polynomial of γ = α + cβ (the field step is proved: GcdBeta, PrimBeta); T5 Krasner; T6 assembly | separability of minimal polynomials; root counting in a field; Krasner's lemma | `lang/HenselLevel0`, `HenselCompat`, `NewtonSplit`, `ScaleY`, `RootScale`, `VertexLift`, `FactorRoot`, `AvoidPick`, `PrimC`, `GcdRoot`, `LinCoprime`, `DvdStrip`, `PolyTop`, `LinDiv`, `GcdLinT`, `GcdMap`, `GcdBeta`, `CompMap`, `PrimBeta`, `RatFieldT`, `AdjRoot`, `KronDivs`, `KronZero`, `KronInterp`, `KronNodes`, `KronEval`, `KronSDivs`, `KronCand`, `KronUniq`, `KronCast`, `KronMap`, `KronNodes2`, `KronTrunc`, `KronRemQ`, `KronDivZ`, `KronQuot` |
| T3 (rest) | Newton polygon factorisation for non-integral slopes; placing the roots into the tower levels | open | ramified extensions of slope r/e | Eisenstein extensions Q_ℓ(ℓ^(1/e)) as tower layers | `lang/ScaleY`, `lang/RootScale` |
| P2d (de Rham) | ρ restricted to the decomposition group at ℓ is de Rham with Hodge–Tate weights λ_i + n − i | open | Fontaine's B_dR: Witt vectors W(R) as a ring, θ, completion | Witt ring laws; integrality of Witt polynomials | `lang/AlgClos`, `lang/Tilt`, `lang/WittPoly` |
| P2e | assembly of the LGL statement (both directions, injectivity) and upload to the annex | open | P2d-0 and P2d | the checklist in this map (vacuity, trivial instances, weak definitions, decidability, comparison with the standard statement) | `lang/LGLGeo` |
| L4f' | regular algebraic and Hecke eigen conditions over a general number field F | open | parameters at each real place, representatives of prime ideals | — | `lang/RegAlg`, `lang/HeckeGLn` |
| P1i | the n = 1 case of LGLAut as a theorem (Hecke characters of level N) | open | strong approximation A^× = Q^× R_{>0} Ẑ^× in the chain's adeles | class number one of Q in adelic form | `lang/GL1Qd`, `lang/GL1Triv`, `lang/CycPkMatch` |
| P2' | weight 1 dihedral S_3 case: splitting field of x³ − x − 1 and η(z)η(23z) | open | class field of Q(√−23) | the degree-6 field as a number field, its automorphisms, theta series coefficients | — |
| P2 (CM, 11a) | the GL_2 cases from CM theta series and the modularity of 11a in LGL form | open | G4(b2): modular form base (q-expansions, Γ0(N) action, Sturm bound) | T51 tools | `lang/CMModular`, `lang/HasseCM` |
| P3 | unramified local functoriality (GL_n, Sym², Sym^n) in the t_{v,i} form of LGL | open | translation between the local files and the LGL Hecke data | — | `lang/GLnLocal`, `lang/Sym2Local`, `lang/SymNLocal` |
| T21 | the Bianchi statement det d ≠ 0 | open | bridge from Smith-form certificates of H_1 to the H¹–H² pairing; remaining certificates | the determinant induction tool for general n | `lang/BianchiK*` |
