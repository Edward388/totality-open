<!-- Read-only: the section 'Open steps (English, exported to the annex)' of the map HODGE_MAP.md of the main chain, updated automatically. Pull requests that change maps/ are closed. Work toward a step goes in Contrib/<your GitHub name>/ with a line `Target: maps/HODGE.md, <step>`. -->

# Hodge: open steps

Objects of the chain: Fermat varieties through Hodge characters and the algebraicity predicate `hodge/AlgStd` (pairs,
Hasse–Davenport standard cycles, the Aoki element xi_12; closed under sums, permutations, cancellation, Galois twist
and lifting), and the fixed statements `stmt/Hodge` (G758, G510b, G479c), `stmt/HodgeQ` (G479cQ) and
`stmt/HodgeConjR2` (HodgeConjR2, the general conjecture on smooth projective varieties with C^1 triangulations
and integrals of closed basic forms; replaces `stmt/HodgeConjR`). Proved along the way (no axioms): G758 and G510b
(`hodge/G758Proof`), G479cQ, the lattice of balanced characters of length at most 6 for many m (`hodge/AlgLat*`),
per-prime nonvanishing certificates of B_{1,chi} for p < 10000 (`hodge/B1ModL*`), the empty-variety case and the case N = 0 of
the triangulation step (`hodge/TriangNil`, `hodge/TriangPt0`), and HC-T1o: plain existence of triangulations
implies WLPO over the chain's complex numbers, the reason for the not-not form (`hodge/TriangWLPO`).

| Step | What it shows | Where it is blocked | Material needed | Modules |
|------|---------------|---------------------|-----------------|---------|
| HodgeConjR2 | for every smooth projective X: not-not a C^1 triangulation exists, and every rational Hodge cycle has the same periods as a rational combination of algebraic cycles (`Open.Hodge.HodgeConjR2`) | the general conjecture; the existence parts HC-T1 and HC-T3 come first | HC-T1, HC-T2, HC-T3, HC-R2a, then the conjecture itself | `stmt/HodgeConjR2`, `stmt/hodgef/` |
| HC-T1 | not-not existence of a C^1 triangulation of every smooth projective X (TriangNN; the plain existence implies WLPO) | the case N = 0 is proved (`hodge/TriangPt0.triang_nn0`); open: P^1 (explicit C^1 triangulation of the Riemann sphere by the octahedron: the complex `hodge/P1Oct`, the maps `hodge/P1OctMap` their values in P^1 `hodge/P1OctPt`, the face clause `hodge/P1OctFace` and the exact linear bump `hodge/P1OctBump` are proved; open: IsSmooth (the bounds `hodge/QAbs`, `hodge/P1OctBox` are proved; the h^2 remainders `hodge/P1OctRem` are proved; the C^1 clause `hodge/P1OctC1` and the simplex bound `hodge/SimpConv` under check; then uniform continuity of map and derivative), onto and uniform injectivity), P^N and smooth subvarieties | an explicit triangulation of P^1 with C^1 simplex maps and the angle and closeness clauses, then local graphs and subdivision | `hodge/TriangNil`, `hodge/TriangPt0`, `stmt/hodgef/Triang` |
| HC-T2 | independence of the triangulation: Hodge cycles and same-class conditions transfer between two triangulations | not yet written | de Rham route (periods of closed basic forms) or a common subdivision | `stmt/hodgef/` |
| HC-T3 | the integral of a continuous basic 2m-form over a smooth simplex exists (Riemann sums are Cauchy) | not yet written | uniform continuity on the simplex and a refinement comparison of Riemann sums | `stmt/hodgef/` |
| HC-R2a | a nonzero closed basic form exists (the Fubini–Study power omega^m), so the empty cycle list cannot prove the statement for free | not yet written | the Fubini–Study form as a BasicForm2 and its closedness | `stmt/hodgef/` |
| G479c | every listed orbit representative for m = 140, 144 is in AlgStd (`Open.Hodge.G479c`) | 16 representatives for m = 144 lie in the class of [72] (only twice them is generated); one representative for m = 140 lies in no known class | one algebraic element in the class of [72] for m = 144, and a new generator for the class of m = 140 #3 | `stmt/Hodge`, `hodge/G479cCert140`, `hodge/G479cCert144` |
| G758a | every balanced Hodge character of length at most 6 is in AlgStd, for every m | done for many m by lattice certificates; m = 30, 40, 42 are in Kamiak checks; no argument for all m | a reduction of the general m to finitely many shapes (weight method of `hodge/Xi44Bal6`) plus finite rfl checks | `hodge/AlgLat*`, `hodge/AlgStd`, `hodge/Xi12`, `hodge/Xi44Bal6` |
| G529b-d2 | B_{1,chi} ≠ 0 for every odd character chi of every prime conductor p | certificates stop at a finite range of p | nonvanishing of L(1, chi) in the chain, or the Maillet determinant as ± relative class number times a power of p | `hodge/B1ModL*`, `hodge/MailletNeg` |
| R1, R2, R4 | Fermat: every Hodge character is spanned by characters of explicit cycles (R1); absolute Hodge for all X and the variational conjecture (R2); an abelian sixfold of Weil type with discriminant ≠ -1 (R4) | open in general | new cycles at the exceptional characters; for R2 a new method | `open/OPEN_LEMMAS_HODGE` |
