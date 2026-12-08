<!-- Read-only: the section 'Open steps (English, exported to the annex)' of the map SC_MAP.md of the main chain, updated automatically. Pull requests that change maps/ are closed. Work toward a step goes in Contrib/<your GitHub name>/ with a line `Target: maps/SC.md, <step>`. -->

# Standard conjectures: open steps

## Standard conjectures (window 1): open steps (copied read-only to the open repository as maps/SC.md)

The statement is written over C with Betti cohomology, in the existence form of window 2's HodgeConjR: classes are
compared through integrals of closed forms, and the triangulation and every integral used are asserted to exist
inside the statement. B: an algebraic correspondence inverts L^(n−i); C: the Künneth projectors are algebraic;
D: homological equivalence equals numerical equivalence; I: the intersection form is definite on primitive
algebraic classes. Hard Lefschetz, the existence of a triangulation, Poincaré duality and Künneth are proof steps,
not part of the statement. Proved linear-algebra cores: primitive decomposition (`lang/SCPrim`), the sl_2 relation
(`lang/SL2Comm`, `lang/SCLam`), the Künneth projectors as Lagrange polynomials (`lang/SCProj`), definite ⇒
nondegenerate (`lang/SCDef`), graded commutativity of the simplicial cup product up to a coboundary via Steenrod's cup-1 (`lang/SimpCup1C`, `lang/SimpCup1G`). Statement layers defined: X × X by Segre equations, pullbacks, wedge, hyperplane forms (`stmt/scf/Prod`); rational cycles, Poincaré-dual forms, intersection numbers, numerical and homological triviality (`stmt/scf/Cyc`); B, C, D, I (`stmt/scf/Conj`). The fixed statement is `Open.SCF.SC` (entry SC) (`stmt/Open/StandardConj`); the existence of a triangulation is in double-negation form, as in HodgeConjR2.

| Step | Statement | Status | Blocked on | Material needed | Modules |
|------|-----------|--------|------------|-----------------|---------|
| S4a | existence of a triangulation of a smooth projective variety (proof side) | open | window 2 | semialgebraic triangulation | — |
| S4d, S4e | Poincaré duality and Künneth for simplicial cohomology (proof side) | open | — | cap product, fundamental class (window 2: S4f) | lib_shared cohomology tools |
| S4g | hard Lefschetz (proof side; follows from B) | open | Hodge theory | — | — |
| S5 | B ⇒ C | open | — | the Lagrange projectors `lang/SCProj` applied to algebraic correspondences | `lang/SCProj` |
| S8–S11 | I ⇒ (hom = num), B for curves and abelian varieties, products | open | window 5 motives (Mot) | — | `lang/SCDef` |
