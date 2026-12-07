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
nondegenerate (`lang/SCDef`).

| Step | Statement | Status | Blocked on | Material needed | Modules |
|------|-----------|--------|------------|-----------------|---------|
| ST-1 | the product variety X × X, its algebraic cycles and integrals | open | — (hodgef copied to work/stmt and checked) | bihomogeneous equations on a product of projective spaces | `stmt/hodgef/*` |
| ST-2 | pullbacks p_1*, p_2* and wedge products on X × X; powers of the hyperplane form | open | ST-1 | — | — |
| ST-3 | the Poincaré-dual form η_Z (existence predicate) and intersection numbers Z·W | open | ST-2 | — | — |
| ST-4 | B, C, D, I and the combined statement as Props; checklist; statement file in work/stmt | open | ST-3 | rational coefficients of cycles; a rational hyperplane class | — |
| S4b | graded commutativity of the simplicial cup product via cup-1: δ(u∪₁v) = (−1)^(p+q+1) u∪v + (−1)^(pq+p+q) v∪u + δu∪₁v + (−1)^p u∪₁δv | in progress | summing the face ranges over the pieces and pairing the end terms (b2b) | — | `lang/SimpCup1`, `SimpCup1F`, `SimpCup1S`, `SimpCup1E`, `SimpCup1D`, `SimpRev`, `SimpRevCob` |
| S4a | existence of a triangulation of a smooth projective variety (proof side) | open | window 2 | semialgebraic triangulation | — |
| S4d, S4e | Poincaré duality and Künneth for simplicial cohomology (proof side) | open | S4b | cap product, fundamental class (window 2: S4f) | lib_shared cohomology tools |
| S4g | hard Lefschetz (proof side; follows from B) | open | Hodge theory | — | — |
| S5 | B ⇒ C | open | ST-4 | the Lagrange projectors `lang/SCProj` applied to algebraic correspondences | `lang/SCProj` |
| S8–S11 | I ⇒ (hom = num), B for curves and abelian varieties, products | open | window 5 motives (Mot) | — | `lang/SCDef` |
