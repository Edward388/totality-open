<!-- Read-only copy of the open steps of the map MOTIVES_MAP.md of the main chain, kept up to date by its publishing script. Do not edit: pull requests that change maps/ are closed. Work toward a step goes in Contrib/<your GitHub name>/ with a line `Target: maps/MOTIVES.md, <step>`. -->

# Motives ladder: open steps

Source: MOTIVES_MAP.md of the main chain (open-steps block), updated automatically.

## Motives ladder: open steps (copied read-only to the open repository as maps/MOTIVES.md)

Material proved in the chain (`work/lang/Mot*`, no axioms): one- and several-variable elimination and the projective
elimination over P^1 (`Mot53`–`Mot84`), the weak and the full Hilbert Nullstellensatz (`Mot105`, `Mot106`), Weil
cohomology data with Poincaré and cycle-class axioms and hom ⇒ num in characteristic 0 (`Mot107`), smoothness by the
Jacobian criterion and codimension (`Mot108`, `Mot111`), the Künneth axiom in dimensions (`Mot109`), the Lefschetz
operator and hard Lefschetz consequences for Betti numbers (`Mot110`). The statements SC and MOT themselves are
written by another part of the work (`Open/StandardConj.lean`, `Open/Motives.lean`, in progress).

| Step | Statement | Status | Next lemma |
|------|-----------|--------|------------|
| SC-B | Lefschetz type: the inverse Λ of the Lefschetz operator is algebraic | open | the Lefschetz operator on a concrete Weil cohomology (Fermat hypersurfaces first) |
| SC-C | Künneth type: the Künneth projectors are algebraic | open | Künneth components as correspondences on X × X |
| SC-D | homological equivalence = numerical equivalence | open (hom ⇒ num proved, `Mot107`) | numerical ⇒ homological for middle-dimensional cycles of Fermat hypersurfaces |
| SC-I | Hodge type: the intersection form on primitive algebraic classes is definite | open | the Hodge index on a surface |
| MOT | the category of pure numerical motives is semisimple abelian with a Betti realization | open | correspondences with composition (intersection product on X × Y × Z) |
| Nullstellensatz' | I(V(J)) = √J and the correspondence between algebraic sets and radical ideals | open (postponed) | from `Mot106.hilbert_null` |
