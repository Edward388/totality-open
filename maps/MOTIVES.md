<!-- Read-only: the section 'Open steps (English, exported to the annex)' of the map MOTIVES_MAP.md of the main chain, updated automatically. Pull requests that change maps/ are closed. Work toward a step goes in Contrib/<your GitHub name>/ with a line `Target: maps/MOTIVES.md, <step>`. -->

# Motives ladder: open steps

Material proved in the chain (`work/lang/Mot*`, no axioms): elimination in one and several variables and over P^1
(`Mot53`–`Mot84`), the weak and the full Hilbert Nullstellensatz (`Mot105`, `Mot106`), Weil cohomology data with
Poincaré and cycle-class axioms and hom ⇒ num in characteristic 0 (`Mot107`), smoothness by the Jacobian criterion and
codimension (`Mot108`, `Mot111`), the Künneth axiom in dimensions (`Mot109`), the Lefschetz operator and hard
Lefschetz consequences for Betti numbers (`Mot110`). The statements SC and MOT are written by another part of the
work (`Open/StandardConj.lean`, `Open/Motives.lean`, in progress); this map supplies material.

| Step | What it shows | Where it is blocked | Material needed | Modules |
|------|---------------|---------------------|-----------------|---------|
| SC-B | Lefschetz type: the inverse Λ of the Lefschetz operator is algebraic | no concrete Weil cohomology with its Lefschetz operator yet | the Lefschetz operator on Fermat hypersurfaces | `lang/Mot107`, `lang/Mot110` |
| SC-C | Künneth type: the Künneth projectors are algebraic | correspondences on X × X are not built | product varieties, Künneth components as correspondences | `lang/Mot109` |
| SC-D | homological = numerical equivalence | only hom ⇒ num is proved | num ⇒ hom for middle-dimensional cycles of Fermat hypersurfaces | `lang/Mot107` |
| SC-I | Hodge type: the intersection form on primitive algebraic classes is definite | no Hodge structure on the concrete cohomology yet | the Hodge index theorem for surfaces | `lang/Mot110` |
| MOT | pure numerical motives form a semisimple abelian category with a Betti realization | composition of correspondences is not built | intersection product on X × Y × Z, Karoubi completion | `lang/Mot107`–`Mot111` |
| NS' | I(V(J)) = √J, algebraic sets ↔ radical ideals | postponed (not needed by SC now) | radical membership from the Nullstellensatz | `lang/Mot106` |
