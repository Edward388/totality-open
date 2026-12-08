<!-- Read-only: the section 'Open steps (English, exported to the annex)' of the map BSD_MAP.md of the main chain, updated automatically. Pull requests that change maps/ are closed. Work toward a step goes in Contrib/<your GitHub name>/ with a line `Target: maps/BSD.md, <step>`. -->

# Birch–Swinnerton-Dyer: open steps

Objects of the chain: the congruent number curves E_n : y^2 = x^3 - n^2 x with Tunnell's counts (`bsd/Tunnell`) and
the fixed statements `stmt/T39` (T39a: a point with y ≠ 0 forces A = 2B; T39b: the converse) and `stmt/T39FullR`
(T39fullR and T39fullOrdR, the full conjecture for every E/Q on the concrete definitions of `stmt/bsdf/`; replaces
`stmt/T39Full`). Proved along the way (no axioms): rank 3 for n = 42486 at point level (`bsd/Rank3Lower`,
`bsd/Rank3Final`), certified rank-2 lower bounds for thousands of n (`bsd/Rank2Heeg*`, `bsd/Rank2Big*`), no point
with y ≠ 0 on E_1 (`bsd/Sel1`, `bsd/Sel1Cop`, `bsd/BoxN`, `bsd/NoPoint3`), a minimal model for y^2 = x^3 - x
(`bsd/MinE1`), the reduction of any point to lowest terms (`bsd/PtReduce`) and with it the case n = 1 of T39, both
directions (`bsd/T39n1`), and a number field in the sense of the chain: t^2 - 2 is irreducible over Q, `NF g2`
(T39F-E3, `annex/Contrib/Edward388/T39FE3`, imported from annex PR #20, Yoonsu Lee).

| Step | What it shows | Where it is blocked | Material needed | Modules | Contributions |
|------|---------------|---------------------|-----------------|--------- |---|
| T39fullR | for every E/Q with nonzero discriminant: a minimal model exists, L(E, s) is entire, ord_{s=1} L = rank, Sha is finite and the leading coefficient equals Omega · Reg · #Sha · prod c_p / #tors^2 (`Open.BSD.T39fullR`, rank part `T39fullOrdR`) | the chain has no modularity, so no analytic continuation of L(E, s) to s = 1 | modularity of E/Q (or another continuation), Gross–Zagier and Kolyvagin type bounds, the p-parts of the formula | `stmt/T39FullR`, `stmt/bsdf/` |  |
| T39 | for every squarefree n ≥ 1: n is congruent exactly when A = 2B (`Open.BSD.T39`) | T39a needs the rank part of the conjecture for E_n; T39b needs points from the analytic side | the rank part for E_n, or a descent argument that reaches every n | `stmt/T39`, `bsd/Tunnell` |  |
| G906a4-3d2f-5c | E_2 has no rational point with y ≠ 0 (case n = 2 of T39, both directions) | mod 8 obstruction (`Sel2Mod8`), coprime splitting (`Sel2Cop`), case A, u odd (`Sel2.caseA2`) and case B2, u = 4c (`Sel2B.caseB2`) are proved; under check: case B1 (`Sel2C`), the box allU 2 40 1619 in nine rfl chunks (`Box2C0`-`Box2C8`), the assembly `Sel2D` and the cell `T39n2` | the case analysis mod 8 and a split box check | `bsd/Sel2Mod8`, `bsd/Sel2Cop`, `bsd/Sel2`, `bsd/BoxN`, `bsd/NoPoint3` |  |
| T39F-E1 | the curve itself is a torsor that is locally trivial, so the Sha count in T39fullR is not forced to 0 | split: E1a local points (the point O = [0 : 1 : 0] mod every p^k and over R), E1b a point over a number field (O over Q(sqrt 2), with `NF g2`), E1c the addition law as a cover of biquadratic tuples on E x E, E1d the action laws (O acts trivially, associativity), E1e simple transitivity | E1c: no cover of the addition law over every K in the chain | the addition law as a finite set of bihomogeneous tuples (two tuples of bidegree (2, 2) suffice) and its agreement with AddRelK over every NF g | `stmt/bsdf/Sha`, `annex/Contrib/Edward388/T39FE3` |  |
| T39F-E4 | every E/Q with nonzero discriminant is isomorphic over Z to a minimal model | only y^2 = x^3 - x is done | a reduction of the discriminant valuation at each prime (Tate's algorithm in the chain) | `bsd/MinE1`, `stmt/bsdf/Curve` |  |
| G854c | a second independent point for the remaining 474 n of root number +1 where only one generator is known | searches on the 2-isogenous curves at effort 4 find no second point | a 4-cover search (two quadrics from a 2-cover quartic) with point search on Kamiak; points then checked in Lean | `bsd/Rank2Heeg*`, `bsd/Rank2Big*` |  |
| R1-gap, R2-gap, P3' | the formula at every p for rank at most 1 (R1); analytic rank r ≥ 2 implies rank ≥ r and Sha finite (R2); the Hasse bound for every p (P3') | R1 and R2 are open in general; P3' is classical but not yet in the chain | for P3': a hand proof of the Hasse bound over F_p | `open/OPEN_LEMMAS_BSD` |  |

Contributions to steps not in the tables above:

- T39F-E3: [Yoonsu Lee](https://github.com/Edward388): [T39FE3.lean](../Contrib/Edward388/T39FE3.lean)
