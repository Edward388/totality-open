<!-- Read-only: the section 'Open steps (English, exported to the annex)' of the map PNP_MAP.md of the main chain, updated automatically. Pull requests that change maps/ are closed. Work toward a step goes in Contrib/<your GitHub name>/ with a line `Target: maps/PNP.md, <step>`. -->

# P versus NP: open steps

Machine models of the chain: the register machine (`found/Pnp20`, P_RM and NP_RM) and the Turing machine
(`found/Pnp12`–`Pnp13`); they give the same classes (`found/Pnp411`: P_RM = P_TM, NP_RM = NP_TM). Proved along the
way: Cook–Levin (`found/Pnp60`), search to decision (`found/Pnp86`), OWF ⇔ PRG ⇔ average Kt-hardness
(`found/Owf443`), one-way function ⇒ NP_RM ⊄ P_RM (`found/Owf447`), time hierarchies of the register machine
(`found/Pnp260`, `Pnp268`), resolution, cutting-planes and bounded-depth Frege lower bounds (`found/Pnp101`,
`Pnp131`, `Pnp175`), formula lower bounds up to Andreev's n^{2.5−o(1)} (`found/Pnp227`), the switching lemma
(`found/Pnp374`), the extended switching lemma for sequences of DNFs in counting form (`found/Pnp440`, `found/Pnp441`), parity is not in AC0 (`found/Pnp419`; exponent n^(1/(2d+2)), weaker than Hastad's), majority is not in AC0
(`found/Pnp421`, through the reduction `found/Pnp420`).

| Step | What it shows | Where it is blocked | Material needed | Modules |
|------|---------------|---------------------|-----------------|---------|
| O0 | some language in NP_RM is not in P_RM (`Open.PNP.O0`) | every known route meets relativization, natural proofs or algebrization | a method that avoids all three barriers | `found/Pnp20`, `found/Pnp411`, `found/Owf447` |
| O7 | average-case hardness of time-bounded description with bounded advice (`Open.PNP.O7`); equivalent to one-way functions, implies O0 | worst-case Kt hardness is itself of the strength of NP ⊄ P; counting arguments relativize | a non-black-box worst-case to average-case reduction on the register machine | `found/Owf343`, `found/Owf443`, `found/Owf447` |
| O1 | an NP language without polynomial-size formulas | the chain's shrinkage exponent is 1.5; exponent 2 (Håstad) is not proved here | shrinkage exponent 2, then a composition (KRW) step | `found/Pnp211`–`Pnp227` |
| O6 | a superpolynomial Frege lower bound for some unsatisfiable family | the pigeonhole family has polynomial Frege refutations, so a new family is needed | a candidate family and a lower-bound technique for unbounded depth | `found/Pnp132`, `found/Pnp168`, `found/Pnp173`, `found/Pnp175` |
| W | the algorithmic method: a fast satisfiability algorithm for a circuit class gives a lower bound against it (auxiliary: it relativizes) | the conditional framework on the register machine is not yet written; for AC0 #SAT (Impagliazzo–Matthews–Paturi) the switching algorithm's regions are built, partition the assignments and are counted (`found/Pnp444`–`Pnp454`), one level of the depth reduction holds on every region with renaming (`found/Pnp455`–`Pnp467`), the region sequences of the whole reduction are counted with a least-loaded fixed star set per level (`found/Pnp469`–`Pnp475`), counts split over the regions (`found/Pnp476`–`Pnp479`), and one level of counting is closed: the count of a depth-(t+2) circuit is a sum over regions of counts of depth-(t+1) circuits on the stars that carry the region constraints (`found/Pnp480`–`Pnp491`, level_count2), and the whole counting algorithm is correct over all levels (`found/Pnp492`–`Pnp495`, cnt_rec); the bound on the number of regions and circuit sizes per level, a fast depth-one or depth-two base and the running time remain | satisfiability algorithms beating 2^n (k-SAT branching is proved), the time hierarchies, the extended switching lemma (`found/Pnp440`–`Pnp443`) | `found/Pnp237`–`Pnp268`, `found/Pnp327`–`Pnp334`, `found/Pnp422`–`Pnp495` |
