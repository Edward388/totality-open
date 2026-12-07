<!-- Read-only copy of the open steps of the map PNP_MAP.md of the main chain, kept up to date by its publishing script. Do not edit: pull requests that change maps/ are closed. Work toward a step goes in Contrib/<your GitHub name>/ with a line `Target: maps/PNP.md, <step>`. -->

# P versus NP: open steps

Source: PNP_MAP.md of the main chain (open-steps block), updated automatically.

## P versus NP: open steps (copied read-only to the open repository as maps/PNP.md)

Machine models of the chain: the register machine (`found/Pnp20`, P_RM and NP_RM) and the Turing machine
(`found/Pnp12`–`Pnp13`); they give the same classes (`found/Pnp411`: P_RM = P_TM, NP_RM = NP_TM). Proved along the
way: Cook–Levin (`found/Pnp60`), search to decision (`found/Pnp86`), OWF ⇔ PRG ⇔ average Kt-hardness
(`found/Owf443`), one-way function ⇒ NP_RM ⊄ P_RM (`found/Owf447`), the deterministic and nondeterministic time
hierarchies of the register machine (`found/Pnp260`, `Pnp268`), resolution, cutting-planes and bounded-depth
Frege lower bounds (`found/Pnp101`, `Pnp131`, `Pnp175`), formula lower bounds up to Andreev's n^{2.5−o(1)}
(`found/Pnp227`), the switching lemma (`found/Pnp374`).

| Step | Statement | Status | Next lemma |
|------|-----------|--------|------------|
| O0 | some language in NP_RM is not in P_RM (`Open.PNP.O0`) | open | any of the steps below that closes it without the relativization, natural-proofs and algebrization barriers |
| O7 | average-case hardness of time-bounded description with bounded advice (`Open.PNP.O7`); ⇔ one-way functions (`found/Owf443`), ⇒ O0 | open | worst-case Kt hardness on the register machine (not known to follow from anything proved) |
| O1 | an NP language without polynomial-size formulas | open | Håstad's shrinkage exponent 2 (the chain has 1.5, `found/Pnp217`), then the KRW composition step |
| O6 | a Frege lower bound: an unsatisfiable family whose Frege refutations are superpolynomial (`OPEN_LEMMAS_PNP.O6_frege_lower`) | open | a candidate family other than the pigeonhole principle (which has polynomial Frege refutations) |
| AC0 | parity is not in AC0, from the switching lemma | in progress | iterate one layer of restriction over the depth (`found/Pnp412.layer`), composing the restrictions |
| W | Williams-style algorithmic method: a faster-than-2^n satisfiability algorithm for a circuit class ⇒ NEXP lower bound for it | auxiliary (relativizes) | the conditional framework: a fast satisfiability algorithm for a class gives a lower bound for it, on the register machine (time hierarchies `found/Pnp260`, `Pnp268` are proved) |
