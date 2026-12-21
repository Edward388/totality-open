/-
  stmt/HodgeConjR4.lean — the Hodge conjecture (HodgeConjR4) as a fixed open statement, for every smooth projective
  complex variety; replaces stmt/HodgeConjR3.lean (HodgeConjR3).
  Why it replaces it: HodgeConjR3 integrates the forms of BasicForm2, whose coefficients are uniformly continuous only
  on the shells 1/R² ≤ |z|² ≤ R², over the simplices of a triangulation (IsTriang), which only asks every value σ(t)
  to be nonzero point by point (PtX). For the Riemann nets of these integrals to converge one needs a common shell
  for the whole simplex; obtaining it from pointwise positivity is a fan-theorem principle, not available without
  axioms, so in HodgeConjR3 the convergence clauses (NetCauchy) could fail for reasons that have nothing to do with
  Hodge theory. HodgeConjR4 asks the triangulations to stay uniformly away from 0 (IsTriangS, stmt/hodgef/TriangS),
  which classically follows from IsTriang (compactness), so the statement has the same classical meaning:
    (existence)  it is not the case that X has no such C¹ triangulation;
    (Hodge)      for every such triangulation T of X, every 0 ≤ m ≤ n and every rational Hodge cycle γ of degree 2m
                 on T (HodgeCycle3), there are algebraic subvarieties Zᵢ ⊂ X of dimension m (AlgCycle4: AlgCycle3 with a triangulation that also stays away from 0) with rational
                 coefficients qᵢ such that for every closed basic 2m-form ω the nets of ∫_γ ω and of the ∫_{Zᵢ} ω
                 converge and lim ∫_γ ω = Σ qᵢ lim ∫_{Zᵢ} ω (SameClassN of stmt/HodgeConjR3).
  With Zs = [] the conclusion says that every closed 2m-form has integral 0 over γ, which is false for a nonzero
  class; so the statement is not met by an empty list.
  Definitions only; HodgeConjR4 is left open. Lean 4 core plus stmt/HodgeConjR3, stmt/hodgef/TriangS.
  Area: Hodge
-/
import W2.stmt.HodgeConjR3
import W2.stmt.hodgef.TriangS

namespace Open.HodgeF
open LibRat Open.RQ

/-- Z is an algebraic cycle as in AlgCycle3 whose triangulation also stays uniformly away from 0. -/
def AlgCycle4 (N : Nat) (eqs : List CPoly) (m : Nat) (Z : ZData) : Prop :=
  AlgCycle3 N eqs m Z ∧ ∀ s, s ∈ Z.TZ.K → ShellOn (Z.TZ.sig s)

/-- HodgeConjR4: no smooth projective complex variety is without a triangulation staying away from 0, and for every
    such triangulation every rational Hodge class is a rational linear combination of classes of algebraic cycles,
    integrals as Riemann nets. -/
def HodgeConjR4 : Prop :=
  ∀ (N n : Nat) (eqs : List CPoly), SmoothProj N n eqs →
    ¬ ¬ (∃ T : Triang, IsTriangS N eqs T) ∧
    ∀ T : Triang, IsTriangS N eqs T → ∀ m, m ≤ n → ∀ γ : Chain, HodgeCycle3 N eqs T m γ →
      ∃ Zs : List (ZData × Q), (∀ z, z ∈ Zs → AlgCycle4 N eqs m z.1) ∧ SameClassN N eqs T m γ Zs

end Open.HodgeF

#print axioms Open.HodgeF.AlgCycle4
#print axioms Open.HodgeF.HodgeConjR4
