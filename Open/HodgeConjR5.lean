/-
  stmt/HodgeConjR5.lean — the Hodge conjecture (HodgeConjR5) as a fixed open statement, for every smooth projective
  complex variety; replaces stmt/HodgeConjR4.lean (HodgeConjR4).
  Why it replaces it: in HodgeConjR4 (and R3, R2) cycles use the augmented boundary of stmt/hodgef/Chains (a vertex
  [v] has boundary the empty simplex []), so a single point is never a 0-cycle. In degree m = 0 the orientation
  clause of AlgCycle3 forces every top simplex of an algebraic cycle to carry the sign +, hence every algebraic
  0-cycle of R4 is empty, while the Hodge 0-cycles of R4 are the chains with Σ q_v = 0. For X = two points
  (z₀ z₁ = 0 in ℙ¹, smooth, n = 0) the chain p − q is such a cycle and the closed function equal to 1 on the line
  of p and 0 on the line of q integrates to 1 on it, while every algebraic side is 0: the statement R4 fails there
  for a reason that has nothing to do with Hodge theory. HodgeConjR5 uses the plain boundary (IsCycleN,
  stmt/hodgef/CycleN) for the Hodge cycles (HodgeCycle4) and for the algebraic cycles (AlgCycle5); for m ≥ 1 the
  two boundaries agree, so nothing else changes:
    (existence)  it is not the case that X has no C¹ triangulation staying away from 0 (IsTriangS);
    (Hodge)      for every such T, every 0 ≤ m ≤ n and every rational Hodge cycle γ of degree 2m on T (HodgeCycle4),
                 there are algebraic subvarieties Zᵢ ⊂ X of dimension m (AlgCycle5) with rational coefficients qᵢ such
                 that for every closed basic 2m-form ω the nets of ∫_γ ω and of the ∫_{Zᵢ} ω converge and
                 lim ∫_γ ω = Σ qᵢ lim ∫_{Zᵢ} ω (SameClassN).
  With Zs = [] the conclusion says that every closed 2m-form has integral 0 over γ, which is false for a nonzero
  class; so the statement is not met by an empty list.
  Definitions only; HodgeConjR5 is left open. Lean 4 core plus stmt/hodgef/CycleN.
  Area: Hodge
-/
import W2.stmt.hodgef.CycleN

namespace Open.HodgeF
open LibRat Open.RQ

/-- HodgeConjR5: as HodgeConjR4 with cycles for the plain boundary. -/
def HodgeConjR5 : Prop :=
  ∀ (N n : Nat) (eqs : List CPoly), SmoothProj N n eqs →
    ¬ ¬ (∃ T : Triang, IsTriangS N eqs T) ∧
    ∀ T : Triang, IsTriangS N eqs T → ∀ m, m ≤ n → ∀ γ : Chain, HodgeCycle4 N eqs T m γ →
      ∃ Zs : List (ZData × Q), (∀ z, z ∈ Zs → AlgCycle5 N eqs m z.1) ∧ SameClassN N eqs T m γ Zs

end Open.HodgeF

#print axioms Open.HodgeF.HodgeConjR5
