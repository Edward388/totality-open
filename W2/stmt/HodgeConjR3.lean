/-
  stmt/HodgeConjR3.lean — the Hodge conjecture (HodgeConjR3) as a fixed open statement, for every smooth projective
  complex variety; replaces stmt/HodgeConjR2.lean (HodgeConjR2).
  Why it replaces it: HodgeConjR2 asks (SameClassR) for integrals given as single Cauchy sequences v : CR. Building
  such a v from the Riemann sums means choosing one grid for each tolerance and one approximation index for each grid
  (the moduli of continuity and of the Cauchy coordinates are only given as Prop-level existence), that is countable
  choice, which the chain does not use; and its hypotheses (ClosedOn, HodgeCycle2) quantify over such values
  ("for every v with IntSimplex ... v"), so they hold vacuously when no value is given. HodgeConjR3 keeps every
  integral as the double net of its Riemann sums (stmt/hodgef/Net), which needs no choice:
    (existence)  it is not the case that X has no C¹ triangulation (as in HodgeConjR2);
    (Hodge)      for every triangulation T of X, every 0 ≤ m ≤ n and every rational Hodge cycle γ of degree 2m on T
                 (HodgeCycle3, nets), there are algebraic subvarieties Zᵢ ⊂ X of dimension m (AlgCycle3) with rational
                 coefficients qᵢ such that for every closed basic 2m-form ω the nets of ∫_γ ω and of the ∫_{Zᵢ} ω
                 converge (NetCauchy) and lim ∫_γ ω = Σ qᵢ lim ∫_{Zᵢ} ω (NetEq).
  With Zs = [] the conclusion says that every closed 2m-form has integral 0 over γ, which is false for a nonzero
  class; so the statement is not met by an empty list.
  Definitions only; HodgeConjR3 is left open. Lean 4 core plus stmt/HodgeConjR2, stmt/hodgef/Alg3.
  Area: Hodge
  Main text: https://yoonsulee.org/v1se81.html (Section 81)
-/
import W2.stmt.HodgeConjR2
import W2.stmt.hodgef.Alg3

namespace Open.HodgeF
open LibRat Open.RQ

/-- For every closed basic 2m-form ω on X the Riemann nets of ∫_γ ω and of the ∫_{Zᵢ} ω converge, and
    lim ∫_γ ω = Σ qᵢ lim ∫_{Zᵢ} ω. -/
def SameClassN (N : Nat) (eqs : List CPoly) (T : Triang) (m : Nat) (γ : Chain) (Zs : List (ZData × Q)) : Prop :=
  ∀ ω : Form, BasicForm2 N ω → Deg2 m ω → ClosedOnN N eqs (2 * m) ω →
    NetCauchy (chainNet T γ ω) ∧ (∀ i, i < Zs.length → NetCauchy (algNet (nthD Zs i (zDef2, zeroQ)).1 ω)) ∧
    NetEq (chainNet T γ ω) (netComb (Zs.map (fun z => (z.2, zeroQ))) (Zs.map (fun z => algNet z.1 ω)))

/-- HodgeConjR3: no smooth projective complex variety is without a triangulation, and for every triangulation every
    rational Hodge class is a rational linear combination of classes of algebraic cycles, integrals as Riemann nets. -/
def HodgeConjR3 : Prop :=
  ∀ (N n : Nat) (eqs : List CPoly), SmoothProj N n eqs →
    ¬ ¬ (∃ T : Triang, IsTriang N eqs T) ∧
    ∀ T : Triang, IsTriang N eqs T → ∀ m, m ≤ n → ∀ γ : Chain, HodgeCycle3 N eqs T m γ →
      ∃ Zs : List (ZData × Q), (∀ z, z ∈ Zs → AlgCycle3 N eqs m z.1) ∧ SameClassN N eqs T m γ Zs

end Open.HodgeF

#print axioms Open.HodgeF.SameClassN
#print axioms Open.HodgeF.HodgeConjR3
