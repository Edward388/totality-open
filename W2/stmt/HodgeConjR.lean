/-
  stmt/HodgeConjR.lean — the Hodge conjecture (HodgeConjR) as a fixed open statement, for every smooth projective
  complex variety; replaces stmt/HodgeConj.lean (HodgeConj).
  Why it replaces it: HodgeConj quantified "∀ T, IsTriang N eqs T → …" and compared classes by
  "∀ v, ChainInt T γ ω v → …". Neither the existence of a triangulation nor the existence of the simplex integrals
  (limits of Riemann sums) is proved in the chain, so HodgeConj could hold vacuously (with Zs = [] when no integral
  exists). HodgeConjR asks for both existences:
    (existence)  X has a C¹ triangulation T (IsTriang, stmt/hodgef/Triang);
    (Hodge)      for every triangulation T of X, every 0 ≤ m ≤ n and every rational Hodge cycle γ of degree 2m on T
                 (stmt/hodgef/Hdg2), there are algebraic subvarieties Zᵢ ⊂ X of dimension m with rational
                 coefficients qᵢ (stmt/hodgef/Alg) such that for every closed basic 2m-form ω the integral of ω over γ
                 EXISTS, the integrals over the Zᵢ EXIST, and ∫_γ ω = Σ qᵢ ∫_{Zᵢ} ω.
  With Zs = [] the conclusion says that every closed 2m-form has integral 0 over γ, which is false for a
  nonzero class; so the statement is not met by an empty list.
  Definitions only; HodgeConjR is left open. Lean 4 core plus stmt/HodgeConj (its layers stmt/hodgef/).
  Area: Hodge
  Main text: https://yoonsulee.org/v1se81.html (Section 81)
-/
import W2.stmt.HodgeConj

namespace Open.HodgeF
open LibRat Open.RQ

/-- The integral of ω over the chain γ of T exists (value v), the integrals over the Zᵢ exist (values ws), and
    v = Σ qᵢ wsᵢ, for every closed basic 2m-form ω on X. -/
def SameClassR (N : Nat) (eqs : List CPoly) (T : Triang) (m : Nat) (γ : Chain) (Zs : List (ZData × Q)) : Prop :=
  ∀ ω : Form, BasicForm2 N ω → Deg2 m ω → ClosedOn N eqs (2 * m) ω →
    ∃ v, ChainInt T γ ω v ∧ ∃ ws : List CR, ws.length = Zs.length ∧
      (∀ i, i < Zs.length → AlgInt (nthD Zs i (zDef2, zeroQ)).1 ω (nthD ws i zeroC)) ∧
      EqC v (fun n => (List.range Zs.length).foldl (fun s i =>
        gadd s (gmul ((nthD Zs i (zDef2, zeroQ)).2, zeroQ)
          (nthD ws i zeroC n))) gzero)

/-- HodgeConjR: every smooth projective complex variety has a triangulation, and for every triangulation every
    rational Hodge class is a rational linear combination of classes of algebraic cycles, with all the integrals
    that compare them existing. -/
def HodgeConjR : Prop :=
  ∀ (N n : Nat) (eqs : List CPoly), SmoothProj N n eqs →
    (∃ T : Triang, IsTriang N eqs T) ∧
    ∀ T : Triang, IsTriang N eqs T → ∀ m, m ≤ n → ∀ γ : Chain, HodgeCycle2 N eqs T m γ →
      ∃ Zs : List (ZData × Q), (∀ z, z ∈ Zs → AlgCycle N eqs m z.1) ∧ SameClassR N eqs T m γ Zs

end Open.HodgeF

#print axioms Open.HodgeF.SameClassR
#print axioms Open.HodgeF.HodgeConjR
