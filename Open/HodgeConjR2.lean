/-
  stmt/HodgeConjR2.lean — the Hodge conjecture (HodgeConjR2) as a fixed open statement, for every smooth projective
  complex variety; replaces stmt/HodgeConjR.lean (HodgeConjR).
  Why it replaces it: HodgeConjR asked for "∃ T, IsTriang N eqs T" for every X. The coefficients of the equations are
  complex numbers given as Cauchy sequences, and a triangulation decides whether X(ℂ) is empty (T has no simplex
  exactly when X(ℂ) is empty, hodge/TriangNil.nil_empty). For X = {c = 0} ⊂ ℙ⁰ this decides lim c = 0, so
  HodgeConjR implies the weak limited principle of omniscience and has no proof without axioms, whatever the truth of
  the Hodge conjecture. HodgeConjR2 asks for the existence in double-negation form (¬¬∃ T), which is what rules out
  the vacuous reading (no triangulation at all), and keeps the Hodge part of HodgeConjR unchanged:
    (existence)  it is not the case that X has no C¹ triangulation (IsTriang, stmt/hodgef/Triang);
    (Hodge)      for every triangulation T of X, every 0 ≤ m ≤ n and every rational Hodge cycle γ of degree 2m on T,
                 there are algebraic subvarieties Zᵢ ⊂ X of dimension m with rational coefficients qᵢ such that the
                 integrals of every closed basic 2m-form over γ and over the Zᵢ exist and ∫_γ ω = Σ qᵢ ∫_{Zᵢ} ω
                 (SameClassR, stmt/HodgeConjR).
  Definitions only; HodgeConjR2 is left open. Lean 4 core plus stmt/HodgeConjR (its layers stmt/hodgef/).
  Area: Hodge
  Main text: https://yoonsulee.org/v1se81.html (Section 81)
-/
import W2.stmt.HodgeConjR

namespace Open.HodgeF
open LibRat Open.RQ

/-- HodgeConjR2: no smooth projective complex variety is without a triangulation, and for every triangulation every
    rational Hodge class is a rational linear combination of classes of algebraic cycles, with all the integrals
    that compare them existing. -/
def HodgeConjR2 : Prop :=
  ∀ (N n : Nat) (eqs : List CPoly), SmoothProj N n eqs →
    ¬ ¬ (∃ T : Triang, IsTriang N eqs T) ∧
    ∀ T : Triang, IsTriang N eqs T → ∀ m, m ≤ n → ∀ γ : Chain, HodgeCycle2 N eqs T m γ →
      ∃ Zs : List (ZData × Q), (∀ z, z ∈ Zs → AlgCycle N eqs m z.1) ∧ SameClassR N eqs T m γ Zs

end Open.HodgeF

#print axioms Open.HodgeF.HodgeConjR2
