/-
  stmt/HodgeConj.lean — the Hodge conjecture (HodgeConj) as a fixed open statement, for every smooth projective
  complex variety. The partial cells on Fermat varieties (stmt/Hodge.lean: G758, G510b, G479c) stay as they are.

  For X ⊂ ℙᴺ(ℂ) smooth projective of dimension n (stmt/hodgef/Proj), triangulated by T (stmt/hodgef/Triang, so that
  the simplicial homology of T is H_*(X(ℂ), ℚ), stmt/hodgef/Chains), and 0 ≤ m ≤ n:
    every rational Hodge cycle γ of degree 2m (stmt/hodgef/Hdg: ∫_γ ω = 0 for all closed basic ω ∈ F^{m+1}; these are
    the Poincaré duals of Hdg^{n−m}(X) = H^{2(n−m)}(X, ℚ) ∩ H^{n−m, n−m}) is homologous, with rational coefficients,
    to a ℚ-linear combination Σ qᵢ [Zᵢ] of fundamental classes of algebraic subvarieties Zᵢ ⊂ X of dimension m
    (stmt/hodgef/Alg).
  Classes in H_{2m}(X, ℚ) ⊂ H_{2m}(X, ℝ) are compared by integrating every closed basic 2m-form (de Rham).
  It replaces stmt/HodgeFull.lean, whose basic forms had to be continuous at z = 0 and were therefore all zero in
  positive degree (stmt/hodgef/Basic2); here forms are continuous on ℂᴺ⁺¹ ∖ 0.
  [existence needed: triangulation] — HodgeConj quantifies over every triangulation T with IsTriang N eqs T; the
  chain does not yet prove that every smooth projective X has one, so the statement is vacuous until
  TriangulationExists (∀ N n eqs, SmoothProj N n eqs → ∃ T, IsTriang N eqs T) is proved as a separate theorem.
  Planned with it: triangulation invariance (the Hodge-cycle and SameClass2 conditions transfer between any two
  triangulations of X).
  Definitions only; HodgeConj is left open. Lean 4 core plus stmt/hodgef/{Proj, Simplex, Chains, Basic, Triang, Hdg, Alg}.
  Area: Hodge
  Main text: https://yoonsulee.org/v1se81.html (Section 81)
-/
import W2.stmt.hodgef.Alg
import W2.stmt.hodgef.Hdg2

namespace Open.HodgeF
open LibRat Open.RQ

/-- A default subvariety datum (only for out-of-range list access). -/
def zDef2 : ZData := { eqsZ := [], TZ := ⟨[], 0, fun _ => ⟨0, fun _ => [], fun _ _ => []⟩⟩, top := [] }

/-- ω has degree 2m (every term has |I| + |J| = 2m). -/
def Deg2 (m : Nat) (ω : Form) : Prop := ∀ τ, τ ∈ ω → τ.I.length + τ.J.length = 2 * m

/-- The chain γ of T and Σ qᵢ [Zᵢ] have the same integral against every closed basic 2m-form on X. -/
def SameClass2 (N : Nat) (eqs : List CPoly) (T : Triang) (m : Nat) (γ : Chain) (Zs : List (ZData × Q)) : Prop :=
  ∀ ω : Form, BasicForm2 N ω → Deg2 m ω → ClosedOn N eqs (2 * m) ω →
    ∀ v, ChainInt T γ ω v → ∀ ws : List CR, ws.length = Zs.length →
      (∀ i, i < Zs.length → AlgInt (nthD Zs i (zDef2, zeroQ)).1 ω
        (nthD ws i zeroC)) →
      EqC v (fun n => (List.range Zs.length).foldl (fun s i =>
        gadd s (gmul ((nthD Zs i (zDef2, zeroQ)).2, zeroQ)
          (nthD ws i zeroC n))) gzero)

/-- HodgeConj: the Hodge conjecture; on every smooth projective complex variety, every rational Hodge class is
    a rational linear combination of classes of algebraic cycles. -/
def HodgeConj : Prop :=
  ∀ (N n : Nat) (eqs : List CPoly), SmoothProj N n eqs →
    ∀ T : Triang, IsTriang N eqs T → ∀ m, m ≤ n → ∀ γ : Chain, HodgeCycle2 N eqs T m γ →
      ∃ Zs : List (ZData × Q), (∀ z, z ∈ Zs → AlgCycle N eqs m z.1) ∧ SameClass2 N eqs T m γ Zs

end Open.HodgeF

#print axioms Open.HodgeF.SameClass2
#print axioms Open.HodgeF.HodgeConj
