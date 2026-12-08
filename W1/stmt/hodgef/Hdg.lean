/-
  stmt/hodgef/Hdg.lean — layer H4 (part 2) of the full Hodge statement: closed forms on X, the filtration F^{m+1},
  and rational Hodge cycles.
    faceS τ i          the i-th face of a C¹ simplex (τ ∘ faceIncl i; derivatives by the chain rule, faceIncl affine)
    ClosedOn N eqs ω   ∫_{∂τ} ω = Σᵢ (−1)ⁱ ∫_{faceᵢ τ} ω = 0 for every C¹ simplex τ in the cone of X of dimension
                       deg ω + 1 (ω closed on X in the sense of Stokes; with continuous coefficients ω is a closed
                       current, and its class lies in F^{m+1} when every term has |I| ≥ m + 1)
    InFm1 m ω          ω has degree 2m and every term dz_I ∧ dz̄_J has |I| ≥ m + 1
    chainInt T γ ω v   v = Σ_s q_s ∫_{σ_s} ω for the rational chain γ = Σ q_s s of the triangulation T
    HodgeCycle         γ is a 2m-cycle of T with ∫_γ ω = 0 for every closed basic form ω ∈ F^{m+1}: by Poincaré duality
                       and (F^{m+1})^⊥ = F^{n−m}, these are exactly the classes of H_{2m}(X, ℚ) ≅ H^{2(n−m)}(X, ℚ) that
                       are of type (n − m, n − m) (γ is rational, hence real)
  Definitions only. Lean 4 core plus stmt/hodgef/Basic, stmt/hodgef/Triang.
-/
import W1.stmt.hodgef.Basic
import W1.stmt.hodgef.Triang

namespace Open.HodgeF
open LibRat Open.RQ

/-- The unit vector e_b of ℚᵈ. -/
def unitV (d b : Nat) : List Q := (List.range d).map (fun i => if i = b then oneQ else zeroQ)

/-- The i-th face of the C¹ simplex τ (dimension τ.d − 1). -/
def faceS (τ : SSimplex) (i : Nat) : SSimplex where
  d := τ.d - 1
  map := fun u => τ.map (faceIncl i u)
  der := fun b u =>
    let o := faceIncl i ((List.range (τ.d - 1)).map (fun _ => zeroQ))
    let jb := faceIncl i (unitV (τ.d - 1) b)
    (List.range (τ.map (faceIncl i u)).length).map (fun k => fun n =>
      (List.range τ.d).foldl (fun s c =>
        gadd s (gmul (subQ (nthD jb c zeroQ) (nthD o c zeroQ), zeroQ) (nthD (τ.der c (faceIncl i u)) k zeroC n))) gzero)

/-- ω is closed on X: its integral over the boundary of every C¹ simplex of dimension k + 1 in the cone of X vanishes. -/
def ClosedOn (N : Nat) (eqs : List CPoly) (k : Nat) (ω : Form) : Prop :=
  ∀ τ : SSimplex, τ.d = k + 1 → IsSmooth N τ → (∀ t, InSimplex τ.d t → PtX N eqs (τ.map t)) →
    ∀ vs : List CR, vs.length = k + 2 → (∀ i, i < k + 2 → IntSimplex (faceS τ i) ω (nthD vs i zeroC)) →
      EqC (fun n => (List.range (k + 2)).foldl (fun s i =>
        gadd s (if i % 2 = 0 then nthD vs i zeroC n else gneg (nthD vs i zeroC n))) gzero) zeroC

/-- ω ∈ F^{m+1} of degree 2m: every term has |I| + |J| = 2m and |I| ≥ m + 1. -/
def InFm1 (m : Nat) (ω : Form) : Prop := ∀ τ, τ ∈ ω → τ.I.length + τ.J.length = 2 * m ∧ m + 1 ≤ τ.I.length

/-- v = Σ_s q_s ∫_{σ_s} ω for the chain γ of T. -/
def ChainInt (T : Triang) (γ : Chain) (ω : Form) (v : CR) : Prop :=
  ∃ vs : List CR, vs.length = γ.length ∧ (∀ i, i < γ.length → IntSimplex (T.sig (nthD γ i ([], zeroQ)).1) ω (nthD vs i zeroC)) ∧
    EqC v (fun n => (List.range γ.length).foldl (fun s i =>
      gadd s (gmul ((nthD γ i ([], zeroQ)).2, zeroQ) (nthD vs i zeroC n))) gzero)

/-- γ is a rational Hodge cycle of degree 2m on X (triangulated by T). -/
def HodgeCycle (N : Nat) (eqs : List CPoly) (T : Triang) (m : Nat) (γ : Chain) : Prop :=
  IsCycle T.K (2 * m) γ ∧
  ∀ ω : Form, BasicForm N ω → InFm1 m ω → ClosedOn N eqs (2 * m) ω → ∀ v, ChainInt T γ ω v → EqC v zeroC

end Open.HodgeF

#print axioms Open.HodgeF.ClosedOn
#print axioms Open.HodgeF.HodgeCycle
