/-
  stmt/hodgef/Simplex.lean — layer H3 of the full Hodge statement: smooth singular simplices in ℂᴺ⁺¹ and the
  integral of a differential form of type (p, q) over them.
    Δᵈ                 the standard simplex in affine coordinates t ∈ ℚᵈ, tᵢ ≥ 0, Σ tᵢ ≤ 1 (rational points; maps
                       are uniformly continuous, so they extend to the real simplex)
    SSimplex           σ : Δᵈ → ℂᴺ⁺¹ with first derivatives Dσ_b (b < d), all uniformly continuous, and
                       σ(t + h e_b) − σ(t) − h Dσ_b(t) = o(h) uniformly (σ is C¹ up to the boundary)
    Form               a form Σ f_{I,J}(z) dz_I ∧ dz̄_J, |I| = p, |J| = q, with continuous complex coefficients
                       (functions of the point, given on approximations, with a modulus of continuity on bounded sets)
    pullDet            σ*(dz_I ∧ dz̄_J) = det(∂σ_{I_a}/∂t_b ; conj ∂σ_{J_c}/∂t_b) dt₁ ∧ … ∧ dt_d  (d = p + q)
    IntSimplex σ ω v   v = ∫_σ ω = lim_n Σ_{cubes of side 1/n inside Δᵈ} (σ*ω)(corner) / nᵈ
  Definitions only. Lean 4 core plus stmt/hodgef/Proj.
-/
import W2.stmt.hodgef.Proj

namespace Open.HodgeF
open LibRat Open.RQ

/-! ## The standard simplex -/

def sumQL (l : List Q) : Q := l.foldl addQ zeroQ

/-- t ∈ Δᵈ: d coordinates, each ≥ 0, sum ≤ 1. -/
def InSimplex (d : Nat) (t : List Q) : Prop := t.length = d ∧ (∀ x, x ∈ t → NNQ x) ∧ leQ (sumQL t) oneQ

/-- max_i |sᵢ − tᵢ| ≤ δ. -/
def CloseL (s t : List Q) (δ : Q) : Prop :=
  ∀ i, i < s.length → leQ (absQ (subQ (nthD s i zeroQ) (nthD t i zeroQ))) δ

/-- t + h e_b. -/
def bump (t : List Q) (b : Nat) (h : Q) : List Q :=
  (List.range t.length).map (fun i => if i = b then addQ (nthD t i zeroQ) h else nthD t i zeroQ)

/-! ## Vectors of complex numbers -/

/-- A vector of ℂᴺ⁺¹, given by approximations. -/
abbrev CVec := List CR

/-- |v − w| ≤ e (every coordinate). -/
def VDist (v w : CVec) (e : Q) : Prop := v.length = w.length ∧ ∀ i, i < v.length → DistC (nthD v i zeroC) (nthD w i zeroC) e

def vsubC (v w : CVec) (h : Q) (dv : CVec) : CVec :=
  -- v − w − h·dv
  (List.range v.length).map (fun i => fun n =>
    gsub (gsub (nthD v i zeroC n) (nthD w i zeroC n)) (gmul (h, zeroQ) (nthD dv i zeroC n)))

/-! ## Smooth simplices -/

/-- A C¹ simplex Δᵈ → ℂᴺ⁺¹ with its partial derivatives. -/
structure SSimplex where
  d : Nat
  map : List Q → CVec
  der : Nat → List Q → CVec

/-- Uniform continuity on Δᵈ of a map with values in ℂᴺ⁺¹. -/
def UnifCont (d N : Nat) (f : List Q → CVec) : Prop :=
  (∀ t, InSimplex d t → (f t).length = N + 1 ∧ ∀ c, c ∈ f t → CauchyC c) ∧
  ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ s t, InSimplex d s → InSimplex d t → CloseL s t δ → VDist (f s) (f t) e

/-- σ is a C¹ simplex in ℂᴺ⁺¹ with derivatives der. -/
def IsSmooth (N : Nat) (σ : SSimplex) : Prop :=
  UnifCont σ.d N σ.map ∧ (∀ b, b < σ.d → UnifCont σ.d N (σ.der b)) ∧
  ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ t b h, b < σ.d → InSimplex σ.d t → InSimplex σ.d (bump t b h) →
    leQ (absQ h) δ → ∀ i, i ≤ N →
      DistC (nthD (vsubC (σ.map (bump t b h)) (σ.map t) h (σ.der b t)) i zeroC) zeroC (mulQ e (absQ h))

/-! ## Forms of type (p, q) -/

/-- One term f(z) dz_I ∧ dz̄_J: the coefficient (on approximations of the point) and the index lists. -/
structure FTerm where
  coef : List GQ → GQ
  I : List Nat
  J : List Nat

/-- A form: a finite sum of terms. -/
abbrev Form := List FTerm

/-- Every term has |I| = p, |J| = q. -/
def OfType (ω : Form) (p q : Nat) : Prop := ∀ τ, τ ∈ ω → τ.I.length = p ∧ τ.J.length = q

/-- Coefficients are continuous: on vectors with entries of norm ≤ R, a modulus of continuity. -/
def ContCoef (N : Nat) (ω : Form) : Prop :=
  ∀ τ, τ ∈ ω → ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = N + 1 → w.length = N + 1 →
    (∀ i, i ≤ N → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
    (∀ i, i ≤ N → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
    leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)

def gconj (a : GQ) : GQ := (a.1, negQ a.2)

/-- (σ*(f dz_I ∧ dz̄_J))(t) / (dt₁ ∧ … ∧ dt_d), at approximation index n. -/
def pullTerm (σ : SSimplex) (τ : FTerm) (t : List Q) (n : Nat) : GQ :=
  let rowZ := τ.I.map (fun j => (List.range σ.d).map (fun b => nthD (σ.der b t) j zeroC n))
  let rowZb := τ.J.map (fun j => (List.range σ.d).map (fun b => gconj (nthD (σ.der b t) j zeroC n)))
  gmul (τ.coef ((σ.map t).map (fun c => c n))) (gdet σ.d (rowZ ++ rowZb))

def pullForm (σ : SSimplex) (ω : Form) (t : List Q) (n : Nat) : GQ :=
  ω.foldl (fun s τ => gadd s (pullTerm σ τ t n)) gzero

/-- The lattice corners i/n of the cubes of side 1/n inside Δᵈ (Σ iₖ + d ≤ n). -/
def corners : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | d + 1, n => (List.range (n + 1)).foldl (fun acc i =>
      acc ++ ((corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n))).map (fun c => i :: c)) []

/-- The Riemann sum with cubes of side 1/k, at approximation index n. -/
def rsumS (σ : SSimplex) (ω : Form) (k n : Nat) : GQ :=
  let w := invQ (qN k)
  (corners σ.d k).foldl (fun s c =>
    gadd s (gmul (powQ w σ.d, zeroQ) (pullForm σ ω (c.map (fun i => mulQ (qN i) w)) n))) gzero

/-- v = ∫_σ ω. -/
def IntSimplex (σ : SSimplex) (ω : Form) (v : CR) : Prop :=
  CauchyC v ∧ ∀ e, PosQ e → ∃ K0, ∀ k, K0 ≤ k → DistC v (fun n => rsumS σ ω k n) e

end Open.HodgeF

#print axioms Open.HodgeF.IsSmooth
#print axioms Open.HodgeF.IntSimplex
