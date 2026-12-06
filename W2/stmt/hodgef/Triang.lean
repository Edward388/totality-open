/-
  stmt/hodgef/Triang.lean — layer H2 (geometric part) of the full Hodge statement: a C¹ triangulation of X(ℂ).
  A triangulation of X ⊂ ℙᴺ is a finite simplicial complex K with, for each simplex s, a C¹ map σ_s from Δ^{dim s}
  to the cone of X (a lift to ℂᴺ⁺¹ ∖ 0), such that
    (faces)      σ restricted to the i-th face of s is σ_{face_i s}, up to a nonzero scalar (projectively),
    (onto)       every point of X(ℂ) is a limit of points σ_s(t), in the angle metric of ℙᴺ,
    (injective)  points of |K| whose images are projectively close are close in |K| (uniformly), so |K| → X(ℂ) is
                 a homeomorphism; the simplicial homology of K (stmt/hodgef/Chains) is then H_*(X(ℂ), ℚ).
  Points of |K| are compared through barycentric coordinates indexed by the vertices.
  Definitions only. Lean 4 core plus stmt/hodgef/Simplex, stmt/hodgef/Chains.
-/
import W2.stmt.hodgef.Simplex
import W2.stmt.hodgef.Chains

namespace Open.HodgeF
open LibRat Open.RQ

/-- Barycentric coordinates (λ₀, …, λ_d) of the affine point t = (λ₁, …, λ_d). -/
def bary (t : List Q) : List Q := subQ oneQ (sumQL t) :: t

/-- The affine point of barycentric coordinates λ (drop λ₀). -/
def ofBary (l : List Q) : List Q := dropN 1 l

/-- Insert x at position i. -/
def insertAt : List Q → Nat → Q → List Q
  | l, 0, x => x :: l
  | [], _ + 1, x => [x]
  | a :: l, i + 1, x => a :: insertAt l i x

/-- The i-th face inclusion Δ^{d−1} → Δᵈ (λᵢ = 0). -/
def faceIncl (i : Nat) (u : List Q) : List Q := ofBary (insertAt (bary u) i zeroQ)

/-- ‖z ∧ w‖² ≤ e² ‖z‖² ‖w‖² at approximation index n (angle between the lines at most about e). -/
def AngleLeN (z w : List GQ) (e : Q) : Prop :=
  let m := z.length
  leQ ((List.range m).foldl (fun s a => (List.range m).foldl (fun s' b =>
      addQ s' (gnorm2 (gsub (gmul (nthD z a gzero) (nthD w b gzero)) (gmul (nthD z b gzero) (nthD w a gzero))))) s)
      zeroQ)
    (mulQ (mulQ e e) (mulQ (sumQL (z.map gnorm2)) (sumQL (w.map gnorm2))))

/-- The lines of z and w (vectors of complex numbers) make an angle ≤ e (in the limit). -/
def AngleLe (z w : CVec) (e : Q) : Prop :=
  ∀ η, PosQ η → ∃ N, ∀ n, N ≤ n → AngleLeN (z.map (fun c => c n)) (w.map (fun c => c n)) (addQ e η)

/-- z and w span the same line. -/
def SameLine (z w : CVec) : Prop := AngleLe z w zeroQ

/-- The point of |K| ⊂ ℚ^V: barycentric coordinate λ at the vertices of s, 0 elsewhere (V vertices). -/
def kPoint (V : Nat) (s : Simp) (t : List Q) : List Q :=
  (List.range V).map (fun v =>
    (List.range s.length).foldl (fun a i => if nthD s i 0 = v then nthD (bary t) i zeroQ else a) zeroQ)

/-- A triangulation datum: the complex, the number of vertices, a C¹ simplex for each simplex. -/
structure Triang where
  K : List Simp
  V : Nat
  sig : Simp → SSimplex

/-- T is a C¹ triangulation of X ⊂ ℙᴺ cut out by eqs. -/
def IsTriang (N : Nat) (eqs : List CPoly) (T : Triang) : Prop :=
  IsComplex T.K ∧ (∀ s, s ∈ T.K → ∀ v, v ∈ s → v < T.V) ∧
  -- each σ_s is a C¹ simplex of dimension dim s with values in the cone of X
  (∀ s, s ∈ T.K → (T.sig s).d + 1 = s.length ∧ IsSmooth N (T.sig s) ∧
     ∀ t, InSimplex (T.sig s).d t → PtX N eqs ((T.sig s).map t)) ∧
  -- faces
  (∀ s, s ∈ T.K → 2 ≤ s.length → ∀ i, i < s.length → ∀ u, InSimplex ((T.sig s).d - 1) u →
     SameLine ((T.sig (eraseAt s i)).map u) ((T.sig s).map (faceIncl i u))) ∧
  -- onto X(ℂ)
  (∀ z, PtX N eqs z → ∀ e, PosQ e → ∃ s t, s ∈ T.K ∧ InSimplex (T.sig s).d t ∧ AngleLe z ((T.sig s).map t) e) ∧
  -- injective, uniformly
  (∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ s s' t t', s ∈ T.K → s' ∈ T.K → InSimplex (T.sig s).d t →
     InSimplex (T.sig s').d t' → AngleLe ((T.sig s).map t) ((T.sig s').map t') δ →
     CloseL (kPoint T.V s t) (kPoint T.V s' t') e)

end Open.HodgeF

#print axioms Open.HodgeF.IsTriang
