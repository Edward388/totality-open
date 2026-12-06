/-
  stmt/NSFull.lean — the full Navier–Stokes problem (T37) as a fixed open statement: Clay form (B), global existence
  of smooth solutions on the three-dimensional torus with smooth divergence-free initial data and zero force.

  Form (B) of the Clay problem description: for ν > 0 and any smooth divergence-free vector field u⁰ on ℝ³ with
  period 1 in each coordinate, and f ≡ 0, there are smooth p, u on ℝ³ × [0, ∞), periodic in x, solving
      ∂ₜu + (u·∇)u = νΔu − ∇p,   div u = 0,   u(x, 0) = u⁰(x).
  The exact scalings u ↦ λ u(λx, λ²t) (period 1 ↦ 2π, λ = 1/(2π)) and u ↦ ν⁻¹ u(x, t/ν) (viscosity ν ↦ 1) map smooth
  solutions to smooth solutions and data to data bijectively, so form (B) is the statement with period 2π and ν = 1.
  It is written in Fourier coefficients û(t, k), k ∈ ℤ³ (u(x, t) = Σ û(t, k) e^{i k·x}); the pressure is removed by
  the Leray projection P_k w = w − k (k·w)/|k|² (P₀ = id):
      û(t, k) = û⁰(k) + ∫₀ᵗ ( −|k|² û(s, k) − i P_k Σ_{j ∈ ℤ³} (û(s, j)·(k − j)) û(s, k − j) ) ds.
  A smooth field is one whose coefficients decay faster than every power of |k|; real-valued means
  û(−k) = conj û(k), divergence-free means k·û(k) = 0. A solution has coefficients decaying faster than every power
  of |k| uniformly for t in each [0, T], continuous in t; with the integral equation, u and p = Δ⁻¹ div div (u ⊗ u)
  are then C^∞ in (x, t) (each time derivative of û is again rapidly decaying, by the equation).

  Real numbers are limits of Cauchy sequences of rationals: a real vector of ℂ³ is a sequence Nat → V of
  Gaussian-rational vectors (ns/GalerkinQ), and every comparison is made in the limit (DistLe). Time runs over the
  rationals t ≥ 0 (a solution is uniformly continuous in t on each [0, T], so it extends to real t). The integral is
  the limit of left Riemann sums with n equal steps; the sum over j ∈ ℤ³ is the limit over the boxes |jᵢ| ≤ M.

  Definitions only; NSFull is left open. Lean 4 core plus ns/GalerkinQ.
  Area: Navier–Stokes
  Main text: https://yoonsulee.org/v1se79.html (Section 79)
-/
import W2.ns.GalerkinQ

namespace Open.NS
open LibRat GalerkinQ

/-! ## Rational helpers -/

/-- 0 < x. -/
def PosQ (x : Q) : Prop := 0 < x.num

/-- 0 ≤ x. -/
def NNQ (x : Q) : Prop := leQ zeroQ x

/-- x². -/
def sqQ (x : Q) : Q := mulQ x x

/-- xⁿ. -/
def powQ (x : Q) : Nat → Q
  | 0 => oneQ
  | n + 1 => mulQ (powQ x n) x

/-- |s − t| ≤ δ. -/
def CloseQ (s t δ : Q) : Prop := leQ (subQ s t) δ ∧ leQ (subQ t s) δ

/-- a − b in ℂ³. -/
def vsub (a b : V) : V := vadd a (vneg b)

/-- The weight (1 + |k|²)^{-m}. -/
def wt (m : Nat) (k : K3) : Q := invQ (powQ (addQ oneQ (k2 k)) m)

/-- The unit i. -/
def iC : Cx := ⟨zeroQ, oneQ⟩

/-! ## Real vectors as Cauchy sequences -/

/-- A real vector of ℂ³, given by rational approximations. -/
abbrev RV := Nat → V

/-- A complex number, given by rational approximations. -/
abbrev RC := Nat → Cx

/-- The approximations form a Cauchy sequence. -/
def CauchyV (x : RV) : Prop :=
  ∀ e, PosQ e → ∃ N, ∀ m n, N ≤ m → N ≤ n → leQ (vnorm2 (vsub (x m) (x n))) (sqQ e)

/-- |lim x − lim y| ≤ e. -/
def DistLe (x y : RV) (e : Q) : Prop :=
  ∀ η, PosQ η → ∃ N, ∀ n, N ≤ n → leQ (vnorm2 (vsub (x n) (y n))) (sqQ (addQ e η))

/-- |lim x| ≤ b. -/
def NormLe (x : RV) (b : Q) : Prop := DistLe x (fun _ => vz) b

/-- |lim z| ≤ b for a complex number. -/
def CNormLe (z : RC) (b : Q) : Prop :=
  ∀ η, PosQ η → ∃ N, ∀ n, N ≤ n → leQ (cnorm2 (z n)) (sqQ (addQ b η))

/-! ## Fields on the torus, in Fourier coefficients -/

/-- A vector field on ℝ³/(2πℤ)³ given by its Fourier coefficients. -/
abbrev Field := K3 → RV

/-- Every coefficient is a real vector (Cauchy approximations). -/
def CauchyF (f : Field) : Prop := ∀ k, CauchyV (f k)

/-- Real-valued: f(−k) = conj f(k). -/
def RealF (f : Field) : Prop := ∀ k, DistLe (f (kneg k)) (fun n => vconj (f k n)) zeroQ

/-- Divergence-free: k · f(k) = 0. -/
def DivF (f : Field) : Prop := ∀ k, CNormLe (fun n => kdot k (f k n)) zeroQ

/-- Smooth: |f(k)| ≤ C_m (1 + |k|²)^{-m} for every m. -/
def RapidF (f : Field) : Prop := ∀ m : Nat, ∃ C : Q, ∀ k, NormLe (f k) (mulQ C (wt m k))

/-- A smooth, real, divergence-free initial datum. -/
def Datum (u0 : Field) : Prop := CauchyF u0 ∧ RealF u0 ∧ DivF u0 ∧ RapidF u0

/-! ## The equation -/

/-- All modes with |kᵢ| ≤ M (the zero mode included). -/
def boxF (M : Nat) : List K3 :=
  lbind (rangeI M) (fun a => lbind (rangeI M) (fun b => (rangeI M).map (fun c => (a, b, c))))

/-- −i P_k Σ_{j, |jᵢ| ≤ M} (w(j)·(k − j)) w(k − j): the projected nonlinearity, summed over a box. -/
def nlM (M : Nat) (w : K3 → V) (k : K3) : V :=
  vneg (vcm iC (proj k (vsum (boxF M) (fun j => vcm (kdot (ksub k j) (w j)) (w (ksub k j))))))

/-- The right side −|k|² w(k) − i P_k Σ (w(j)·(k − j)) w(k − j), with the sum over a box. -/
def rhsM (M : Nat) (w : K3 → V) (k : K3) : V := vadd (vsc (negQ (k2 k)) (w k)) (nlM M w k)

/-- The time tᵢ = t·i/n. -/
def tNode (t : Q) (n i : Nat) : Q := mulQ t (mulQ (qI (Int.ofNat i)) (invQ (qI (Int.ofNat n))))

/-- Left Riemann sum (t/n) Σ_{i < n} rhs(u(tᵢ))(k), at approximation index ℓ. -/
def rsum (n M : Nat) (t : Q) (u : Q → Field) (k : K3) : RV := fun l =>
  vsc (mulQ t (invQ (qI (Int.ofNat n))))
    ((List.range n).foldl (fun s i => vadd s (rhsM M (fun j => u (tNode t n i) j l) k)) vz)

/-- A global smooth solution with datum u0 (times t ≥ 0 rational). -/
def Solution (u0 : Field) (u : Q → Field) : Prop :=
  -- each u(t) is a real, divergence-free field of real vectors
  (∀ t, NNQ t → CauchyF (u t) ∧ RealF (u t) ∧ DivF (u t)) ∧
  -- smooth in x, uniformly for t ∈ [0, T]
  (∀ T : Q, ∀ m : Nat, ∃ C : Q, ∀ t, NNQ t → leQ t T → ∀ k, NormLe (u t k) (mulQ C (wt m k))) ∧
  -- each coefficient is uniformly continuous in t on [0, T]
  (∀ T : Q, ∀ k, ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ s t, NNQ s → NNQ t → leQ s T → leQ t T →
      CloseQ s t δ → DistLe (u s k) (u t k) e) ∧
  -- initial datum
  (∀ k, DistLe (u zeroQ k) (u0 k) zeroQ) ∧
  -- the integral equation: Riemann sums (with box sums) converge to u(t) − u⁰
  (∀ t, NNQ t → ∀ k, ∀ e, PosQ e → ∃ N0, ∀ n, N0 ≤ n → 0 < n → ∃ M0, ∀ M, M0 ≤ M →
      DistLe (fun l => vsub (u t k l) (u0 k l)) (rsum n M t u k) e)

/-- NSFull: every smooth real divergence-free datum on the three-dimensional torus has a global smooth solution of
    the Navier–Stokes equations (Clay form (B), period 2π, ν = 1). -/
def NSFull : Prop := ∀ u0 : Field, Datum u0 → ∃ u : Q → Field, Solution u0 u

end Open.NS

#print axioms Open.NS.Datum
#print axioms Open.NS.Solution
#print axioms Open.NS.NSFull
