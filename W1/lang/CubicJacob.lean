/-
  lang/CubicJacob — T43, cycle 50: cubic Jacobsthal sums ψ(a) = Σ_x χ(x³ + a) (y² = x³ + a, CM by ℤ[ω]).

  p = 2m + 3, χ from QChar.
    psi_scale     t ≠ 0 ⇒ ψ(a t³) = χ(t) ψ(a)                 (x ↦ t x)
    chi_psi_const χ(a t³) ψ(a t³) = χ(a) ψ(a), ψ(a t³)² = ψ(a)²  (constant on cubic classes)
    twisted       Σ_a χ(a) ψ(a) = 0                           (Σ_a χ(a(a + x³)) = −1 for x ≠ 0, p − 1 for x = 0)
  Next: Σ_a ψ(a)² = 2p(p − 1) for p ≡ 1 (mod 3) and the grouping over the three cubic classes 1, g, g² (g a
  primitive root, PrimRoot): A₀ − A₁ + A₂ = 0 and A₀² + A₁² + A₂² = 6p, whence p = u² + 3w² and a_p(y² = x³ + 1) = ±2u.

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.JacobMoment
import W1.lang.JacobClass

namespace CubicJacob

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Jacobsthal JacobMoment

variable (m : Nat)

def cube (x : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)

def psi (a : Zp (2 * m + 1 + 1)) : Int := sumK Z (fun x => chi m ((ring (2 * m + 1 + 1)).add (cube m x) a)) (L m)

theorem cube_mul (t x : Zp (2 * m + 1 + 1)) : cube m ((ring (2 * m + 1 + 1)).mul t x) = (ring (2 * m + 1 + 1)).mul (cube m t) (cube m x) := by
  unfold cube; lib_ring

/-- **ψ(a t³) = χ(t) ψ(a).** -/
theorem psi_scale (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a t : Zp (2 * m + 1 + 1))
    (ht : t ≠ (ring (2 * m + 1 + 1)).zero) : psi m ((ring (2 * m + 1 + 1)).mul a (cube m t)) = chi m t * psi m a := by
  have h := reindex_mul m hpr t ht (fun x => chi m ((ring (2 * m + 1 + 1)).add (cube m x) ((ring (2 * m + 1 + 1)).mul a (cube m t))))
  show sumK Z _ (L m) = _
  rw [← h]
  have pt : ∀ x, chi m ((ring (2 * m + 1 + 1)).add (cube m ((ring (2 * m + 1 + 1)).mul t x)) ((ring (2 * m + 1 + 1)).mul a (cube m t)))
      = Z.mul (chi m t) (chi m ((ring (2 * m + 1 + 1)).add (cube m x) a)) := fun x => by
    have e : (ring (2 * m + 1 + 1)).add (cube m ((ring (2 * m + 1 + 1)).mul t x)) ((ring (2 * m + 1 + 1)).mul a (cube m t)) = (ring (2 * m + 1 + 1)).mul (cube m t) ((ring (2 * m + 1 + 1)).add (cube m x) a) := by
      unfold cube; lib_ring
    rw [e, chi_mul m hpr, show cube m t = (ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t) from rfl, chi_cube m hpr]
    rfl
  rw [sumK_ext Z _ _ pt, ← mul_sumK]
  rfl

theorem chi_psi_const (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a t : Zp (2 * m + 1 + 1))
    (ht : t ≠ (ring (2 * m + 1 + 1)).zero) : chi m ((ring (2 * m + 1 + 1)).mul a (cube m t)) * psi m ((ring (2 * m + 1 + 1)).mul a (cube m t)) = chi m a * psi m a := by
  rw [psi_scale m hpr a t ht, chi_mul m hpr, show cube m t = (ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t) from rfl, chi_cube m hpr]
  have := JacobClass.chi_sq_val m hpr t ht
  calc chi m a * chi m t * (chi m t * psi m a) = (chi m t * chi m t) * (chi m a * psi m a) := by lib_int
    _ = chi m a * psi m a := by rw [this]; lib_int

theorem psi_sq_const (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a t : Zp (2 * m + 1 + 1))
    (ht : t ≠ (ring (2 * m + 1 + 1)).zero) : psi m ((ring (2 * m + 1 + 1)).mul a (cube m t)) * psi m ((ring (2 * m + 1 + 1)).mul a (cube m t)) = psi m a * psi m a := by
  rw [psi_scale m hpr a t ht]
  have := JacobClass.chi_sq_val m hpr t ht
  calc chi m t * psi m a * (chi m t * psi m a) = (chi m t * chi m t) * (psi m a * psi m a) := by lib_int
    _ = psi m a * psi m a := by rw [this]; lib_int

/-- **Σ_a χ(a) ψ(a) = 0.** -/
theorem twisted (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK Z (fun a => chi m a * psi m a) (L m) = 0 := by
  have e1 : ∀ a, chi m a * psi m a = sumK Z (fun x => chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).add a (cube m x)))) (L m) :=
    fun a => by
      show Z.mul (chi m a) (sumK Z _ (L m)) = _
      rw [mul_sumK]
      apply sumK_ext
      intro x
      show chi m a * chi m ((ring (2 * m + 1 + 1)).add (cube m x) a) = _
      rw [← chi_mul m hpr]
      have : (ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add (cube m x) a) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).add a (cube m x)) := by lib_ring
      rw [this]
  rw [sumK_ext Z _ _ e1, sumK_swap, sumK_ext Z _ _ (fun x => inner m hpr (ring (2 * m + 1 + 1)).zero (cube m x))]
  -- Σ_x (−1 + p δ(0, x³)) = −p + p · 1
  have hd : ∀ x, delta Z (ring (2 * m + 1 + 1)).zero (cube m x) = delta Z x (ring (2 * m + 1 + 1)).zero := fun x => by
    by_cases hx : x = (ring (2 * m + 1 + 1)).zero
    · rw [hx, show cube m (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero by unfold cube; rw [DetChain.zero_mul'], delta_one m _ _ rfl]
    · have hc : (ring (2 * m + 1 + 1)).zero ≠ cube m x := fun e => by
        have h0 : (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x) = (ring (2 * m + 1 + 1)).zero := e.symm
        cases nozd (2 * m + 1) hpr _ _ h0 with
        | inl h => exact hx h
        | inr h =>
          cases nozd (2 * m + 1) hpr _ _ h with
          | inl h' => exact hx h'
          | inr h' => exact hx h'
      rw [delta_zero m _ _ hc, delta_zero m _ _ hx]
  have pt : ∀ x, -1 + P m * delta Z (ring (2 * m + 1 + 1)).zero (cube m x) = Z.add (-1) (Z.mul (P m) (delta Z x (ring (2 * m + 1 + 1)).zero)) := fun x => by
    rw [hd]; rfl
  rw [sumK_ext Z _ _ pt, sumK_add, ← mul_sumK, show sumK Z (fun x => delta Z x (ring (2 * m + 1 + 1)).zero) (L m) = 1 from compL m (ring (2 * m + 1 + 1)).zero]
  have : sumK Z (fun _ => (-1 : Int)) (L m) = -1 * P m := by
    rw [← sum_one m]
    show _ = Z.mul (-1) (sumK Z (fun _ => (1 : Int)) (L m))
    rw [mul_sumK]
    rfl
  rw [this]
  show -1 * P m + P m * 1 = 0
  lib_int

end CubicJacob

#print axioms CubicJacob.cube_mul
#print axioms CubicJacob.psi_scale
#print axioms CubicJacob.chi_psi_const
#print axioms CubicJacob.psi_sq_const
#print axioms CubicJacob.twisted
