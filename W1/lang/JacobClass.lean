/-
  lang/JacobClass — T43, cycle 45: Jacobsthal sums on square classes: 2 Σ_a φ(a)² = (p − 1)(φ(1)² + φ(n)²).

  p = 2m + 3, n a non-residue (QChar.exists_nonres), φ from lang/Jacobsthal.
    chi_pw_one      χ(a) = 1 ⇒ a^((p−1)/2) = 1
    chi_iv          χ(ι n) = χ(n)
    phi_class       2 φ(a)² = φ(1)² (χ(a)² + χ(a)) + φ(n)² (χ(a)² − χ(a))     (a = t² or a = n t², EulerHard)
    sum_chi_sq      Σ_a χ(a)² = p − 1
    grouped         2 Σ_a φ(a)² = (p − 1)(φ(1)² + φ(n)²)
  With JacobMoment.moment: (p − 1)(φ(1)² + φ(n)²) = 2p(p − 1)(1 + χ(−1)), so φ(1)² + φ(n)² = 4p for p ≡ 1 (mod 4).

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.JacobMoment
import W1.lang.EulerHard

namespace JacobClass

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Jacobsthal JacobMoment

variable (m : Nat)

theorem z01 : (0 : Int) ≠ 1 := fun e => Nat.noConfusion (Int.ofNat.inj e)

theorem chi_cases (x : Zp (2 * m + 1 + 1)) : chi m x = 0 ∨ chi m x = 1 ∨ chi m x = -1 := by
  unfold chi
  by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
  · rw [ite_pos' _ _ h0]; exact Or.inl rfl
  · rw [ite_neg' _ _ h0]
    by_cases h1 : Frobenius.pw (ring (2 * m + 1 + 1)) x (m + 1) = (ring (2 * m + 1 + 1)).one
    · rw [ite_pos' _ _ h1]; exact Or.inr (Or.inl rfl)
    · rw [ite_neg' _ _ h1]; exact Or.inr (Or.inr rfl)

theorem chi_pw_one (x : Zp (2 * m + 1 + 1)) (h : chi m x = 1) : Frobenius.pw (ring (2 * m + 1 + 1)) x (m + 1) = (ring (2 * m + 1 + 1)).one := by
  unfold chi at h
  by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
  · rw [ite_pos' _ _ h0] at h; exact absurd h z01
  · rw [ite_neg' _ _ h0] at h
    by_cases h1 : Frobenius.pw (ring (2 * m + 1 + 1)) x (m + 1) = (ring (2 * m + 1 + 1)).one
    · exact h1
    · rw [ite_neg' _ _ h1] at h; exact absurd h (fun e => Int.noConfusion e)

theorem chi_ne_zero (x : Zp (2 * m + 1 + 1)) (h : x ≠ (ring (2 * m + 1 + 1)).zero) : chi m x ≠ 0 := by
  unfold chi
  rw [ite_neg' _ _ h]
  by_cases h1 : Frobenius.pw (ring (2 * m + 1 + 1)) x (m + 1) = (ring (2 * m + 1 + 1)).one
  · rw [ite_pos' _ _ h1]; exact fun e => z01 e.symm
  · rw [ite_neg' _ _ h1]; exact fun e => Int.noConfusion e

theorem chi_sq_val (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t : Zp (2 * m + 1 + 1))
    (ht : t ≠ (ring (2 * m + 1 + 1)).zero) : chi m t * chi m t = 1 := by
  rw [← chi_mul m hpr]; exact chi_sq m hpr t ht

theorem chi_iv (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (n : Zp (2 * m + 1 + 1))
    (hn : n ≠ (ring (2 * m + 1 + 1)).zero) : chi m (iv m n) = chi m n := by
  have h1 : chi m n * chi m (iv m n) = 1 := by
    rw [← chi_mul m hpr, (ring (2 * m + 1 + 1)).mul_comm, iv_mul_self m hpr n hn, ConicSum.chi_one]
  have h2 := chi_sq_val m hpr n hn
  -- c i = 1 and c c = 1 ⇒ i = c
  calc chi m (iv m n) = (chi m n * chi m n) * chi m (iv m n) := by rw [h2]; lib_int
    _ = chi m n * (chi m n * chi m (iv m n)) := by lib_int
    _ = chi m n := by rw [h1]; lib_int

theorem square_of (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1))
    (h : chi m a = 1) : ∃ t, t ≠ (ring (2 * m + 1 + 1)).zero ∧ (ring (2 * m + 1 + 1)).mul t t = a := by
  match EulerHard.euler_hard m hpr a (chi_pw_one m a h) with
  | ⟨t, ht⟩ =>
    refine ⟨t, fun e => ?_, ht⟩
    rw [e, DetChain.zero_mul'] at ht
    rw [← ht, chi_zero] at h
    exact z01 h

/-- **φ² on square classes.** -/
theorem phi_class (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (n : Zp (2 * m + 1 + 1))
    (hn0 : n ≠ (ring (2 * m + 1 + 1)).zero) (hn : chi m n = -1) (a : Zp (2 * m + 1 + 1)) :
    2 * (phi m a * phi m a) = phi m (ring (2 * m + 1 + 1)).one * phi m (ring (2 * m + 1 + 1)).one * (chi m a * chi m a + chi m a)
      + phi m n * phi m n * (chi m a * chi m a - chi m a) := by
  by_cases ha : a = (ring (2 * m + 1 + 1)).zero
  · rw [ha, phi_zero m hpr, chi_zero]; lib_int
  cases chi_cases m a with
  | inl h0 => exact absurd h0 (chi_ne_zero m a ha)
  | inr h =>
    cases h with
    | inl h1 =>
      match square_of m hpr a h1 with
      | ⟨t, ht0, ht⟩ =>
        have e : phi m a = chi m t * phi m (ring (2 * m + 1 + 1)).one := by
          rw [← ht, ← phi_scale m hpr (ring (2 * m + 1 + 1)).one t ht0, (ring (2 * m + 1 + 1)).one_mul]
        rw [e, h1]
        have := chi_sq_val m hpr t ht0
        calc 2 * (chi m t * phi m (ring (2 * m + 1 + 1)).one * (chi m t * phi m (ring (2 * m + 1 + 1)).one))
            = 2 * ((chi m t * chi m t) * (phi m (ring (2 * m + 1 + 1)).one * phi m (ring (2 * m + 1 + 1)).one)) := by lib_int
          _ = _ := by rw [this]; lib_int
    | inr hm =>
      have hq : chi m ((ring (2 * m + 1 + 1)).mul a (iv m n)) = 1 := by
        rw [chi_mul m hpr, chi_iv m hpr n hn0, hm, hn]; rfl
      match square_of m hpr _ hq with
      | ⟨t, ht0, ht⟩ =>
        have ha' : a = (ring (2 * m + 1 + 1)).mul n ((ring (2 * m + 1 + 1)).mul t t) := by
          rw [ht, (ring (2 * m + 1 + 1)).mul_comm a, ← (ring (2 * m + 1 + 1)).mul_assoc, (ring (2 * m + 1 + 1)).mul_comm n, iv_mul_self m hpr n hn0, (ring (2 * m + 1 + 1)).one_mul]
        have e : phi m a = chi m t * phi m n := by rw [ha']; exact phi_scale m hpr n t ht0
        rw [e, hm]
        have := chi_sq_val m hpr t ht0
        calc 2 * (chi m t * phi m n * (chi m t * phi m n))
            = 2 * ((chi m t * chi m t) * (phi m n * phi m n)) := by lib_int
          _ = _ := by rw [this]; lib_int

theorem sum_chi_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK Z (fun a => chi m a * chi m a) (L m) = P m + -1 := by
  have pt : ∀ a, chi m a * chi m a = Z.add 1 (Z.mul (-1) (delta Z a (ring (2 * m + 1 + 1)).zero)) := fun a => by
    by_cases ha : a = (ring (2 * m + 1 + 1)).zero
    · rw [ha, chi_zero, delta_one m _ _ rfl]; rfl
    · rw [chi_sq_val m hpr a ha, delta_zero m _ _ ha]; rfl
  rw [sumK_ext Z _ _ pt, sumK_add, ← mul_sumK, sum_one, show sumK Z (fun x => delta Z x (ring (2 * m + 1 + 1)).zero) (L m) = 1 from compL m (ring (2 * m + 1 + 1)).zero]
  show P m + -1 * 1 = P m + -1
  lib_int

/-- **2 Σ_a φ(a)² = (p − 1)(φ(1)² + φ(n)²).** -/
theorem grouped (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (n : Zp (2 * m + 1 + 1))
    (hn0 : n ≠ (ring (2 * m + 1 + 1)).zero) (hn : chi m n = -1) :
    2 * sumK Z (fun a => phi m a * phi m a) (L m)
      = (P m + -1) * (phi m (ring (2 * m + 1 + 1)).one * phi m (ring (2 * m + 1 + 1)).one + phi m n * phi m n) := by
  have pt : ∀ a, Z.mul 2 (phi m a * phi m a)
      = Z.add (Z.mul (phi m (ring (2 * m + 1 + 1)).one * phi m (ring (2 * m + 1 + 1)).one + phi m n * phi m n) (chi m a * chi m a))
          (Z.mul (phi m (ring (2 * m + 1 + 1)).one * phi m (ring (2 * m + 1 + 1)).one + -1 * (phi m n * phi m n)) (chi m a)) := fun a => by
    show 2 * (phi m a * phi m a) = _
    rw [phi_class m hpr n hn0 hn a]
    show _ = (phi m (ring (2 * m + 1 + 1)).one * phi m (ring (2 * m + 1 + 1)).one + phi m n * phi m n) * (chi m a * chi m a)
      + (phi m (ring (2 * m + 1 + 1)).one * phi m (ring (2 * m + 1 + 1)).one + -1 * (phi m n * phi m n)) * chi m a
    lib_int
  show Z.mul 2 (sumK Z _ (L m)) = _
  rw [mul_sumK, sumK_ext Z _ _ pt, sumK_add, ← mul_sumK, ← mul_sumK, sum_chi_sq m hpr,
    show sumK Z (chi m) (L m) = 0 from chi_sum m hpr]
  show (phi m (ring (2 * m + 1 + 1)).one * phi m (ring (2 * m + 1 + 1)).one + phi m n * phi m n) * (P m + -1)
    + (phi m (ring (2 * m + 1 + 1)).one * phi m (ring (2 * m + 1 + 1)).one + -1 * (phi m n * phi m n)) * 0 = _
  lib_int

end JacobClass

#print axioms JacobClass.z01
#print axioms JacobClass.chi_cases
#print axioms JacobClass.chi_pw_one
#print axioms JacobClass.chi_ne_zero
#print axioms JacobClass.chi_sq_val
#print axioms JacobClass.chi_iv
#print axioms JacobClass.square_of
#print axioms JacobClass.phi_class
#print axioms JacobClass.sum_chi_sq
#print axioms JacobClass.grouped
