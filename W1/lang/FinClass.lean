/-
  lang/FinClass — T43, cycle 67: Jacobsthal sums on square classes over any finite field (port of JacobClass):
    2 Σ_a φ(a)² = (q − 1)(φ(1)² + φ(n)²).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.FinMoment

namespace FinClass

open YMChain FiniteRecChain FinField FinConic FinMoment

variable {R : Type} [DecidableEq R] (F : FF R)

theorem z01 : (0 : Int) ≠ 1 := fun e => Nat.noConfusion (Int.ofNat.inj e)

theorem chi_cases (x : R) : chi F x = 0 ∨ chi F x = 1 ∨ chi F x = -1 := by
  unfold chi
  by_cases h0 : x = F.K.zero
  · rw [ite_pos' _ _ h0]; exact Or.inl rfl
  · rw [ite_neg' _ _ h0]
    by_cases h1 : Frobenius.pw F.K x F.h = F.K.one
    · rw [ite_pos' _ _ h1]; exact Or.inr (Or.inl rfl)
    · rw [ite_neg' _ _ h1]; exact Or.inr (Or.inr rfl)

theorem chi_pw_one (x : R) (h : chi F x = 1) : Frobenius.pw F.K x F.h = F.K.one := by
  unfold chi at h
  by_cases h0 : x = F.K.zero
  · rw [ite_pos' _ _ h0] at h; exact absurd h z01
  · rw [ite_neg' _ _ h0] at h
    by_cases h1 : Frobenius.pw F.K x F.h = F.K.one
    · exact h1
    · rw [ite_neg' _ _ h1] at h; exact absurd h (fun e => Int.noConfusion e)

theorem chi_ne_zero (x : R) (h : x ≠ F.K.zero) : chi F x ≠ 0 := by
  unfold chi
  rw [ite_neg' _ _ h]
  by_cases h1 : Frobenius.pw F.K x F.h = F.K.one
  · rw [ite_pos' _ _ h1]; exact fun e => z01 e.symm
  · rw [ite_neg' _ _ h1]; exact fun e => Int.noConfusion e

theorem chi_sq_val (t : R)
    (ht : t ≠ F.K.zero) : chi F t * chi F t = 1 := by
  rw [← chi_mul F]; exact chi_sq F t ht

theorem chi_iv (n : R)
    (hn : n ≠ F.K.zero) : chi F (F.iv n) = chi F n := by
  have h1 : chi F n * chi F (F.iv n) = 1 := by
    rw [← chi_mul F, F.K.mul_comm, F.iv_mul n hn, FinConic.chi_one F]
  have h2 := chi_sq_val F n hn
  -- c i = 1 and c c = 1 ⇒ i = c
  calc chi F (F.iv n) = (chi F n * chi F n) * chi F (F.iv n) := by rw [h2]; lib_int
    _ = chi F n * (chi F n * chi F (F.iv n)) := by lib_int
    _ = chi F n := by rw [h1]; lib_int

theorem square_of (a : R)
    (h : chi F a = 1) : ∃ t, t ≠ F.K.zero ∧ F.K.mul t t = a := by
  match F.euler_hard a (chi_pw_one F a h) with
  | ⟨t, ht⟩ =>
    refine ⟨t, fun e => ?_, ht⟩
    rw [e, DetChain.zero_mul'] at ht
    rw [← ht, chi_zero] at h
    exact z01 h

/-- **φ² on square classes.** -/
theorem phi_class (n : R)
    (hn0 : n ≠ F.K.zero) (hn : chi F n = -1) (a : R) :
    2 * (phi F a * phi F a) = phi F F.K.one * phi F F.K.one * (chi F a * chi F a + chi F a)
      + phi F n * phi F n * (chi F a * chi F a - chi F a) := by
  by_cases ha : a = F.K.zero
  · rw [ha, FinConic.phi_zero F, chi_zero]; lib_int
  cases chi_cases F a with
  | inl h0 => exact absurd h0 (chi_ne_zero F a ha)
  | inr h =>
    cases h with
    | inl h1 =>
      match square_of F a h1 with
      | ⟨t, ht0, ht⟩ =>
        have e : phi F a = chi F t * phi F F.K.one := by
          rw [← ht, ← FinConic.phi_scale F F.K.one t ht0, F.K.one_mul]
        rw [e, h1]
        have := chi_sq_val F t ht0
        calc 2 * (chi F t * phi F F.K.one * (chi F t * phi F F.K.one))
            = 2 * ((chi F t * chi F t) * (phi F F.K.one * phi F F.K.one)) := by lib_int
          _ = _ := by rw [this]; lib_int
    | inr hm =>
      have hq : chi F (F.K.mul a (F.iv n)) = 1 := by
        rw [chi_mul F, chi_iv F n hn0, hm, hn]; rfl
      match square_of F _ hq with
      | ⟨t, ht0, ht⟩ =>
        have ha' : a = F.K.mul n (F.K.mul t t) := by
          rw [ht, F.K.mul_comm a, ← F.K.mul_assoc, F.K.mul_comm n, F.iv_mul n hn0, F.K.one_mul]
        have e : phi F a = chi F t * phi F n := by rw [ha']; exact FinConic.phi_scale F n t ht0
        rw [e, hm]
        have := chi_sq_val F t ht0
        calc 2 * (chi F t * phi F n * (chi F t * phi F n))
            = 2 * ((chi F t * chi F t) * (phi F n * phi F n)) := by lib_int
          _ = _ := by rw [this]; lib_int

theorem sum_chi_sq :
    sumK Z (fun a => chi F a * chi F a) F.els = PP F + -1 := by
  have pt : ∀ a, chi F a * chi F a = Z.add 1 (Z.mul (-1) (delta Z a F.K.zero)) := fun a => by
    by_cases ha : a = F.K.zero
    · rw [ha, chi_zero, delta_one _ _ rfl]; rfl
    · rw [chi_sq_val F a ha, delta_zero _ _ ha]; rfl
  rw [sumK_ext Z _ _ pt, sumK_add, ← mul_sumK, sum_one, show sumK Z (fun x => delta Z x F.K.zero) F.els = 1 from F.comp F.K.zero]
  show PP F + -1 * 1 = PP F + -1
  lib_int

/-- **2 Σ_a φ(a)² = (p − 1)(φ(1)² + φ(n)²).** -/
theorem grouped (n : R)
    (hn0 : n ≠ F.K.zero) (hn : chi F n = -1) :
    2 * sumK Z (fun a => phi F a * phi F a) F.els
      = (PP F + -1) * (phi F F.K.one * phi F F.K.one + phi F n * phi F n) := by
  have pt : ∀ a, Z.mul 2 (phi F a * phi F a)
      = Z.add (Z.mul (phi F F.K.one * phi F F.K.one + phi F n * phi F n) (chi F a * chi F a))
          (Z.mul (phi F F.K.one * phi F F.K.one + -1 * (phi F n * phi F n)) (chi F a)) := fun a => by
    show 2 * (phi F a * phi F a) = _
    rw [phi_class F n hn0 hn a]
    show _ = (phi F F.K.one * phi F F.K.one + phi F n * phi F n) * (chi F a * chi F a)
      + (phi F F.K.one * phi F F.K.one + -1 * (phi F n * phi F n)) * chi F a
    lib_int
  show Z.mul 2 (sumK Z _ F.els) = _
  rw [mul_sumK, sumK_ext Z _ _ pt, sumK_add, ← mul_sumK, ← mul_sumK, sum_chi_sq F,
    show sumK Z (chi F) F.els = 0 from chi_sum F]
  show (phi F F.K.one * phi F F.K.one + phi F n * phi F n) * (PP F + -1)
    + (phi F F.K.one * phi F F.K.one + -1 * (phi F n * phi F n)) * 0 = _
  lib_int

end FinClass

#print axioms FinClass.z01
#print axioms FinClass.chi_cases
#print axioms FinClass.chi_pw_one
#print axioms FinClass.chi_ne_zero
#print axioms FinClass.chi_sq_val
#print axioms FinClass.chi_iv
#print axioms FinClass.square_of
#print axioms FinClass.phi_class
#print axioms FinClass.sum_chi_sq
#print axioms FinClass.grouped
