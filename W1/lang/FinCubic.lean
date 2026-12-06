/-
  lang/FinCubic — T43, cycle 81: cubic Jacobsthal sums ψ(a) = Σ_x χ(x³ + a) over any finite field (ports of CubicJacob
  and CubicMoment): ψ(a t³) = χ(t) ψ(a), Σ χψ = 0, and Σ ψ² = 2q(q − 1) when F has a primitive cube root of unity.

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.FinDLog
import W1.lang.FinClass

namespace FinCubic

open YMChain FiniteRecChain FinField FinConic FinMoment

theorem cube_factor {R : Type} [DecidableEq R] (F : FF R) (y : R) :
    F.K.mul (F.K.add y (F.K.neg F.K.one)) (F.K.add (F.K.add (F.K.mul y y) y) F.K.one)
      = F.K.add (F.K.mul (F.K.mul y y) y) (F.K.neg F.K.one) := by lib_ring

variable {R : Type} [DecidableEq R] (F : FF R)

def cube (x : R) : R := F.K.mul x (F.K.mul x x)

def psi (a : R) : Int := sumK Z (fun x => chi F (F.K.add (cube F x) a)) F.els

theorem cube_mul (t x : R) : cube F (F.K.mul t x) = F.K.mul (cube F t) (cube F x) := by
  unfold cube; lib_ring

/-- **ψ(a t³) = χ(t) ψ(a).** -/
theorem psi_scale (a t : R)
    (ht : t ≠ F.K.zero) : psi F (F.K.mul a (cube F t)) = chi F t * psi F a := by
  have h := FinConic.reindex_mul F t ht (fun x => chi F (F.K.add (cube F x) (F.K.mul a (cube F t))))
  show sumK Z _ F.els = _
  rw [← h]
  have pt : ∀ x, chi F (F.K.add (cube F (F.K.mul t x)) (F.K.mul a (cube F t)))
      = Z.mul (chi F t) (chi F (F.K.add (cube F x) a)) := fun x => by
    have e : F.K.add (cube F (F.K.mul t x)) (F.K.mul a (cube F t)) = F.K.mul (cube F t) (F.K.add (cube F x) a) := by
      unfold cube; lib_ring
    rw [e, chi_mul F, show cube F t = F.K.mul t (F.K.mul t t) from rfl, FinConic.chi_cube F]
    rfl
  rw [sumK_ext Z _ _ pt, ← mul_sumK]
  rfl

theorem chi_psi_const (a t : R)
    (ht : t ≠ F.K.zero) : chi F (F.K.mul a (cube F t)) * psi F (F.K.mul a (cube F t)) = chi F a * psi F a := by
  rw [psi_scale F a t ht, chi_mul F, show cube F t = F.K.mul t (F.K.mul t t) from rfl, FinConic.chi_cube F]
  have := FinClass.chi_sq_val F t ht
  calc chi F a * chi F t * (chi F t * psi F a) = (chi F t * chi F t) * (chi F a * psi F a) := by lib_int
    _ = chi F a * psi F a := by rw [this]; lib_int

theorem psi_sq_const (a t : R)
    (ht : t ≠ F.K.zero) : psi F (F.K.mul a (cube F t)) * psi F (F.K.mul a (cube F t)) = psi F a * psi F a := by
  rw [psi_scale F a t ht]
  have := FinClass.chi_sq_val F t ht
  calc chi F t * psi F a * (chi F t * psi F a) = (chi F t * chi F t) * (psi F a * psi F a) := by lib_int
    _ = psi F a * psi F a := by rw [this]; lib_int

/-- **Σ_a χ(a) ψ(a) = 0.** -/
theorem twisted :
    sumK Z (fun a => chi F a * psi F a) F.els = 0 := by
  have e1 : ∀ a, chi F a * psi F a = sumK Z (fun x => chi F (F.K.mul (F.K.add a F.K.zero) (F.K.add a (cube F x)))) F.els :=
    fun a => by
      show Z.mul (chi F a) (sumK Z _ F.els) = _
      rw [mul_sumK]
      apply sumK_ext
      intro x
      show chi F a * chi F (F.K.add (cube F x) a) = _
      rw [← chi_mul F]
      have : F.K.mul a (F.K.add (cube F x) a) = F.K.mul (F.K.add a F.K.zero) (F.K.add a (cube F x)) := by lib_ring
      rw [this]
  rw [sumK_ext Z _ _ e1, sumK_swap, sumK_ext Z _ _ (fun x => FinMoment.inner F F.K.zero (cube F x))]
  -- Σ_x (−1 + p δ(0, x³)) = −p + p · 1
  have hd : ∀ x, delta Z F.K.zero (cube F x) = delta Z x F.K.zero := fun x => by
    by_cases hx : x = F.K.zero
    · rw [hx, show cube F F.K.zero = F.K.zero by unfold cube; rw [DetChain.zero_mul'], FinMoment.delta_one _ _ rfl]
    · have hc : F.K.zero ≠ cube F x := fun e => by
        have h0 : F.K.mul x (F.K.mul x x) = F.K.zero := e.symm
        cases F.nozd _ _ h0 with
        | inl h => exact hx h
        | inr h =>
          cases F.nozd _ _ h with
          | inl h' => exact hx h'
          | inr h' => exact hx h'
      rw [FinMoment.delta_zero _ _ hc, FinMoment.delta_zero _ _ hx]
  have pt : ∀ x, -1 + PP F * delta Z F.K.zero (cube F x) = Z.add (-1) (Z.mul (PP F) (delta Z x F.K.zero)) := fun x => by
    rw [hd]; rfl
  rw [sumK_ext Z _ _ pt, sumK_add, ← mul_sumK, show sumK Z (fun x => delta Z x F.K.zero) F.els = 1 from F.comp F.K.zero]
  have : sumK Z (fun _ => (-1 : Int)) F.els = -1 * PP F := by
    rw [← FinMoment.sum_one F]
    show _ = Z.mul (-1) (sumK Z (fun _ => (1 : Int)) F.els)
    rw [mul_sumK]
    rfl
  rw [this]
  show -1 * PP F + PP F * 1 = 0
  lib_int



theorem omega_rel (w : R)
    (hw1 : w ≠ F.K.one) (hw3 : cube F w = F.K.one) : F.K.add (F.K.add (F.K.mul w w) w) F.K.one = F.K.zero := by
  have hc := cube_factor F w
  have : F.K.mul (F.K.mul w w) w = cube F w := by unfold cube; lib_ring
  rw [this, hw3, F.K.add_neg] at hc
  cases F.nozd _ _ hc with
  | inl h => exact absurd (FinMoment.eq_of_sub_zero F w F.K.one h) hw1
  | inr h => exact h

theorem factor3 (z w : R) (hs : F.K.add (F.K.add (F.K.mul w w) w) F.K.one = F.K.zero)
    (hw3 : cube F w = F.K.one) :
    F.K.mul (F.K.mul (F.K.add z (F.K.neg F.K.one)) (F.K.add z (F.K.neg w))) (F.K.add z (F.K.neg (F.K.mul w w)))
      = F.K.add (cube F z) (F.K.neg F.K.one) := by
  have e : F.K.mul (F.K.mul (F.K.add z (F.K.neg F.K.one)) (F.K.add z (F.K.neg w))) (F.K.add z (F.K.neg (F.K.mul w w)))
      = F.K.add (F.K.add (F.K.add (cube F z) (F.K.neg (F.K.mul (F.K.add (F.K.add (F.K.mul w w) w) F.K.one) (F.K.mul z z))))
          (F.K.mul (F.K.mul w (F.K.add (F.K.add (F.K.mul w w) w) F.K.one)) z)) (F.K.neg (cube F w)) := by
    unfold cube; lib_ring
  rw [e, hs, hw3, DetChain.zero_mul', DetChain.mul_zero, DetChain.zero_mul']
  have : F.K.neg F.K.zero = F.K.zero := (DetChain.neg_unique F.K _ _ (F.K.zero_add F.K.zero)).symm
  rw [this, DetChain.add_zero', DetChain.add_zero']

theorem cube_zero : cube F F.K.zero = F.K.zero := by unfold cube; rw [DetChain.zero_mul']

theorem roots (z w : R)
    (hs : F.K.add (F.K.add (F.K.mul w w) w) F.K.one = F.K.zero) (hw3 : cube F w = F.K.one) (hz : cube F z = F.K.one) :
    z = F.K.one ∨ z = w ∨ z = F.K.mul w w := by
  have h := factor3 F z w hs hw3
  rw [hz, F.K.add_neg] at h
  cases F.nozd _ _ h with
  | inl h1 =>
    cases F.nozd _ _ h1 with
    | inl h2 => exact Or.inl (FinMoment.eq_of_sub_zero F _ _ h2)
    | inr h2 => exact Or.inr (Or.inl (FinMoment.eq_of_sub_zero F _ _ h2))
  | inr h1 => exact Or.inr (Or.inr (FinMoment.eq_of_sub_zero F _ _ h1))

theorem w_ne_ww (w : R)
    (hw1 : w ≠ F.K.one) (hw3 : cube F w = F.K.one) : w ≠ F.K.mul w w := fun e => by
  have h : F.K.mul w (F.K.add w (F.K.neg F.K.one)) = F.K.zero := by
    have : F.K.mul w (F.K.add w (F.K.neg F.K.one)) = F.K.add (F.K.mul w w) (F.K.neg w) := by lib_ring
    rw [this, ← e, F.K.add_neg]
  cases F.nozd _ _ h with
  | inl h0 => rw [h0, cube_zero] at hw3; exact FinConic.one_ne_zero F hw3.symm
  | inr h1 => exact hw1 (FinMoment.eq_of_sub_zero F _ _ h1)

theorem one_ne_ww (w : R) (hw1 : w ≠ F.K.one) (hw3 : cube F w = F.K.one) : F.K.one ≠ F.K.mul w w :=
  fun e => hw1 (by
    have : cube F w = F.K.mul w (F.K.mul w w) := rfl
    rw [← e, F.K.mul_comm, F.K.one_mul] at this
    exact this.symm.trans hw3)

theorem cube_ww (w : R) (hw3 : cube F w = F.K.one) : cube F (F.K.mul w w) = F.K.one := by
  have : cube F (F.K.mul w w) = F.K.mul (cube F w) (cube F w) := by unfold cube; lib_ring
  rw [this, hw3, F.K.one_mul]

theorem cube_one : cube F F.K.one = F.K.one := by unfold cube; rw [F.K.one_mul, F.K.one_mul]

/-- **Exactly three cube roots of unity.** -/
theorem count_roots (w : R)
    (hw1 : w ≠ F.K.one) (hw3 : cube F w = F.K.one) :
    sumK Z (fun z => delta Z (cube F z) F.K.one) F.els = 3 := by
  have hs := omega_rel F w hw1 hw3
  have d1 := w_ne_ww F w hw1 hw3
  have d2 := one_ne_ww F w hw1 hw3
  have pt : ∀ z, delta Z (cube F z) F.K.one
      = Z.add (delta Z z F.K.one) (Z.add (delta Z z w) (delta Z z (F.K.mul w w))) := fun z => by
    by_cases h1 : z = F.K.one
    · rw [h1, cube_one, FinMoment.delta_one _ _ rfl, FinMoment.delta_zero _ _ (fun e => hw1 e.symm),
        FinMoment.delta_zero _ _ d2]; rfl
    by_cases h2 : z = w
    · rw [h2, hw3, FinMoment.delta_one _ _ rfl, FinMoment.delta_zero _ _ hw1, FinMoment.delta_one _ _ rfl, FinMoment.delta_zero _ _ d1]; rfl
    by_cases h3 : z = F.K.mul w w
    · rw [h3, cube_ww F w hw3, FinMoment.delta_one _ _ rfl, FinMoment.delta_zero _ _ (fun e => d2 e.symm),
        FinMoment.delta_zero _ _ (fun e => d1 e.symm), FinMoment.delta_one _ _ rfl]; rfl
    · have hc : cube F z ≠ F.K.one := fun e => by
        cases roots F z w hs hw3 e with
        | inl h => exact h1 h
        | inr h => cases h with
          | inl h => exact h2 h
          | inr h => exact h3 h
      rw [FinMoment.delta_zero _ _ hc, FinMoment.delta_zero _ _ h1, FinMoment.delta_zero _ _ h2, FinMoment.delta_zero _ _ h3]; rfl
  rw [sumK_ext Z _ _ pt, sumK_add, sumK_add,
    show sumK Z (fun z => delta Z z F.K.one) F.els = 1 from F.comp F.K.one,
    show sumK Z (fun z => delta Z z w) F.els = 1 from F.comp w,
    show sumK Z (fun z => delta Z z (F.K.mul w w)) F.els = 1 from F.comp _]
  rfl

theorem cube_ne_zero (x : R)
    (hx : x ≠ F.K.zero) : cube F x ≠ F.K.zero := fun e => by
  cases F.nozd _ _ e with
  | inl h => exact hx h
  | inr h =>
    cases F.nozd _ _ h with
    | inl h' => exact hx h'
    | inr h' => exact hx h'

theorem count_x (w : R)
    (hw1 : w ≠ F.K.one) (hw3 : cube F w = F.K.one) (x : R) :
    sumK Z (fun y => delta Z (cube F x) (cube F y)) F.els = 3 + -2 * delta Z x F.K.zero := by
  by_cases hx : x = F.K.zero
  · rw [hx, cube_zero, FinMoment.delta_one _ _ rfl]
    have pt : ∀ y, delta Z F.K.zero (cube F y) = delta Z y F.K.zero := fun y => by
      by_cases hy : y = F.K.zero
      · rw [hy, cube_zero, FinMoment.delta_one _ _ rfl]
      · rw [FinMoment.delta_zero _ _ (fun e => cube_ne_zero F y hy e.symm), FinMoment.delta_zero _ _ hy]
    rw [sumK_ext Z _ _ pt, show sumK Z (fun y => delta Z y F.K.zero) F.els = 1 from F.comp F.K.zero]
    rfl
  · rw [FinMoment.delta_zero _ _ hx, ← FinConic.reindex_mul F x hx (fun y => delta Z (cube F x) (cube F y))]
    have pt : ∀ z, delta Z (cube F x) (cube F (F.K.mul x z)) = delta Z (cube F z) F.K.one := fun z => by
      rw [cube_mul]
      by_cases hz : cube F z = F.K.one
      · rw [hz, F.K.mul_comm, F.K.one_mul, FinMoment.delta_one _ _ rfl, FinMoment.delta_one _ _ rfl]
      · have hne : cube F x ≠ F.K.mul (cube F x) (cube F z) := fun e => by
          have h0 : F.K.mul (cube F x) (F.K.add (cube F z) (F.K.neg F.K.one)) = F.K.zero := by
            have : F.K.mul (cube F x) (F.K.add (cube F z) (F.K.neg F.K.one))
                = F.K.add (F.K.mul (cube F x) (cube F z)) (F.K.neg (cube F x)) := by lib_ring
            rw [this, ← e, F.K.add_neg]
          cases F.nozd _ _ h0 with
          | inl h => exact cube_ne_zero F x hx h
          | inr h => exact hz (FinMoment.eq_of_sub_zero F _ _ h)
        rw [FinMoment.delta_zero _ _ hne, FinMoment.delta_zero _ _ hz]
    rw [sumK_ext Z _ _ pt, count_roots F w hw1 hw3]
    rfl

/-- **Σ_a ψ(a)² = 2p(p − 1)** for p ≡ 1 (mod 3). -/
theorem moment_c (w : R)
    (hw1 : w ≠ F.K.one) (hw3 : cube F w = F.K.one) :
    sumK Z (fun a => psi F a * psi F a) F.els = 2 * PP F * (PP F + -1) := by
  have e1 : ∀ a, psi F a * psi F a = sumK Z (fun x => sumK Z (fun y =>
      chi F (F.K.add (cube F x) a) * chi F (F.K.add (cube F y) a)) F.els) F.els := fun a => by
    show Z.mul (sumK Z _ F.els) (sumK Z _ F.els) = _
    rw [sumK_mul]
    exact sumK_ext Z _ _ (fun x => mul_sumK Z _ _ F.els) _
  rw [sumK_ext Z _ _ e1, sumK_swap]
  have e2 : ∀ x, sumK Z (fun a => sumK Z (fun y =>
      chi F (F.K.add (cube F x) a) * chi F (F.K.add (cube F y) a)) F.els) F.els
      = Z.add (Z.mul (-1) (PP F)) (Z.mul (PP F) (3 + -2 * delta Z x F.K.zero)) := fun x => by
    rw [sumK_swap]
    have e3 : ∀ y, sumK Z (fun a => chi F (F.K.add (cube F x) a) * chi F (F.K.add (cube F y) a)) F.els
        = Z.add (-1) (Z.mul (PP F) (delta Z (cube F x) (cube F y))) := fun y => by
      have pt : ∀ a, chi F (F.K.add (cube F x) a) * chi F (F.K.add (cube F y) a)
          = chi F (F.K.mul (F.K.add a (cube F x)) (F.K.add a (cube F y))) := fun a => by
        rw [← chi_mul F, F.K.add_comm (cube F x), F.K.add_comm (cube F y)]
      rw [sumK_ext Z _ _ pt, FinMoment.inner F]
      rfl
    rw [sumK_ext Z _ _ e3, sumK_add, ← mul_sumK, count_x F w hw1 hw3 x]
    have : sumK Z (fun _ => (-1 : Int)) F.els = Z.mul (-1) (PP F) := by
      rw [← FinMoment.sum_one F, mul_sumK]; rfl
    rw [this]
  rw [sumK_ext Z _ _ e2, sumK_add, ← mul_sumK]
  have hs : sumK Z (fun x => Z.mul (PP F) (3 + -2 * delta Z x F.K.zero)) F.els = PP F * (3 * PP F + -2) := by
    rw [← mul_sumK]
    have pt : ∀ x, (3 : Int) + -2 * delta Z x F.K.zero = Z.add 3 (Z.mul (-2) (delta Z x F.K.zero)) := fun _ => rfl
    rw [sumK_ext Z _ _ pt, sumK_add, ← mul_sumK, show sumK Z (fun x => delta Z x F.K.zero) F.els = 1 from F.comp F.K.zero]
    have : sumK Z (fun _ => (3 : Int)) F.els = 3 * PP F := by
      rw [← FinMoment.sum_one F]
      show _ = Z.mul 3 (sumK Z (fun _ => (1 : Int)) F.els)
      rw [mul_sumK]; rfl
    rw [this]
    show PP F * (3 * PP F + -2 * 1) = _
    lib_int
  rw [hs]
  have h1 : sumK Z (fun _ => PP F) F.els = Z.mul (PP F) (sumK Z (fun _ => (1 : Int)) F.els) := by
    rw [mul_sumK]
    exact sumK_ext Z _ _ (fun _ => by show PP F = PP F * 1; lib_int) _
  rw [h1, sum_one]
  show -1 * (PP F * PP F) + PP F * (3 * PP F + -2) = _
  lib_int

end FinCubic

#print axioms FinCubic.cube_factor
#print axioms FinCubic.cube_mul
#print axioms FinCubic.psi_scale
#print axioms FinCubic.chi_psi_const
#print axioms FinCubic.psi_sq_const
#print axioms FinCubic.twisted
#print axioms FinCubic.omega_rel
#print axioms FinCubic.factor3
#print axioms FinCubic.cube_zero
#print axioms FinCubic.roots
#print axioms FinCubic.w_ne_ww
#print axioms FinCubic.one_ne_ww
#print axioms FinCubic.cube_ww
#print axioms FinCubic.cube_one
#print axioms FinCubic.count_roots
#print axioms FinCubic.cube_ne_zero
#print axioms FinCubic.count_x
#print axioms FinCubic.moment_c
