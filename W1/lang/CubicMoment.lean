/-
  lang/CubicMoment — T43, cycle 51: Σ_a ψ(a)² = 2p(p − 1) for p ≡ 1 (mod 3), ψ(a) = Σ_x χ(x³ + a).

  p = 2m + 3 with 3 | p − 1; ω ≠ 1 with ω³ = 1 (CycloSplit).
    omega_rel        ω² + ω + 1 = 0
    cube_roots       z³ = 1 ⇔ z ∈ {1, ω, ω²}, three distinct roots
    count_roots      Σ_z δ(1, z³) = 3
    count_x          x ≠ 0 ⇒ Σ_y δ(x³, y³) = 3;  x = 0 ⇒ 1
    moment_c         Σ_a ψ(a)² = 2p(p − 1)
  With CubicJacob (Σ χψ = 0, constancy on cubic classes): A₀² + A₁² + A₂² = 6p and A₀ − A₁ + A₂ = 0 (next).

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.CubicJacob
import W1.lang.Eisen

namespace CubicMoment

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Jacobsthal JacobMoment CubicJacob

variable (m : Nat)

theorem omega_rel (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (w : Zp (2 * m + 1 + 1))
    (hw1 : w ≠ (ring (2 * m + 1 + 1)).one) (hw3 : cube m w = (ring (2 * m + 1 + 1)).one) : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul w w) w) (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).zero := by
  have hc := Eisen.cube_factor (2 * m + 1) w
  have : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w w) w = cube m w := by unfold cube; lib_ring
  rw [this, hw3, (ring (2 * m + 1 + 1)).add_neg] at hc
  cases nozd (2 * m + 1) hpr _ _ hc with
  | inl h => exact absurd (Eisen.eq_of_sub_zero (2 * m + 1) w (ring (2 * m + 1 + 1)).one h) hw1
  | inr h => exact h

theorem factor3 (z w : Zp (2 * m + 1 + 1)) (hs : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul w w) w) (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).zero)
    (hw3 : cube m w = (ring (2 * m + 1 + 1)).one) :
    (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add z ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add z ((ring (2 * m + 1 + 1)).neg w))) ((ring (2 * m + 1 + 1)).add z ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul w w)))
      = (ring (2 * m + 1 + 1)).add (cube m z) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
  have e : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add z ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add z ((ring (2 * m + 1 + 1)).neg w))) ((ring (2 * m + 1 + 1)).add z ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul w w)))
      = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (cube m z) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul w w) w) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul z z))))
          ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul w w) w) (ring (2 * m + 1 + 1)).one)) z)) ((ring (2 * m + 1 + 1)).neg (cube m w)) := by
    unfold cube; lib_ring
  rw [e, hs, hw3, DetChain.zero_mul', DetChain.mul_zero, DetChain.zero_mul']
  have : (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero := (DetChain.neg_unique (ring (2 * m + 1 + 1)) _ _ ((ring (2 * m + 1 + 1)).zero_add (ring (2 * m + 1 + 1)).zero)).symm
  rw [this, DetChain.add_zero', DetChain.add_zero']

theorem cube_zero : cube m (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero := by unfold cube; rw [DetChain.zero_mul']

theorem roots (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (z w : Zp (2 * m + 1 + 1))
    (hs : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul w w) w) (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).zero) (hw3 : cube m w = (ring (2 * m + 1 + 1)).one) (hz : cube m z = (ring (2 * m + 1 + 1)).one) :
    z = (ring (2 * m + 1 + 1)).one ∨ z = w ∨ z = (ring (2 * m + 1 + 1)).mul w w := by
  have h := factor3 m z w hs hw3
  rw [hz, (ring (2 * m + 1 + 1)).add_neg] at h
  cases nozd (2 * m + 1) hpr _ _ h with
  | inl h1 =>
    cases nozd (2 * m + 1) hpr _ _ h1 with
    | inl h2 => exact Or.inl (Eisen.eq_of_sub_zero (2 * m + 1) _ _ h2)
    | inr h2 => exact Or.inr (Or.inl (Eisen.eq_of_sub_zero (2 * m + 1) _ _ h2))
  | inr h1 => exact Or.inr (Or.inr (Eisen.eq_of_sub_zero (2 * m + 1) _ _ h1))

theorem w_ne_ww (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (w : Zp (2 * m + 1 + 1))
    (hw1 : w ≠ (ring (2 * m + 1 + 1)).one) (hw3 : cube m w = (ring (2 * m + 1 + 1)).one) : w ≠ (ring (2 * m + 1 + 1)).mul w w := fun e => by
  have h : (ring (2 * m + 1 + 1)).mul w ((ring (2 * m + 1 + 1)).add w ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by
    have : (ring (2 * m + 1 + 1)).mul w ((ring (2 * m + 1 + 1)).add w ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul w w) ((ring (2 * m + 1 + 1)).neg w) := by lib_ring
    rw [this, ← e, (ring (2 * m + 1 + 1)).add_neg]
  cases nozd (2 * m + 1) hpr _ _ h with
  | inl h0 => rw [h0, cube_zero] at hw3; exact PowerSum.one_ne_zero' (2 * m + 1) hw3.symm
  | inr h1 => exact hw1 (Eisen.eq_of_sub_zero (2 * m + 1) _ _ h1)

theorem one_ne_ww (w : Zp (2 * m + 1 + 1)) (hw1 : w ≠ (ring (2 * m + 1 + 1)).one) (hw3 : cube m w = (ring (2 * m + 1 + 1)).one) : (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).mul w w :=
  fun e => hw1 (by
    have : cube m w = (ring (2 * m + 1 + 1)).mul w ((ring (2 * m + 1 + 1)).mul w w) := rfl
    rw [← e, (ring (2 * m + 1 + 1)).mul_comm, (ring (2 * m + 1 + 1)).one_mul] at this
    exact this.symm.trans hw3)

theorem cube_ww (w : Zp (2 * m + 1 + 1)) (hw3 : cube m w = (ring (2 * m + 1 + 1)).one) : cube m ((ring (2 * m + 1 + 1)).mul w w) = (ring (2 * m + 1 + 1)).one := by
  have : cube m ((ring (2 * m + 1 + 1)).mul w w) = (ring (2 * m + 1 + 1)).mul (cube m w) (cube m w) := by unfold cube; lib_ring
  rw [this, hw3, (ring (2 * m + 1 + 1)).one_mul]

theorem cube_one : cube m (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).one := by unfold cube; rw [(ring (2 * m + 1 + 1)).one_mul, (ring (2 * m + 1 + 1)).one_mul]

/-- **Exactly three cube roots of unity.** -/
theorem count_roots (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (w : Zp (2 * m + 1 + 1))
    (hw1 : w ≠ (ring (2 * m + 1 + 1)).one) (hw3 : cube m w = (ring (2 * m + 1 + 1)).one) :
    sumK Z (fun z => delta Z (cube m z) (ring (2 * m + 1 + 1)).one) (L m) = 3 := by
  have hs := omega_rel m hpr w hw1 hw3
  have d1 := w_ne_ww m hpr w hw1 hw3
  have d2 := one_ne_ww m w hw1 hw3
  have pt : ∀ z, delta Z (cube m z) (ring (2 * m + 1 + 1)).one
      = Z.add (delta Z z (ring (2 * m + 1 + 1)).one) (Z.add (delta Z z w) (delta Z z ((ring (2 * m + 1 + 1)).mul w w))) := fun z => by
    by_cases h1 : z = (ring (2 * m + 1 + 1)).one
    · rw [h1, cube_one, delta_one m _ _ rfl, delta_zero m _ _ (fun e => hw1 e.symm),
        delta_zero m _ _ d2]; rfl
    by_cases h2 : z = w
    · rw [h2, hw3, delta_one m _ _ rfl, delta_zero m _ _ hw1, delta_one m _ _ rfl, delta_zero m _ _ d1]; rfl
    by_cases h3 : z = (ring (2 * m + 1 + 1)).mul w w
    · rw [h3, cube_ww m w hw3, delta_one m _ _ rfl, delta_zero m _ _ (fun e => d2 e.symm),
        delta_zero m _ _ (fun e => d1 e.symm), delta_one m _ _ rfl]; rfl
    · have hc : cube m z ≠ (ring (2 * m + 1 + 1)).one := fun e => by
        cases roots m hpr z w hs hw3 e with
        | inl h => exact h1 h
        | inr h => cases h with
          | inl h => exact h2 h
          | inr h => exact h3 h
      rw [delta_zero m _ _ hc, delta_zero m _ _ h1, delta_zero m _ _ h2, delta_zero m _ _ h3]; rfl
  rw [sumK_ext Z _ _ pt, sumK_add, sumK_add,
    show sumK Z (fun z => delta Z z (ring (2 * m + 1 + 1)).one) (L m) = 1 from compL m (ring (2 * m + 1 + 1)).one,
    show sumK Z (fun z => delta Z z w) (L m) = 1 from compL m w,
    show sumK Z (fun z => delta Z z ((ring (2 * m + 1 + 1)).mul w w)) (L m) = 1 from compL m _]
  rfl

theorem cube_ne_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1))
    (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : cube m x ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  cases nozd (2 * m + 1) hpr _ _ e with
  | inl h => exact hx h
  | inr h =>
    cases nozd (2 * m + 1) hpr _ _ h with
    | inl h' => exact hx h'
    | inr h' => exact hx h'

theorem count_x (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (w : Zp (2 * m + 1 + 1))
    (hw1 : w ≠ (ring (2 * m + 1 + 1)).one) (hw3 : cube m w = (ring (2 * m + 1 + 1)).one) (x : Zp (2 * m + 1 + 1)) :
    sumK Z (fun y => delta Z (cube m x) (cube m y)) (L m) = 3 + -2 * delta Z x (ring (2 * m + 1 + 1)).zero := by
  by_cases hx : x = (ring (2 * m + 1 + 1)).zero
  · rw [hx, cube_zero, delta_one m _ _ rfl]
    have pt : ∀ y, delta Z (ring (2 * m + 1 + 1)).zero (cube m y) = delta Z y (ring (2 * m + 1 + 1)).zero := fun y => by
      by_cases hy : y = (ring (2 * m + 1 + 1)).zero
      · rw [hy, cube_zero, delta_one m _ _ rfl]
      · rw [delta_zero m _ _ (fun e => cube_ne_zero m hpr y hy e.symm), delta_zero m _ _ hy]
    rw [sumK_ext Z _ _ pt, show sumK Z (fun y => delta Z y (ring (2 * m + 1 + 1)).zero) (L m) = 1 from compL m (ring (2 * m + 1 + 1)).zero]
    rfl
  · rw [delta_zero m _ _ hx, ← Jacobsthal.reindex_mul m hpr x hx (fun y => delta Z (cube m x) (cube m y))]
    have pt : ∀ z, delta Z (cube m x) (cube m ((ring (2 * m + 1 + 1)).mul x z)) = delta Z (cube m z) (ring (2 * m + 1 + 1)).one := fun z => by
      rw [cube_mul]
      by_cases hz : cube m z = (ring (2 * m + 1 + 1)).one
      · rw [hz, (ring (2 * m + 1 + 1)).mul_comm, (ring (2 * m + 1 + 1)).one_mul, delta_one m _ _ rfl, delta_one m _ _ rfl]
      · have hne : cube m x ≠ (ring (2 * m + 1 + 1)).mul (cube m x) (cube m z) := fun e => by
          have h0 : (ring (2 * m + 1 + 1)).mul (cube m x) ((ring (2 * m + 1 + 1)).add (cube m z) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by
            have : (ring (2 * m + 1 + 1)).mul (cube m x) ((ring (2 * m + 1 + 1)).add (cube m z) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))
                = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (cube m x) (cube m z)) ((ring (2 * m + 1 + 1)).neg (cube m x)) := by lib_ring
            rw [this, ← e, (ring (2 * m + 1 + 1)).add_neg]
          cases nozd (2 * m + 1) hpr _ _ h0 with
          | inl h => exact cube_ne_zero m hpr x hx h
          | inr h => exact hz (Eisen.eq_of_sub_zero (2 * m + 1) _ _ h)
        rw [delta_zero m _ _ hne, delta_zero m _ _ hz]
    rw [sumK_ext Z _ _ pt, count_roots m hpr w hw1 hw3]
    rfl

/-- **Σ_a ψ(a)² = 2p(p − 1)** for p ≡ 1 (mod 3). -/
theorem moment_c (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (w : Zp (2 * m + 1 + 1))
    (hw1 : w ≠ (ring (2 * m + 1 + 1)).one) (hw3 : cube m w = (ring (2 * m + 1 + 1)).one) :
    sumK Z (fun a => psi m a * psi m a) (L m) = 2 * P m * (P m + -1) := by
  have e1 : ∀ a, psi m a * psi m a = sumK Z (fun x => sumK Z (fun y =>
      chi m ((ring (2 * m + 1 + 1)).add (cube m x) a) * chi m ((ring (2 * m + 1 + 1)).add (cube m y) a)) (L m)) (L m) := fun a => by
    show Z.mul (sumK Z _ (L m)) (sumK Z _ (L m)) = _
    rw [sumK_mul]
    exact sumK_ext Z _ _ (fun x => mul_sumK Z _ _ (L m)) _
  rw [sumK_ext Z _ _ e1, sumK_swap]
  have e2 : ∀ x, sumK Z (fun a => sumK Z (fun y =>
      chi m ((ring (2 * m + 1 + 1)).add (cube m x) a) * chi m ((ring (2 * m + 1 + 1)).add (cube m y) a)) (L m)) (L m)
      = Z.add (Z.mul (-1) (P m)) (Z.mul (P m) (3 + -2 * delta Z x (ring (2 * m + 1 + 1)).zero)) := fun x => by
    rw [sumK_swap]
    have e3 : ∀ y, sumK Z (fun a => chi m ((ring (2 * m + 1 + 1)).add (cube m x) a) * chi m ((ring (2 * m + 1 + 1)).add (cube m y) a)) (L m)
        = Z.add (-1) (Z.mul (P m) (delta Z (cube m x) (cube m y))) := fun y => by
      have pt : ∀ a, chi m ((ring (2 * m + 1 + 1)).add (cube m x) a) * chi m ((ring (2 * m + 1 + 1)).add (cube m y) a)
          = chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add a (cube m x)) ((ring (2 * m + 1 + 1)).add a (cube m y))) := fun a => by
        rw [← chi_mul m hpr, (ring (2 * m + 1 + 1)).add_comm (cube m x), (ring (2 * m + 1 + 1)).add_comm (cube m y)]
      rw [sumK_ext Z _ _ pt, inner m hpr]
      rfl
    rw [sumK_ext Z _ _ e3, sumK_add, ← mul_sumK, count_x m hpr w hw1 hw3 x]
    have : sumK Z (fun _ => (-1 : Int)) (L m) = Z.mul (-1) (P m) := by
      rw [← sum_one m, mul_sumK]; rfl
    rw [this]
  rw [sumK_ext Z _ _ e2, sumK_add, ← mul_sumK]
  have hs : sumK Z (fun x => Z.mul (P m) (3 + -2 * delta Z x (ring (2 * m + 1 + 1)).zero)) (L m) = P m * (3 * P m + -2) := by
    rw [← mul_sumK]
    have pt : ∀ x, (3 : Int) + -2 * delta Z x (ring (2 * m + 1 + 1)).zero = Z.add 3 (Z.mul (-2) (delta Z x (ring (2 * m + 1 + 1)).zero)) := fun _ => rfl
    rw [sumK_ext Z _ _ pt, sumK_add, ← mul_sumK, show sumK Z (fun x => delta Z x (ring (2 * m + 1 + 1)).zero) (L m) = 1 from compL m (ring (2 * m + 1 + 1)).zero]
    have : sumK Z (fun _ => (3 : Int)) (L m) = 3 * P m := by
      rw [← sum_one m]
      show _ = Z.mul 3 (sumK Z (fun _ => (1 : Int)) (L m))
      rw [mul_sumK]; rfl
    rw [this]
    show P m * (3 * P m + -2 * 1) = _
    lib_int
  rw [hs]
  have h1 : sumK Z (fun _ => P m) (L m) = Z.mul (P m) (sumK Z (fun _ => (1 : Int)) (L m)) := by
    rw [mul_sumK]
    exact sumK_ext Z _ _ (fun _ => by show P m = P m * 1; lib_int) _
  rw [h1, sum_one]
  show -1 * (P m * P m) + P m * (3 * P m + -2) = _
  lib_int

end CubicMoment

#print axioms CubicMoment.omega_rel
#print axioms CubicMoment.factor3
#print axioms CubicMoment.cube_zero
#print axioms CubicMoment.roots
#print axioms CubicMoment.w_ne_ww
#print axioms CubicMoment.one_ne_ww
#print axioms CubicMoment.cube_ww
#print axioms CubicMoment.cube_one
#print axioms CubicMoment.count_roots
#print axioms CubicMoment.cube_ne_zero
#print axioms CubicMoment.count_x
#print axioms CubicMoment.moment_c
