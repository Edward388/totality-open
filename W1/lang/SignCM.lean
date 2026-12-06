/-
  lang/SignCM — T43, cycle 56: y² = x³ − x, first pairing: Σ_x χ(x³ − x) = 4H − p + 3, H = #{x < −x : χ(x³ − x) = 1}.

  p = 2m + 3 with −1 a square (χ(−1) = 1), f(x) = x³ − x, I(x) = [χ(f(x)) = 1].
    chi_f_split   χ(f x) = 2 I(x) − 1 + δ(f x, 0)
    roots_f       Σ_x δ(f x, 0) = 3                       (f = 0 exactly at 0, 1, −1)
    I_neg         I(−x) = I(x)
    sum_I         Σ_x I(x) = 2 H                            (Pairing with x ↦ −x; the only fixed point 0 has I = 0)
    S_eq          Σ_x χ(f x) = 4H − p + 3
  Next: H ≡ I(i) (mod 2) by the involution x ↦ ±x⁻¹ on the half, so Σ χ(f) ≡ 3 − p + 4 I(i) (mod 8): the sign of a_p.

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.Pairing
import W1.lang.CMModular
import W1.lang.Eisen

namespace SignCM

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum JacobMoment
open Pairing (ltI eqI lt_split pairing)

variable (m : Nat)

def f (x : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := CMInert.cub (ring (2 * m + 1 + 1)) x

def I (x : Zp (2 * m + 1 + 1)) : Int := if chi m (f m x) = 1 then 1 else 0

def H : Int := sumK Z (fun x => ltI (2 * m + 1) x ((ring (2 * m + 1 + 1)).neg x) * I m x) (L m)

theorem chi_f_split (x : Zp (2 * m + 1 + 1)) :
    chi m (f m x) = 2 * I m x + -1 + delta Z (f m x) (ring (2 * m + 1 + 1)).zero := by
  unfold I
  by_cases h0 : f m x = (ring (2 * m + 1 + 1)).zero
  · rw [h0, chi_zero, delta_one m _ _ rfl, ite_neg' _ _ (fun e => JacobClass.z01 e)]; rfl
  · rw [delta_zero m _ _ h0]
    cases JacobClass.chi_cases m (f m x) with
    | inl h => exact absurd h (JacobClass.chi_ne_zero m _ h0)
    | inr h =>
      cases h with
      | inl h1 => rw [h1, ite_pos' _ _ rfl]; rfl
      | inr h1 => rw [h1, ite_neg' _ _ (fun e => Int.noConfusion e)]; rfl

theorem f_neg (x : Zp (2 * m + 1 + 1)) : f m ((ring (2 * m + 1 + 1)).neg x) = (ring (2 * m + 1 + 1)).neg (f m x) := by
  unfold f; show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg x) ((ring (2 * m + 1 + 1)).neg x)) ((ring (2 * m + 1 + 1)).neg x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg x))
    = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) x) ((ring (2 * m + 1 + 1)).neg x)); lib_ring

theorem I_neg (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hm1 : chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = 1) (x : Zp (2 * m + 1 + 1)) : I m ((ring (2 * m + 1 + 1)).neg x) = I m x := by
  unfold I
  have : chi m (f m ((ring (2 * m + 1 + 1)).neg x)) = chi m (f m x) := by
    rw [f_neg, show (ring (2 * m + 1 + 1)).neg (f m x) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (f m x) by lib_ring, chi_mul m hpr, hm1]; lib_int
  rw [this]

theorem f_zero_iff (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1))
    (h : f m x = (ring (2 * m + 1 + 1)).zero) : x = (ring (2 * m + 1 + 1)).zero ∨ x = (ring (2 * m + 1 + 1)).one ∨ x = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one := by
  have e : f m x = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add x (ring (2 * m + 1 + 1)).one)) := by
    unfold f; show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) x) ((ring (2 * m + 1 + 1)).neg x) = _; lib_ring
  rw [e] at h
  cases nozd (2 * m + 1) hpr _ _ h with
  | inl h0 => exact Or.inl h0
  | inr h1 =>
    cases nozd (2 * m + 1) hpr _ _ h1 with
    | inl h2 => exact Or.inr (Or.inl (Eisen.eq_of_sub_zero (2 * m + 1) _ _ h2))
    | inr h2 =>
      right; right
      exact DetChain.neg_unique (ring (2 * m + 1 + 1)) _ _ h2

theorem I_zero : I m (ring (2 * m + 1 + 1)).zero = 0 := by
  unfold I
  have : f m (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero := by unfold f; show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero) = _; lib_ring
  rw [this, chi_zero, ite_neg' _ _ (fun e => JacobClass.z01 e)]

theorem roots_f (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK Z (fun x => delta Z (f m x) (ring (2 * m + 1 + 1)).zero) (L m) = 3 := by
  have n01 : (ring (2 * m + 1 + 1)).zero ≠ (ring (2 * m + 1 + 1)).one := fun e => PowerSum.one_ne_zero' (2 * m + 1) e.symm
  have n0m : (ring (2 * m + 1 + 1)).zero ≠ (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one := fun e => n01 (by
    have := congrArg (ring (2 * m + 1 + 1)).neg e; rw [DetChain.neg_neg'] at this
    rw [← this]; exact (DetChain.neg_unique (ring (2 * m + 1 + 1)) _ _ ((ring (2 * m + 1 + 1)).zero_add (ring (2 * m + 1 + 1)).zero)))
  have n1m : (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one := fun e => ne_pm m e.symm
  have pt : ∀ x, delta Z (f m x) (ring (2 * m + 1 + 1)).zero = Z.add (delta Z x (ring (2 * m + 1 + 1)).zero) (Z.add (delta Z x (ring (2 * m + 1 + 1)).one) (delta Z x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) :=
    fun x => by
      by_cases h : f m x = (ring (2 * m + 1 + 1)).zero
      · rw [delta_one m _ _ h]
        cases f_zero_iff m hpr x h with
        | inl h0 => rw [h0, delta_one m _ _ rfl, delta_zero m _ _ n01, delta_zero m _ _ n0m]; rfl
        | inr h1 =>
          cases h1 with
          | inl h1 => rw [h1, delta_zero m _ _ (fun e => n01 e.symm), delta_one m _ _ rfl, delta_zero m _ _ n1m]; rfl
          | inr h1 => rw [h1, delta_zero m _ _ (fun e => n0m e.symm), delta_zero m _ _ (fun e => n1m e.symm),
              delta_one m _ _ rfl]; rfl
      · have hfx : ∀ c, x = c → f m c = (ring (2 * m + 1 + 1)).zero → False := fun c e hc => h (e ▸ hc)
        have f0 : f m (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero := by unfold f; show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero) = _; lib_ring
        have f1 : f m (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).zero := by unfold f; show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = _; lib_ring
        have fm : f m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero := by
          unfold f; show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = _; lib_ring
        rw [delta_zero m _ _ h, delta_zero m _ _ (fun e => hfx _ e f0), delta_zero m _ _ (fun e => hfx _ e f1),
          delta_zero m _ _ (fun e => hfx _ e fm)]; rfl
  rw [sumK_ext Z _ _ pt, sumK_add, sumK_add, show sumK Z (fun x => delta Z x (ring (2 * m + 1 + 1)).zero) (L m) = 1 from compL m (ring (2 * m + 1 + 1)).zero,
    show sumK Z (fun x => delta Z x (ring (2 * m + 1 + 1)).one) (L m) = 1 from compL m (ring (2 * m + 1 + 1)).one,
    show sumK Z (fun x => delta Z x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (L m) = 1 from compL m _]
  rfl

theorem sum_I (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hm1 : chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = 1) : sumK Z (I m) (L m) = 2 * H m := by
  rw [pairing (2 * m + 1) (ring (2 * m + 1 + 1)).neg (DetChain.neg_neg' (ring (2 * m + 1 + 1))) (I m) (I_neg m hpr hm1) (L m) (compL m)]
  have pt : ∀ x, eqI (2 * m + 1) ((ring (2 * m + 1 + 1)).neg x) x * I m x = 0 := fun x => by
    unfold eqI
    by_cases h : (ring (2 * m + 1 + 1)).neg x = x
    · have hx : x = (ring (2 * m + 1 + 1)).zero := by
        by_cases hx : x = (ring (2 * m + 1 + 1)).zero
        · exact hx
        · exact absurd h.symm (two_ne m hpr x hx)
      rw [hx, I_zero]; lib_int
    · rw [ite_neg' _ _ h]; lib_int
  rw [sumK_ext Z _ (fun _ => (0 : Int)) pt, zsum]
  show 0 + 2 * H m = 2 * H m
  lib_int

/-- **Σ_x χ(x³ − x) = 4H − p + 3.** -/
theorem S_eq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hm1 : chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = 1) : sumK Z (fun x => chi m (f m x)) (L m) = 4 * H m + -1 * P m + 3 := by
  have pt : ∀ x, chi m (f m x) = Z.add (Z.add (Z.mul 2 (I m x)) (-1)) (delta Z (f m x) (ring (2 * m + 1 + 1)).zero) := fun x => by
    rw [chi_f_split]; rfl
  rw [sumK_ext Z _ _ pt, sumK_add, sumK_add, ← mul_sumK, sum_I m hpr hm1, roots_f m hpr]
  have : sumK Z (fun _ => (-1 : Int)) (L m) = -1 * P m := by
    rw [← sum_one m]
    show _ = Z.mul (-1) (sumK Z (fun _ => (1 : Int)) (L m))
    rw [mul_sumK]; rfl
  rw [this]
  show 2 * (2 * H m) + -1 * P m + 3 = _
  lib_int

end SignCM

#print axioms SignCM.chi_f_split
#print axioms SignCM.f_neg
#print axioms SignCM.I_neg
#print axioms SignCM.f_zero_iff
#print axioms SignCM.I_zero
#print axioms SignCM.roots_f
#print axioms SignCM.sum_I
#print axioms SignCM.S_eq
