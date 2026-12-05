/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 90. found/Owf90 -- Chebyshev over t independent blocks for any Nat-valued g on the
  N-bit strings (the flattening step of the general generator uses g = rounded surprise of a
  block): with A1 = sum_u g u, A2 = sum_u (g u)^2 and B(w) = g(w_1) + ... + g(w_t),
      #{w : |B(w) 2^N - t A1| >= D} * D^2 + t * A1^2 * 2^(bl N t) <= t * A2 * 2^N * 2^(bl N t).

    * badG: the deviation test (two comparisons, no subtraction);
    * cheb_gen: the bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf89

namespace Found.Owf90

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf20 (sumL_const_eq)
open Found.Owf83 (bl bsum ble_le)
open Found.Owf84 (mom1 mom2 sq_gap amgm cnt_all)
open Found.Owf85 (or_cases)

def badG (N t A1 D : Nat) (g : List Bool -> Nat) (w : List Bool) : Bool :=
  Nat.ble (t * A1 + D) (bsum N g t w * pow2 N) || Nat.ble (bsum N g t w * pow2 N + D) (t * A1)

/-- Chebyshev over t blocks for a Nat-valued g. -/
theorem cheb_gen (N t D : Nat) (g : List Bool -> Nat) :
    count (badG N t (sumL g (allBits N)) D g) (allBits (bl N t)) * (D * D) +
        t * (sumL g (allBits N) * sumL g (allBits N)) * pow2 (bl N t) <=
      t * sumL (fun u => g u * g u) (allBits N) * pow2 N * pow2 (bl N t) := by
  have pt : forall w, bv (badG N t (sumL g (allBits N)) D g w) * (D * D) +
      (bsum N g t w * (pow2 N * (t * sumL g (allBits N))) +
        bsum N g t w * (pow2 N * (t * sumL g (allBits N)))) <=
      bsum N g t w * bsum N g t w * (pow2 N * pow2 N) +
        t * sumL g (allBits N) * (t * sumL g (allBits N)) := by
    intro w
    have e1 : forall B, B * (pow2 N * (t * sumL g (allBits N))) = B * pow2 N * (t * sumL g (allBits N)) :=
      fun B => (Found.Owf10.mul_assoc' _ _ _).symm
    have e2 : forall B, B * B * (pow2 N * pow2 N) = B * pow2 N * (B * pow2 N) := fun B => by
      generalize pow2 N = P
      lib_nat
    rw [e1, e2]
    cases e : badG N t (sumL g (allBits N)) D g w with
    | false =>
      show 0 * (D * D) + _ <= _
      rw [Nat.zero_mul, Nat.zero_add]
      exact amgm _ _
    | true =>
      show 1 * (D * D) + _ <= _
      rw [Nat.one_mul]
      have h := or_cases _ _ e
      refine sq_gap _ _ D ?_
      cases h with
      | inl h1 => exact Or.inl (ble_le _ _ h1)
      | inr h2 => exact Or.inr (ble_le _ _ h2)
  have hs := sumL_mono _ _ (allBits (bl N t)) (fun w _ => pt w)
  have eqL : sumL (fun w => bv (badG N t (sumL g (allBits N)) D g w) * (D * D) +
      (bsum N g t w * (pow2 N * (t * sumL g (allBits N))) +
        bsum N g t w * (pow2 N * (t * sumL g (allBits N))))) (allBits (bl N t)) =
      count (badG N t (sumL g (allBits N)) D g) (allBits (bl N t)) * (D * D) +
        (sumL (bsum N g t) (allBits (bl N t)) * (pow2 N * (t * sumL g (allBits N))) +
          sumL (bsum N g t) (allBits (bl N t)) * (pow2 N * (t * sumL g (allBits N)))) := by
    rw [sumL_add, sumL_add, sumL_mulR, sumL_bv, sumL_mulR]
  have eqR : sumL (fun w => bsum N g t w * bsum N g t w * (pow2 N * pow2 N) +
        t * sumL g (allBits N) * (t * sumL g (allBits N))) (allBits (bl N t)) =
      sumL (fun w => bsum N g t w * bsum N g t w) (allBits (bl N t)) *
        (pow2 N * pow2 N) + pow2 (bl N t) * (t * sumL g (allBits N) * (t * sumL g (allBits N))) := by
    rw [sumL_add, sumL_mulR, sumL_const_eq, cnt_all]
  rw [eqL, eqR] at hs
  have i1 : sumL (bsum N g t) (allBits (bl N t)) * pow2 N = t * sumL g (allBits N) * pow2 (bl N t) := mom1 N g t
  have i2 := mom2 N g t
  generalize count (badG N t (sumL g (allBits N)) D g) (allBits (bl N t)) = C at hs ⊢
  generalize sumL (bsum N g t) (allBits (bl N t)) = S at hs i1
  generalize sumL (fun w => bsum N g t w * bsum N g t w) (allBits (bl N t)) = Q at hs i2
  generalize sumL (fun u => g u * g u) (allBits N) = A2 at i2 ⊢
  generalize sumL g (allBits N) = A at hs i1 i2 ⊢
  generalize pow2 (bl N t) = H at hs i1 i2 ⊢
  generalize pow2 N = P at hs i1 i2 ⊢
  have k1 : S * P * (t * A) = t * A * H * (t * A) := by rw [i1]
  have t1 := Nat.add_le_add_right hs (t * (A * A) * H)
  have e3 : C * (D * D) + (S * (P * (t * A)) + S * (P * (t * A))) + t * (A * A) * H =
      (t * A * H * (t * A) + t * A * H * (t * A)) + (C * (D * D) + t * (A * A) * H) := by
    rw [← Found.Owf10.mul_assoc' S, k1]
    lib_nat
  have e4 : Q * (P * P) + H * (t * A * (t * A)) + t * (A * A) * H =
      (t * A * H * (t * A) + t * A * H * (t * A)) + t * A2 * P * H := by
    have e5 : Q * (P * P) + t * (A * A) * H = Q * P * P + t * (A * A) * H := by
      rw [Found.Owf10.mul_assoc' Q]
    rw [Nat.add_right_comm, e5, i2]
    lib_nat
  rw [e3, e4] at t1
  exact Found.Owf3.add_cancel_le _ _ _ t1

end Found.Owf90

#print axioms Found.Owf90.cheb_gen
