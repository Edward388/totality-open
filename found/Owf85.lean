/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 85. found/Owf85 -- Chebyshev over t independent blocks: for an indicator g on the
  N-bit strings with mu strings in g and nu outside (mu + nu = 2^N), the number of block sequences
  whose hit count B deviates from t mu / 2^N by at least D / 2^N satisfies
      #{w : |B(w) 2^N - t mu| >= D} * D^2 <= t * mu * nu * 2^(bl N t).

    * bad: the deviation test (two comparisons, no subtraction);
    * cnt_split: mu + nu = 2^N; sq_bv: sum of bv g * bv g = mu;
    * cheb_blocks: the bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf84

namespace Found.Owf85

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf20 (sumL_const_eq)
open Found.Owf33 (sumL_mulL)
open Found.Owf83 (bl bsum ble_le)
open Found.Owf84 (mom1 mom2 sq_gap amgm cnt_all)

def bad (N t mu D : Nat) (g : List Bool -> Bool) (w : List Bool) : Bool :=
  Nat.ble (t * mu + D) (bsum N (fun u => bv (g u)) t w * pow2 N) ||
    Nat.ble (bsum N (fun u => bv (g u)) t w * pow2 N + D) (t * mu)

theorem cnt_split (N : Nat) (g : List Bool -> Bool) :
    count g (allBits N) + count (fun u => !g u) (allBits N) = pow2 N := by
  rw [← sumL_bv, ← sumL_bv, ← sumL_add, ← cnt_all N, Found.Owf40.cnt_sum]
  refine sumL_congr _ _ (fun u => ?_) _
  cases g u <;> rfl

theorem sq_bv (N : Nat) (g : List Bool -> Bool) :
    sumL (fun u => bv (g u) * bv (g u)) (allBits N) = count g (allBits N) := by
  rw [← sumL_bv]
  refine sumL_congr _ _ (fun u => ?_) _
  cases g u <;> rfl

theorem or_cases (a b : Bool) (h : (a || b) = true) : a = true \/ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

/-- Chebyshev over t blocks. -/
theorem cheb_blocks (N t D : Nat) (g : List Bool -> Bool) :
    count (bad N t (count g (allBits N)) D g) (allBits (bl N t)) * (D * D) <=
      t * count g (allBits N) * count (fun u => !g u) (allBits N) * pow2 (bl N t) := by
  have pt : forall w, bv (bad N t (count g (allBits N)) D g w) * (D * D) +
      (bsum N (fun u => bv (g u)) t w * (pow2 N * (t * count g (allBits N))) +
        bsum N (fun u => bv (g u)) t w * (pow2 N * (t * count g (allBits N)))) <=
      bsum N (fun u => bv (g u)) t w * bsum N (fun u => bv (g u)) t w * (pow2 N * pow2 N) +
        t * count g (allBits N) * (t * count g (allBits N)) := by
    intro w
    have e1 : forall B, B * (pow2 N * (t * count g (allBits N))) = B * pow2 N * (t * count g (allBits N)) :=
      fun B => (Found.Owf10.mul_assoc' _ _ _).symm
    have e2 : forall B, B * B * (pow2 N * pow2 N) = B * pow2 N * (B * pow2 N) := fun B => by
      generalize pow2 N = P
      lib_nat
    rw [e1, e2]
    cases e : bad N t (count g (allBits N)) D g w with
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
  have eqL : sumL (fun w => bv (bad N t (count g (allBits N)) D g w) * (D * D) +
      (bsum N (fun u => bv (g u)) t w * (pow2 N * (t * count g (allBits N))) +
        bsum N (fun u => bv (g u)) t w * (pow2 N * (t * count g (allBits N))))) (allBits (bl N t)) =
      count (bad N t (count g (allBits N)) D g) (allBits (bl N t)) * (D * D) +
        (sumL (bsum N (fun u => bv (g u)) t) (allBits (bl N t)) * (pow2 N * (t * count g (allBits N))) +
          sumL (bsum N (fun u => bv (g u)) t) (allBits (bl N t)) * (pow2 N * (t * count g (allBits N)))) := by
    rw [sumL_add, sumL_add, sumL_mulR, sumL_bv, sumL_mulR]
  have eqR : sumL (fun w => bsum N (fun u => bv (g u)) t w * bsum N (fun u => bv (g u)) t w * (pow2 N * pow2 N) +
        t * count g (allBits N) * (t * count g (allBits N))) (allBits (bl N t)) =
      sumL (fun w => bsum N (fun u => bv (g u)) t w * bsum N (fun u => bv (g u)) t w) (allBits (bl N t)) *
        (pow2 N * pow2 N) + pow2 (bl N t) * (t * count g (allBits N) * (t * count g (allBits N))) := by
    rw [sumL_add, sumL_mulR, sumL_const_eq, cnt_all]
  rw [eqL, eqR] at hs
  have i1 : sumL (bsum N (fun u => bv (g u)) t) (allBits (bl N t)) * pow2 N =
      t * sumL (fun u => bv (g u)) (allBits N) * pow2 (bl N t) := mom1 N (fun u => bv (g u)) t
  have i2 : sumL (fun w => bsum N (fun u => bv (g u)) t w * bsum N (fun u => bv (g u)) t w) (allBits (bl N t)) *
        pow2 N * pow2 N + t * (sumL (fun u => bv (g u)) (allBits N) * sumL (fun u => bv (g u)) (allBits N)) *
        pow2 (bl N t) =
      (t * sumL (fun u => bv (g u) * bv (g u)) (allBits N) * pow2 N +
        t * t * (sumL (fun u => bv (g u)) (allBits N) * sumL (fun u => bv (g u)) (allBits N))) * pow2 (bl N t) :=
    mom2 N (fun u => bv (g u)) t
  rw [sq_bv] at i2
  rw [sumL_bv] at i1 i2
  have hc := cnt_split N g
  generalize count (bad N t (count g (allBits N)) D g) (allBits (bl N t)) = C at hs ⊢
  generalize sumL (bsum N (fun u => bv (g u)) t) (allBits (bl N t)) = S at hs i1
  generalize sumL (fun w => bsum N (fun u => bv (g u)) t w * bsum N (fun u => bv (g u)) t w)
    (allBits (bl N t)) = Q at hs i2
  generalize count g (allBits N) = mu at hs i1 i2 hc ⊢
  generalize count (fun u => !g u) (allBits N) = nu at hc ⊢
  generalize pow2 (bl N t) = H at hs i1 i2 ⊢
  generalize pow2 N = P at hs i1 i2 hc
  subst hc
  have k1 : S * (mu + nu) * (t * mu) = t * mu * H * (t * mu) := by rw [i1]
  have t1 := Nat.add_le_add_right hs (t * (mu * mu) * H)
  have e3 : C * (D * D) + (S * ((mu + nu) * (t * mu)) + S * ((mu + nu) * (t * mu))) + t * (mu * mu) * H =
      (t * (mu * mu) * H + (t * mu * H * (t * mu) + t * mu * H * (t * mu))) + C * (D * D) := by
    rw [← Found.Owf10.mul_assoc' S, k1]
    lib_nat
  have e4 : Q * ((mu + nu) * (mu + nu)) + H * (t * mu * (t * mu)) + t * (mu * mu) * H =
      (t * (mu * mu) * H + (t * mu * H * (t * mu) + t * mu * H * (t * mu))) + t * mu * nu * H := by
    have e5 : Q * ((mu + nu) * (mu + nu)) + t * (mu * mu) * H = Q * (mu + nu) * (mu + nu) + t * (mu * mu) * H := by
      rw [Found.Owf10.mul_assoc' Q]
    rw [Nat.add_right_comm, e5, i2]
    lib_nat
  rw [e3, e4] at t1
  exact Found.Owf3.add_cancel_le _ _ _ t1

end Found.Owf85

#print axioms Found.Owf85.cnt_split
#print axioms Found.Owf85.sq_bv
#print axioms Found.Owf85.or_cases
#print axioms Found.Owf85.cheb_blocks
