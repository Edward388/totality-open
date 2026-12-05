/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 98. found/Owf98 -- the windowed source: restricted to the inputs g whose preimage
  count is at most 2^T, the image of Z has collision count at most #g * 2^T, and hashing it to m
  bits is 2^(-e)-close to uniform once 2^m 2^(2e) 2^T <= #g (the collision form of piece 61).
  (For the pseudo source: the window of piece 95 bounds the product of the pseudo preimage
  counts, so the first hash h1 extracts from the pseudo blocks.)

    * coll_win: coll(Z(g)) <= #g * 2^T;
    * len_win: the size of the windowed source;
    * lhl_win: the extractor inequality for the windowed source.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf97

namespace Found.Owf98

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf33 (N)
open Found.Owf36 (img InL_img count_img)
open Found.Owf52 (coll)
open Found.Owf55 (filt sumL_filt InL_filt)
open Found.Owf61 (lhl_lin_c)
open Found.Owf62 (coll_img_eq)
open Found.Owf97 (count_filt_true)

theorem coll_win (Z : List Bool -> List Bool) (K T : Nat) (g : List Bool -> Bool)
    (hw : forall u, u.length = K -> g u = true -> count (fun u' => beqL (Z u') (Z u)) (allBits K) <= pow2 T) :
    coll (img Z (filt g (allBits K))) <= count g (allBits K) * pow2 T := by
  rw [coll_img_eq, sumL_filt, ← sumL_bv, ← sumL_mulR]
  refine sumL_mono _ _ _ (fun u hu => ?_)
  cases eg : g u with
  | false =>
    show 0 * _ <= 0 * _
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  | true =>
    show 1 * _ <= 1 * _
    rw [Nat.one_mul, Nat.one_mul]
    refine Nat.le_trans ?_ (hw u (allBits_len K u hu) eg)
    rw [sumL_filt, ← sumL_bv]
    refine sumL_mono _ _ _ (fun u' _ => ?_)
    cases g u' with
    | false =>
      show 0 * _ <= _
      rw [Nat.zero_mul]
      exact Nat.zero_le _
    | true =>
      show 1 * _ <= _
      rw [Nat.one_mul]
      exact Nat.le_refl _

theorem len_win (Z : List Bool -> List Bool) (K : Nat) (g : List Bool -> Bool) :
    count (fun _ => true) (img Z (filt g (allBits K))) = count g (allBits K) := by
  rw [count_img, count_filt_true]

/-- The extractor inequality for the windowed source. -/
theorem lhl_win (m n e K T : Nat) (Z : List Bool -> List Bool) (g : List Bool -> Bool)
    (hZ : forall u, u.length = K -> (Z u).length = n)
    (hw : forall u, u.length = K -> g u = true -> count (fun u' => beqL (Z u') (Z u)) (allBits K) <= pow2 T)
    (hbig : pow2 m * pow2 (2 * e) * pow2 T <= count g (allBits K)) (Tst : List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun y => bv (Tst s y) * (N m (img Z (filt g (allBits K))) s y * pow2 m)) (allBits m))
        (allBits (m * n)) * pow2 e <=
      sumL (fun s => sumL (fun y => bv (Tst s y) * count g (allBits K)) (allBits m)) (allBits (m * n)) * pow2 e +
        pow2 (m * n) * pow2 m * count g (allBits K) := by
  have hS : forall x, InL x (img Z (filt g (allBits K))) -> x.length = n := by
    intro x hx
    have ⟨u, hu, e⟩ := InL_img Z x _ hx
    rw [e]
    exact hZ u (allBits_len K u (InL_filt _ u _ hu))
  have hC : pow2 m * pow2 (2 * e) * coll (img Z (filt g (allBits K))) <=
      count (fun _ => true) (img Z (filt g (allBits K))) * count (fun _ => true) (img Z (filt g (allBits K))) := by
    rw [len_win]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (coll_win Z K T g hw)) ?_
    have e1 : pow2 m * pow2 (2 * e) * (count g (allBits K) * pow2 T) =
        count g (allBits K) * (pow2 m * pow2 (2 * e) * pow2 T) := by
      generalize pow2 m * pow2 (2 * e) = a
      generalize count g (allBits K) = c
      generalize pow2 T = b
      lib_nat
    rw [e1]
    exact Nat.mul_le_mul_left _ hbig
  have h := lhl_lin_c m n e _ hS hC Tst
  rw [len_win] at h
  exact h

end Found.Owf98

#print axioms Found.Owf98.coll_win
#print axioms Found.Owf98.len_win
#print axioms Found.Owf98.lhl_win
