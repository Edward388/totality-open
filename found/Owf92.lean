/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 92. found/Owf92 -- isolation by the hash: for x with pc(x) preimages and an m-bit
  linear hash h_s, the number of preimages x' of f x with h_s(x') = h_s(x) (x itself included) is
  1 for at least half of the seeds once 2 pc(x) <= 2^m.  (On the isolated inputs the hard-core
  bit is a function of the rest of the block output, which makes the pseudo-source weights exact.)

    * nIso: the number of preimages of f x that the hash does not separate from x;
    * iso_sum: sum_s nIso(s) * 2^m <= 2^(mn) 2^m + pc(x) 2^(mn) (pairwise independence);
    * iso_pos: nIso >= 1; iso_half: #{s : nIso(s) <> 1} * 2 <= 2^(mn).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf91

namespace Found.Owf92

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL len_allBits)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf20 (rT)
open Found.Owf33 (bv_mul sumL_mulL pair_bound)
open Found.Owf71 (pc)

def nIso (f : List Bool -> List Bool) (n m : Nat) (x s : List Bool) : Nat :=
  count (fun x' => beqL (f x') (f x) && beqL (rT m x s) (rT m x' s)) (allBits n)

theorem iso_sum (f : List Bool -> List Bool) (n m : Nat) (x : List Bool) (hx : x.length = n) :
    sumL (fun s => nIso f n m x s) (allBits (m * n)) * pow2 m <=
      pow2 (m * n) * pow2 m + pc f n x * pow2 (m * n) := by
  have e1 : forall s, nIso f n m x s =
      sumL (fun x' => bv (beqL (f x') (f x)) * bv (beqL (rT m x s) (rT m x' s))) (allBits n) := by
    intro s
    unfold nIso
    rw [← sumL_bv]
    exact sumL_congr _ _ (fun x' => (bv_mul _ _).symm) _
  have e2 : forall x', sumL (fun s => bv (beqL (f x') (f x)) * bv (beqL (rT m x s) (rT m x' s))) (allBits (m * n)) =
      bv (beqL (f x') (f x)) * count (fun s => beqL (rT m x s) (rT m x' s)) (allBits (m * n)) := by
    intro x'
    rw [sumL_mulL (fun s => bv (beqL (rT m x s) (rT m x' s))), sumL_bv]
  rw [sumL_congr _ _ e1, sumL_swap _ (allBits n) (allBits (m * n)), sumL_congr _ _ e2, ← sumL_mulR]
  have hpt : forall x', InL x' (allBits n) ->
      bv (beqL (f x') (f x)) * count (fun s => beqL (rT m x s) (rT m x' s)) (allBits (m * n)) * pow2 m <=
        bv (beqL x' x) * (pow2 (m * n) * pow2 m) + bv (beqL (f x') (f x)) * pow2 (m * n) := by
    intro x' hx'm
    have hp := pair_bound m n x x' hx (allBits_len n x' hx'm)
    cases beqL (f x') (f x) with
    | false =>
      show 0 * _ * _ <= _
      rw [Nat.zero_mul, Nat.zero_mul]
      exact Nat.zero_le _
    | true =>
      show 1 * _ * _ <= _ + 1 * _
      rw [Nat.one_mul, Nat.one_mul]
      exact hp
  refine Nat.le_trans (sumL_mono _ _ _ hpt) (Nat.le_of_eq ?_)
  show _ = pow2 (m * n) * pow2 m + count (fun x' => beqL (f x') (f x)) (allBits n) * pow2 (m * n)
  rw [sumL_add, sumL_mulR (fun x' => bv (beqL x' x)), sumL_mulR (fun x' => bv (beqL (f x') (f x))), sumL_bv,
    sumL_bv, Found.Owf2.count_one n x hx, Nat.one_mul]

theorem iso_pos (f : List Bool -> List Bool) (n m : Nat) (x s : List Bool) (hx : x.length = n) :
    1 <= nIso f n m x s := by
  have h1 := Found.Owf2.count_one n x hx
  have h2 : count (fun y => beqL y x) (allBits n) <= nIso f n m x s := by
    unfold nIso
    rw [← sumL_bv, ← sumL_bv]
    refine sumL_mono _ _ _ (fun y _ => ?_)
    cases e : beqL y x with
    | false => exact Nat.zero_le _
    | true =>
      rw [Found.Owf2.beqL_eq y x e, Found.Owf2.beqL_refl, Found.Owf2.beqL_refl]
      exact Nat.le_refl _
  rw [h1] at h2
  exact h2

/-- At least half of the seeds isolate x when 2 pc(x) <= 2^m. -/
theorem iso_half (f : List Bool -> List Bool) (n m : Nat) (x : List Bool) (hx : x.length = n)
    (hpc : pc f n x * 2 <= pow2 m) :
    count (fun s => !(Nat.beq (nIso f n m x s) 1)) (allBits (m * n)) * 2 <= pow2 (m * n) := by
  have hpt : forall s, 1 + bv (!(Nat.beq (nIso f n m x s) 1)) <= nIso f n m x s := by
    intro s
    have hp := iso_pos f n m x s hx
    cases e : Nat.beq (nIso f n m x s) 1 with
    | true =>
      show 1 + 0 <= _
      exact hp
    | false =>
      show 1 + 1 <= _
      cases Nat.lt_or_ge (nIso f n m x s) 2 with
      | inr h => exact h
      | inl h =>
        have h1 : nIso f n m x s = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h) hp
        rw [h1] at e
        exact Bool.noConfusion e
  have hs := sumL_mono _ _ (allBits (m * n)) (fun s _ => hpt s)
  rw [sumL_add, Found.Owf20.sumL_const_eq, Nat.mul_one, len_allBits, sumL_bv] at hs
  have hi := iso_sum f n m x hx
  have h3 := Nat.le_trans (Nat.mul_le_mul_right (pow2 m) hs) hi
  rw [Found.Owf3.add_mul'] at h3
  have h4 := Found.Owf3.add_cancel_le _ _ _ h3
  generalize count (fun s => !(Nat.beq (nIso f n m x s) 1)) (allBits (m * n)) = C at h4 ⊢
  have hP := Found.Owf1.pow2_pos m
  generalize pow2 m = P at h4 hpc hP
  generalize pow2 (m * n) = Q at h4 ⊢
  generalize pc f n x = c at h4 hpc
  apply Found.Owf10.mul_cancel_le P _ _ hP
  have e5 : P * (C * 2) = C * P * 2 := by lib_nat
  rw [e5]
  refine Nat.le_trans (Nat.mul_le_mul_right 2 h4) ?_
  have e6 : c * Q * 2 = c * 2 * Q := by lib_nat
  rw [e6]
  exact Nat.mul_le_mul_right Q hpc

end Found.Owf92

#print axioms Found.Owf92.iso_sum
#print axioms Found.Owf92.iso_pos
#print axioms Found.Owf92.iso_half
