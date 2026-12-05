/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 53. found/Owf53 -- hashing the input of a regular function makes it almost
  injective on average: for k-regular f on n bits and the linear hash h_s to k' bits,
      sum_s coll(x |-> f x ++ h_s x) * 2^k' <= 2^n (2^(k'n) 2^k' + 2^k 2^(k'n)),
  i.e. the average collision count is at most 2^n (1 + 2^(k - k')).

    * gH f k' s x = f x ++ h_s x;
    * coll_gH: the collision count of the image as a double sum;
    * pair_reg: one pair (x, x'), summed over seeds;
    * reg_hash: the averaged bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf52

namespace Found.Owf53

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf3 (add_mul')
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT len_rT sumL_const_eq)
open Found.Owf33 (pair_bound sumL_mulL)
open Found.Owf36 (img count_img)
open Found.Owf41 (beqL_app count_and sumL_img)
open Found.Owf52 (coll Reg)

def gH (f : List Bool -> List Bool) (k' : Nat) (s x : List Bool) : List Bool := f x ++ rT k' x s

theorem coll_gH (f : List Bool -> List Bool) (k' n : Nat) (s : List Bool) :
    coll (img (gH f k' s) (allBits n)) =
      sumL (fun x => sumL (fun x' => bv (beqL (gH f k' s x') (gH f k' s x))) (allBits n)) (allBits n) := by
  unfold coll
  rw [sumL_img]
  refine sumL_congr _ _ (fun x => ?_) _
  rw [count_img, sumL_bv]

theorem pair_reg (f : List Bool -> List Bool) (k' n L : Nat) (hlf : forall x, x.length = n -> (f x).length = L)
    (x x' : List Bool) (hx : x.length = n) (hx' : x'.length = n) :
    sumL (fun s => bv (beqL (gH f k' s x') (gH f k' s x))) (allBits (k' * n)) * pow2 k' <=
      bv (beqL (f x') (f x)) * (bv (beqL x x') * (pow2 (k' * n) * pow2 k') + pow2 (k' * n)) := by
  have e : sumL (fun s => bv (beqL (gH f k' s x') (gH f k' s x))) (allBits (k' * n)) =
      bv (beqL (f x') (f x)) * count (fun s => beqL (rT k' x' s) (rT k' x s)) (allBits (k' * n)) := by
    rw [sumL_bv, ← count_and]
    refine Found.Owf3.count_ext_len _ _ _ (fun s hs => ?_)
    exact beqL_app (f x') (f x) _ _ (by rw [hlf x' hx', hlf x hx])
  rw [e, Found.Owf10.mul_assoc']
  exact Nat.mul_le_mul_left _ (pair_bound k' n x' x hx' hx)

/-- Hashing the input of a k-regular function: the averaged collision count. -/
theorem reg_hash (f : List Bool -> List Bool) (k' n k L : Nat) (hr : Reg f n k)
    (hlf : forall x, x.length = n -> (f x).length = L) :
    sumL (fun s => coll (img (gH f k' s) (allBits n))) (allBits (k' * n)) * pow2 k' <=
      pow2 n * (pow2 (k' * n) * pow2 k' + pow2 k * pow2 (k' * n)) := by
  rw [sumL_congr _ _ (fun s => coll_gH f k' n s), sumL_swap _ (allBits n) (allBits (k' * n)),
    sumL_congr _ _ (fun x => sumL_swap _ (allBits n) (allBits (k' * n))) (allBits n), ← sumL_mulR]
  have hx : forall x, InL x (allBits n) ->
      sumL (fun x' => sumL (fun s => bv (beqL (gH f k' s x') (gH f k' s x))) (allBits (k' * n))) (allBits n) * pow2 k' <=
        pow2 (k' * n) * pow2 k' + pow2 k * pow2 (k' * n) := by
    intro x hxm
    have hxl := allBits_len n x hxm
    rw [← sumL_mulR]
    refine Nat.le_trans (sumL_mono _ _ _ (fun x' hx' => pair_reg f k' n L hlf x x' hxl (allBits_len n x' hx'))) ?_
    have hle : forall x', bv (beqL (f x') (f x)) * (bv (beqL x x') * (pow2 (k' * n) * pow2 k') + pow2 (k' * n)) <=
        bv (beqL x' x) * (pow2 (k' * n) * pow2 k') + bv (beqL (f x') (f x)) * pow2 (k' * n) := by
      intro x'
      rw [Nat.mul_add, Found.Pnp211.beqL_symm x x']
      refine Nat.add_le_add_right ?_ _
      cases beqL (f x') (f x) with
      | false => exact Nat.le_trans (Nat.le_of_eq (Nat.zero_mul _)) (Nat.zero_le _)
      | true => exact Nat.le_of_eq (Nat.one_mul _)
    refine Nat.le_trans (sumL_mono _ _ _ (fun x' _ => hle x')) (Nat.le_of_eq ?_)
    rw [sumL_add, sumL_mulR, sumL_mulR, sumL_bv, sumL_bv, Found.Owf2.count_one n x hxl, hr x hxm, Nat.one_mul]
  refine Nat.le_trans (sumL_mono _ _ _ hx) (Nat.le_of_eq ?_)
  rw [sumL_const_eq, Found.Owf6.count_const]
  show 1 * pow2 n * _ = _
  rw [Nat.one_mul]

end Found.Owf53

#print axioms Found.Owf53.coll_gH
#print axioms Found.Owf53.pair_reg
#print axioms Found.Owf53.reg_hash
