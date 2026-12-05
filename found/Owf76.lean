/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 76. found/Owf76 -- hashing the input of an arbitrary function f (no regularity):
      sum_s coll(x |-> f x ++ h_s x) * 2^k' <= 2^(k'n) (2^n 2^k' + coll(f(U_n))),
  i.e. the average collision count of x |-> (f x, h_s x) is at most 2^n + coll(f(U_n)) / 2^k'.
  For k-regular f, coll(f(U_n)) = 2^n 2^k and this is reg_hash (piece 53).

    * sum_pc: the sum of the preimage counts is the collision count of f(U_n);
    * gen_hash: the bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf75

namespace Found.Owf76

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf20 (sumL_const_eq)
open Found.Owf36 (img)
open Found.Owf52 (coll)
open Found.Owf53 (gH coll_gH pair_reg)
open Found.Owf71 (pc)

theorem sum_pc (f : List Bool -> List Bool) (n : Nat) :
    sumL (fun x => pc f n x) (allBits n) = coll (img f (allBits n)) := by
  rw [Found.Owf62.coll_img_eq]
  refine sumL_congr _ _ (fun x => ?_) _
  exact (sumL_bv _ _).symm

/-- Hashing the input of any function: the averaged collision count. -/
theorem gen_hash (f : List Bool -> List Bool) (k' n L : Nat)
    (hlf : forall x, x.length = n -> (f x).length = L) :
    sumL (fun s => coll (img (gH f k' s) (allBits n))) (allBits (k' * n)) * pow2 k' <=
      pow2 (k' * n) * (pow2 n * pow2 k' + coll (img f (allBits n))) := by
  rw [sumL_congr _ _ (fun s => coll_gH f k' n s), sumL_swap _ (allBits n) (allBits (k' * n)),
    sumL_congr _ _ (fun x => sumL_swap _ (allBits n) (allBits (k' * n))) (allBits n), ← sumL_mulR]
  have hx : forall x, InL x (allBits n) ->
      sumL (fun x' => sumL (fun s => bv (beqL (gH f k' s x') (gH f k' s x))) (allBits (k' * n))) (allBits n) * pow2 k' <=
        pow2 (k' * n) * pow2 k' + pc f n x * pow2 (k' * n) := by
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
    rw [sumL_add, sumL_mulR, sumL_mulR, sumL_bv, sumL_bv, Found.Owf2.count_one n x hxl, Nat.one_mul]
    rfl
  refine Nat.le_trans (sumL_mono _ _ _ hx) (Nat.le_of_eq ?_)
  rw [sumL_add, sumL_mulR (fun x => pc f n x), sum_pc, sumL_const_eq, Found.Owf6.count_const]
  show 1 * pow2 n * (pow2 (k' * n) * pow2 k') + coll (img f (allBits n)) * pow2 (k' * n) = _
  generalize coll (img f (allBits n)) = C
  generalize pow2 (k' * n) = H
  generalize pow2 n = Z
  generalize pow2 k' = P
  lib_nat

end Found.Owf76

#print axioms Found.Owf76.sum_pc
#print axioms Found.Owf76.gen_hash
