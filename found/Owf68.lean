/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 68. found/Owf68 -- first piece toward general one-way functions: hashing the input of
  f restricted to a layer S of inputs (a set without repetitions) whose preimage counts inside S
  are at most 2^k gives the collision bound of the regular case,
      sum_s coll(x in S |-> f x ++ h_s x) * 2^k' <= |S| (2^(k'n) 2^k' + 2^k 2^(k'n)).

    * InL_filt_p, flat_filt: a filtered list of all n-bit strings has no repetitions;
    * layer_hash: the bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf67

namespace Found.Owf68

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf20 (sumL_const_eq)
open Found.Owf35 (Flat)
open Found.Owf36 (img)
open Found.Owf52 (coll)
open Found.Owf53 (gH coll_gH pair_reg)
open Found.Owf55 (filt count_filt InL_filt)

theorem InL_filt_p (p : List Bool -> Bool) (y : List Bool) : forall P : List (List Bool), InL y (filt p P) -> p y = true
  | [], h => False.elim h
  | x :: P, h => by
    have h' : InL y (match p x with | true => x :: filt p P | false => filt p P) := h
    cases e : p x with
    | true =>
      rw [e] at h'
      cases h' with
      | inl q => rw [q]; exact e
      | inr q => exact InL_filt_p p y P q
    | false =>
      rw [e] at h'
      exact InL_filt_p p y P h'

theorem flat_filt (p : List Bool -> Bool) (n : Nat) : Flat (filt p (allBits n)) := by
  intro x hx
  have hp := InL_filt_p p x _ hx
  have hl := allBits_len n x (InL_filt p x _ hx)
  rw [count_filt]
  rw [Found.Owf3.count_ext _ (fun x' => beqL x' x) (fun x' => by
    cases e : beqL x' x with
    | false => cases p x' with
      | false => rfl
      | true => rfl
    | true =>
      rw [Found.Owf2.beqL_eq x' x e, hp]
      rfl)]
  exact Found.Owf2.count_one n x hl

/-- Hashing the input of f on a layer: the averaged collision count. -/
theorem layer_hash (f : List Bool -> List Bool) (k' n k L : Nat) (S : List (List Bool))
    (hS : forall x, InL x S -> x.length = n) (hF : Flat S)
    (hup : forall x, InL x S -> count (fun x' => beqL (f x') (f x)) S <= pow2 k)
    (hlf : forall x, x.length = n -> (f x).length = L) :
    sumL (fun s => coll (img (gH f k' s) S)) (allBits (k' * n)) * pow2 k' <=
      count (fun _ => true) S * (pow2 (k' * n) * pow2 k' + pow2 k * pow2 (k' * n)) := by
  have cg : forall s, coll (img (gH f k' s) S) =
      sumL (fun x => sumL (fun x' => bv (beqL (gH f k' s x') (gH f k' s x))) S) S := by
    intro s
    unfold coll
    rw [Found.Owf41.sumL_img]
    refine sumL_congr _ _ (fun x => ?_) _
    rw [Found.Owf36.count_img, sumL_bv]
  rw [sumL_congr _ _ cg, sumL_swap _ S (allBits (k' * n)),
    sumL_congr _ _ (fun x => sumL_swap _ S (allBits (k' * n))) S, ← sumL_mulR]
  have hx : forall x, InL x S ->
      sumL (fun x' => sumL (fun s => bv (beqL (gH f k' s x') (gH f k' s x))) (allBits (k' * n))) S * pow2 k' <=
        pow2 (k' * n) * pow2 k' + pow2 k * pow2 (k' * n) := by
    intro x hxm
    have hxl := hS x hxm
    rw [← sumL_mulR]
    refine Nat.le_trans (sumL_mono _ _ _ (fun x' hx' => pair_reg f k' n L hlf x x' hxl (hS x' hx'))) ?_
    have hle : forall x', bv (beqL (f x') (f x)) * (bv (beqL x x') * (pow2 (k' * n) * pow2 k') + pow2 (k' * n)) <=
        bv (beqL x' x) * (pow2 (k' * n) * pow2 k') + bv (beqL (f x') (f x)) * pow2 (k' * n) := by
      intro x'
      rw [Nat.mul_add, Found.Pnp211.beqL_symm x x']
      refine Nat.add_le_add_right ?_ _
      cases beqL (f x') (f x) with
      | false => exact Nat.le_trans (Nat.le_of_eq (Nat.zero_mul _)) (Nat.zero_le _)
      | true => exact Nat.le_of_eq (Nat.one_mul _)
    refine Nat.le_trans (sumL_mono _ _ _ (fun x' _ => hle x')) ?_
    rw [sumL_add, sumL_mulR, sumL_mulR, sumL_bv, sumL_bv, hF x hxm, Nat.one_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hup x hxm)) _
  refine Nat.le_trans (sumL_mono _ _ _ hx) (Nat.le_of_eq ?_)
  rw [sumL_const_eq]

end Found.Owf68

#print axioms Found.Owf68.InL_filt_p
#print axioms Found.Owf68.flat_filt
#print axioms Found.Owf68.layer_hash
