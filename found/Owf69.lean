/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 69. found/Owf69 -- the regular-OWF reduction (piece 55) on a layer S: if every x in S
  has exactly c preimages inside S (for instance S = all x with exactly c preimages), then for the
  hash h_s(x) = rT k' x s and any test ok(s, y, v), summing over x in S,
      c * R^2 <= U * sum_s coll(x in S |-> f x h_s x).
    * RegS, clsS, coll_gHS: the layer form of regularity, classes and collision counts;
    * sumR_clsS, sumC_clsS, per_seedS, reg_redS: piece 55 with S for the n-bit strings and c for 2^k.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf68

namespace Found.Owf69

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT len_rT)
open Found.Owf33 (bv_mul sumL_mulL)
open Found.Owf41 (beqL_app)
open Found.Owf52 (coll)
open Found.Owf53 (gH)
open Found.Owf54 (agg succ_sq)
open Found.Owf55 (filt sumL_filt count_filt InL_filt)

def RegS (f : List Bool -> List Bool) (S : List (List Bool)) (c : Nat) : Prop :=
  forall x, InL x S -> count (fun x' => beqL (f x') (f x)) S = c

theorem coll_gHS (f : List Bool -> List Bool) (k' : Nat) (S : List (List Bool)) (s : List Bool) :
    coll (Found.Owf36.img (gH f k' s) S) =
      sumL (fun x => sumL (fun x' => bv (beqL (gH f k' s x') (gH f k' s x))) S) S := by
  unfold coll
  rw [Found.Owf41.sumL_img]
  refine sumL_congr _ _ (fun x => ?_) _
  rw [Found.Owf36.count_img, sumL_bv]

def clsS (f : List Bool -> List Bool) (S : List (List Bool)) (x : List Bool) : List (List Bool) :=
  filt (fun x' => beqL (f x') (f x)) S

theorem sumR_clsS (f : List Bool -> List Bool) (S : List (List Bool)) (c : Nat) (hr : RegS f S c) (g : List Bool -> List Bool -> Bool) :
    sumL (fun x => count (fun x' => g (f x) x') (clsS f S x)) S =
      c * sumL (fun x' => bv (g (f x') x')) S := by
  have e1 : forall x, count (fun x' => g (f x) x') (clsS f S x) =
      sumL (fun x' => bv (beqL (f x') (f x)) * bv (g (f x') x')) S := by
    intro x
    rw [clsS, count_filt, ← sumL_bv]
    refine sumL_congr _ _ (fun x' => ?_) _
    rw [bv_mul]
    cases e : beqL (f x') (f x) with
    | false => rfl
    | true =>
      show bv (g (f x) x') = bv (g (f x') x')
      rw [Found.Owf2.beqL_eq _ _ e]
  rw [sumL_congr _ _ e1, sumL_swap (fun x x' => bv (beqL (f x') (f x)) * bv (g (f x') x')) S S]
  rw [← sumL_mulL]
  refine sumL_congr_mem _ _ _ (fun x' hx' => ?_)
  rw [sumL_mulR (fun x => bv (beqL (f x') (f x))), sumL_bv, Nat.mul_comm]
  rw [Found.Owf3.count_ext _ (fun x => beqL (f x) (f x')) (fun x => Found.Pnp211.beqL_symm _ _), hr x' hx']
  exact Nat.mul_comm _ _

/-- The class sum of hash collisions is 2^k times the collision count of F_s. -/
theorem sumC_clsS (f : List Bool -> List Bool) (n k' L : Nat) (S : List (List Bool)) (c : Nat) (hS : forall x, InL x S -> x.length = n) (hr : RegS f S c)
    (hlf : forall x, x.length = n -> (f x).length = L) (s : List Bool) :
    sumL (fun x => sumL (fun x1 => count (fun x2 => beqL (rT k' x2 s) (rT k' x1 s)) (clsS f S x)) (clsS f S x)) S =
      c * coll (Found.Owf36.img (gH f k' s) S) := by
  rw [coll_gHS]
  have e1 : forall x, sumL (fun x1 => count (fun x2 => beqL (rT k' x2 s) (rT k' x1 s)) (clsS f S x)) (clsS f S x) =
      sumL (fun x1 => bv (beqL (f x1) (f x)) *
        sumL (fun x2 => bv (beqL (gH f k' s x2) (gH f k' s x1))) S) S := by
    intro x
    rw [clsS, sumL_filt]
    refine sumL_congr_mem _ _ _ (fun x1 hx1 => ?_)
    rw [count_filt, ← sumL_bv]
    cases e : beqL (f x1) (f x) with
    | false =>
      show 0 * _ = 0 * _
      rw [Nat.zero_mul, Nat.zero_mul]
    | true =>
      show 1 * _ = 1 * _
      rw [Nat.one_mul, Nat.one_mul]
      refine sumL_congr_mem _ _ _ (fun x2 hx2 => ?_)
      have h12 := beqL_app (f x2) (f x1) (rT k' x2 s) (rT k' x1 s)
        (by rw [hlf x2 (hS x2 hx2), hlf x1 (hS x1 hx1)])
      show bv (beqL (f x2) (f x) && beqL (rT k' x2 s) (rT k' x1 s)) = bv (beqL (f x2 ++ rT k' x2 s) (f x1 ++ rT k' x1 s))
      rw [h12, Found.Owf2.beqL_eq _ _ e]
  rw [sumL_congr _ _ e1, sumL_swap (fun x x1 => bv (beqL (f x1) (f x)) *
    sumL (fun x2 => bv (beqL (gH f k' s x2) (gH f k' s x1))) S) S S, ← sumL_mulL]
  refine sumL_congr_mem _ _ _ (fun x1 hx1 => ?_)
  rw [sumL_mulR (fun x => bv (beqL (f x1) (f x))), sumL_bv, Nat.mul_comm]
  rw [Found.Owf3.count_ext _ (fun x => beqL (f x) (f x1)) (fun x => Found.Pnp211.beqL_symm _ _), hr x1 hx1]
  exact Nat.mul_comm _ _

/-- One seed: 2^k R_s^2 <= U_s coll_s. -/
theorem per_seedS (f : List Bool -> List Bool) (n k' L : Nat) (S : List (List Bool)) (c : Nat) (hS : forall x, InL x S -> x.length = n) (hr : RegS f S c)
    (hlf : forall x, x.length = n -> (f x).length = L) (ok : List Bool -> List Bool -> List Bool -> Bool)
    (s : List Bool) (hs : s.length = k' * n) :
    (c * sumL (fun x => bv (ok s (f x) (rT k' x s))) S) *
        (c * sumL (fun x => bv (ok s (f x) (rT k' x s))) S) <=
      sumL (fun x => count (fun v => ok s (f x) v) (allBits k')) S *
        (c * coll (Found.Owf36.img (gH f k' s) S)) := by
  rw [← sumR_clsS f S c hr (fun y x' => ok s y (rT k' x' s)), ← sumC_clsS f n k' L S c hS hr hlf s]
  apply agg
  intro x _
  exact succ_sq k' (clsS f S x) (fun x' => rT k' x' s)
    (fun x' hx' => len_rT k' x' s (by rw [hs, hS x' (InL_filt _ x' _ hx'), Nat.mul_comm])) (ok s (f x))

/-- The reduction bound summed over seeds. -/
theorem reg_redS (f : List Bool -> List Bool) (n k' L : Nat) (S : List (List Bool)) (c : Nat) (hc : 1 <= c) (hS : forall x, InL x S -> x.length = n) (hr : RegS f S c)
    (hlf : forall x, x.length = n -> (f x).length = L) (ok : List Bool -> List Bool -> List Bool -> Bool) :
    c * (sumL (fun s => sumL (fun x => bv (ok s (f x) (rT k' x s))) S) (allBits (k' * n)) *
        sumL (fun s => sumL (fun x => bv (ok s (f x) (rT k' x s))) S) (allBits (k' * n))) <=
      sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits k')) S) (allBits (k' * n)) *
        sumL (fun s => coll (Found.Owf36.img (gH f k' s) S)) (allBits (k' * n)) := by
  have h := agg (fun s => c * sumL (fun x => bv (ok s (f x) (rT k' x s))) S)
    (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits k')) S)
    (fun s => c * coll (Found.Owf36.img (gH f k' s) S)) (allBits (k' * n))
    (fun s hs => per_seedS f n k' L S c hS hr hlf ok s (allBits_len _ s hs))
  rw [sumL_mulL, sumL_mulL] at h
  generalize sumL (fun s => sumL (fun x => bv (ok s (f x) (rT k' x s))) S) (allBits (k' * n)) = R at h ⊢
  generalize sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits k')) S) (allBits (k' * n)) = U at h ⊢
  generalize sumL (fun s => coll (Found.Owf36.img (gH f k' s) S)) (allBits (k' * n)) = C at h ⊢
  apply Found.Owf10.mul_cancel_le (c) _ _ hc
  have e1 : c * R * (c * R) = c * (c * (R * R)) := by lib_nat
  have e2 : U * (c * C) = c * (U * C) := by lib_nat
  rw [e1, e2] at h
  exact h

end Found.Owf69

#print axioms Found.Owf69.coll_gHS
#print axioms Found.Owf69.sumR_clsS
#print axioms Found.Owf69.sumC_clsS
#print axioms Found.Owf69.per_seedS
#print axioms Found.Owf69.reg_redS
