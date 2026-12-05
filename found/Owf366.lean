/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 366. found/Owf366 -- the regular-OWF reduction on a set whose class sizes lie
  between c and C (T332, Liu--Pass forward for general one-way functions, C2d').

  Owf69.per_seedS and reg_redS assume every class of S has exactly c elements.  With
  c <= #{x' in S : f x' = f x} <= C for all x in S the same Cauchy--Schwarz argument gives
      (c R) (c R) <= U (C Coll),
  R = #{(s, x) : ok(s, f x, h_s x)}, U = #{(s, x, v) : ok(s, f x, v)},
  Coll = sum_s coll(x in S |-> f x h_s x): no additive term, so a hash with fewer bits than the
  entropy of x given f x keeps strong one-wayness (the multiplicative form used by Liu--Pass).
    * sumR_gen, sumC_gen: the class sums with the class sizes as weights;
    * per_seed_low: one seed;
    * red_low: summed over seeds.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf365

namespace Found.Owf366

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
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
open Found.Owf69 (clsS coll_gHS)

theorem sumR_gen (f : List Bool -> List Bool) (S : List (List Bool)) (g : List Bool -> List Bool -> Bool) :
    sumL (fun x => count (fun x' => g (f x) x') (clsS f S x)) S =
      sumL (fun x' => count (fun x => beqL (f x) (f x')) S * bv (g (f x') x')) S := by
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
  refine sumL_congr _ _ (fun x' => ?_) _
  rw [sumL_mulR (fun x => bv (beqL (f x') (f x))), sumL_bv]
  rw [Found.Owf3.count_ext _ (fun x => beqL (f x) (f x')) (fun x => Found.Pnp211.beqL_symm _ _)]

theorem sumC_gen (f : List Bool -> List Bool) (n k' L : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n)
    (hlf : forall x, x.length = n -> (f x).length = L) (s : List Bool) :
    sumL (fun x => sumL (fun x1 => count (fun x2 => beqL (rT k' x2 s) (rT k' x1 s)) (clsS f S x)) (clsS f S x)) S =
      sumL (fun x1 => count (fun x => beqL (f x) (f x1)) S *
        sumL (fun x2 => bv (beqL (gH f k' s x2) (gH f k' s x1))) S) S := by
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
    sumL (fun x2 => bv (beqL (gH f k' s x2) (gH f k' s x1))) S) S S]
  refine sumL_congr _ _ (fun x1 => ?_) _
  rw [sumL_mulR (fun x => bv (beqL (f x1) (f x))), sumL_bv]
  rw [Found.Owf3.count_ext _ (fun x => beqL (f x) (f x1)) (fun x => Found.Pnp211.beqL_symm _ _)]

theorem per_seed_low (f : List Bool -> List Bool) (n k' L : Nat) (S : List (List Bool)) (c C : Nat)
    (hS : forall x, InL x S -> x.length = n)
    (hlo : forall x, InL x S -> c <= count (fun x' => beqL (f x') (f x)) S)
    (hhi : forall x, InL x S -> count (fun x' => beqL (f x') (f x)) S <= C)
    (hlf : forall x, x.length = n -> (f x).length = L) (ok : List Bool -> List Bool -> List Bool -> Bool)
    (s : List Bool) (hs : s.length = k' * n) :
    (c * sumL (fun x => bv (ok s (f x) (rT k' x s))) S) *
        (c * sumL (fun x => bv (ok s (f x) (rT k' x s))) S) <=
      sumL (fun x => count (fun v => ok s (f x) v) (allBits k')) S *
        (C * coll (Found.Owf36.img (gH f k' s) S)) := by
  have hA := agg (fun x => count (fun x' => ok s (f x) (rT k' x' s)) (clsS f S x))
    (fun x => count (fun v => ok s (f x) v) (allBits k'))
    (fun x => sumL (fun x1 => count (fun x2 => beqL (rT k' x2 s) (rT k' x1 s)) (clsS f S x)) (clsS f S x)) S
    (fun x _ => succ_sq k' (clsS f S x) (fun x' => rT k' x' s)
      (fun x' hx' => len_rT k' x' s (by rw [hs, hS x' (InL_filt _ x' _ hx'), Nat.mul_comm])) (ok s (f x)))
  have hR : c * sumL (fun x => bv (ok s (f x) (rT k' x s))) S <=
      sumL (fun x => count (fun x' => ok s (f x) (rT k' x' s)) (clsS f S x)) S := by
    rw [sumR_gen f S (fun y x' => ok s y (rT k' x' s)), <- sumL_mulL]
    refine sumL_mono _ _ _ (fun x hx => Nat.mul_le_mul_right _ ?_)
    exact hlo x hx
  have hC : sumL (fun x => sumL (fun x1 => count (fun x2 => beqL (rT k' x2 s) (rT k' x1 s)) (clsS f S x)) (clsS f S x)) S <=
      C * coll (Found.Owf36.img (gH f k' s) S) := by
    rw [sumC_gen f n k' L S hS hlf s, coll_gHS, <- sumL_mulL]
    refine sumL_mono _ _ _ (fun x1 hx1 => Nat.mul_le_mul_right _ ?_)
    exact hhi x1 hx1
  exact Nat.le_trans (Nat.mul_le_mul hR hR) (Nat.le_trans hA (Nat.mul_le_mul_left _ hC))

theorem red_low (f : List Bool -> List Bool) (n k' L : Nat) (S : List (List Bool)) (c C : Nat)
    (hS : forall x, InL x S -> x.length = n)
    (hlo : forall x, InL x S -> c <= count (fun x' => beqL (f x') (f x)) S)
    (hhi : forall x, InL x S -> count (fun x' => beqL (f x') (f x)) S <= C)
    (hlf : forall x, x.length = n -> (f x).length = L) (ok : List Bool -> List Bool -> List Bool -> Bool) :
    (c * sumL (fun s => sumL (fun x => bv (ok s (f x) (rT k' x s))) S) (allBits (k' * n))) *
        (c * sumL (fun s => sumL (fun x => bv (ok s (f x) (rT k' x s))) S) (allBits (k' * n))) <=
      sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits k')) S) (allBits (k' * n)) *
        (C * sumL (fun s => coll (Found.Owf36.img (gH f k' s) S)) (allBits (k' * n))) := by
  have h := agg (fun s => c * sumL (fun x => bv (ok s (f x) (rT k' x s))) S)
    (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits k')) S)
    (fun s => C * coll (Found.Owf36.img (gH f k' s) S)) (allBits (k' * n))
    (fun s hs => per_seed_low f n k' L S c C hS hlo hhi hlf ok s (allBits_len _ s hs))
  rw [sumL_mulL, sumL_mulL] at h
  exact h

end Found.Owf366

#print axioms Found.Owf366.sumR_gen
#print axioms Found.Owf366.sumC_gen
#print axioms Found.Owf366.per_seed_low
#print axioms Found.Owf366.red_low
