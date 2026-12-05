/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 97. found/Owf97 -- the conditional leftover hash lemma (counting form): hashing the
  input w of a map Y extracts the entropy of w given Y(w).  For a part P of the n-bit inputs in
  which every class {w' in P : Y w' = Y w} has at least 2^m 2^(2e) elements, every test T on
  (seed s, y, z) satisfies
      sum_{w in P} sum_s [T(s, Y w, h_s w)] * 2^m * 2^e
        <= sum_{w in P} sum_s sum_z [T(s, Y w, z)] * 2^e + 2^(mn) 2^m |P|,
  i.e. (s, Y(w), h_s(w)) is 2^(-e)-close to (s, Y(w), uniform).  The proof applies the collision
  form of piece 61 to every class y (enumerated as all L-bit strings) and adds up.

    * cls: summing class sums over all y gives the sum over the inputs;
    * count_filt_true: the size of a filtered list;
    * cls_cond: the class size condition of piece 61 from the per-input condition;
    * cond_lhl: the bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf96

namespace Found.Owf97

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr mul_assoc')
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT sumL_const_eq)
open Found.Owf33 (N bv_mul sumL_mulL)
open Found.Owf35 (coll_flat)
open Found.Owf42 (pick bucket)
open Found.Owf52 (coll)
open Found.Owf55 (filt sumL_filt InL_filt count_filt)
open Found.Owf61 (lhl_lin_c)
open Found.Owf68 (InL_filt_p flat_filt)

/-- Summing class sums over all y gives the sum over the inputs. -/
theorem cls (L n : Nat) (Y : List Bool -> List Bool) (P : List Bool -> Bool) (F : List Bool -> List Bool -> Nat)
    (hY : forall w, w.length = n -> (Y w).length = L) :
    sumL (fun y => sumL (fun w => bv (P w && beqL (Y w) y) * F w y) (allBits n)) (allBits L) =
      sumL (fun w => bv (P w) * F w (Y w)) (allBits n) := by
  rw [sumL_swap _ (allBits n) (allBits L)]
  refine sumL_congr_mem _ _ _ (fun w hw => ?_)
  have hl := hY w (allBits_len n w hw)
  have e : forall y, bv (P w && beqL (Y w) y) * F w y = bv (P w) * (F w y * bv (beqL (Y w) y)) := by
    intro y
    rw [← bv_mul]
    generalize bv (P w) = a
    generalize bv (beqL (Y w) y) = b
    generalize F w y = c
    lib_nat
  rw [sumL_congr _ _ e, sumL_mulL (fun y => F w y * bv (beqL (Y w) y)), pick L (F w) (Y w) hl]

theorem count_filt_true (p : List Bool -> Bool) (A : List (List Bool)) :
    count (fun _ => true) (filt p A) = count p A := by
  rw [count_filt]
  exact Found.Owf3.count_ext _ _ (fun x => by cases p x <;> rfl) A

/-- The class size condition of the collision lemma. -/
theorem cls_cond (m n e : Nat) (Y : List Bool -> List Bool) (P : List Bool -> Bool) (y : List Bool)
    (hK : forall w, w.length = n -> P w = true ->
      pow2 m * pow2 (2 * e) <= count (fun w' => P w' && beqL (Y w') (Y w)) (allBits n)) :
    pow2 m * pow2 (2 * e) * coll (filt (fun w => P w && beqL (Y w) y) (allBits n)) <=
      count (fun _ => true) (filt (fun w => P w && beqL (Y w) y) (allBits n)) *
        count (fun _ => true) (filt (fun w => P w && beqL (Y w) y) (allBits n)) := by
  have hc : coll (filt (fun w => P w && beqL (Y w) y) (allBits n)) =
      count (fun _ => true) (filt (fun w => P w && beqL (Y w) y) (allBits n)) :=
    coll_flat _ (flat_filt _ n)
  rw [hc, Nat.mul_comm (pow2 m * pow2 (2 * e))]
  generalize hS : filt (fun w => P w && beqL (Y w) y) (allBits n) = S
  have hK2 : forall x, InL x S -> pow2 m * pow2 (2 * e) <= count (fun _ => true) S := by
    intro x hx
    rw [← hS] at hx ⊢
    have hp := InL_filt_p _ x _ hx
    have hl := allBits_len n x (InL_filt _ x _ hx)
    have hyx : Y x = y := Found.Owf2.beqL_eq _ _ (Found.Owf2.and_right hp)
    have t := hK x hl (Found.Owf2.and_left hp)
    rw [hyx] at t
    rw [count_filt_true]
    exact t
  cases S with
  | nil =>
    show 0 * _ <= 0 * 0
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  | cons x S' => exact Nat.mul_le_mul_left _ (hK2 x (Or.inl rfl))

/-- The conditional leftover hash lemma. -/
theorem cond_lhl (m n e L : Nat) (Y : List Bool -> List Bool) (P : List Bool -> Bool)
    (T : List Bool -> List Bool -> List Bool -> Bool)
    (hY : forall w, w.length = n -> (Y w).length = L)
    (hK : forall w, w.length = n -> P w = true ->
      pow2 m * pow2 (2 * e) <= count (fun w' => P w' && beqL (Y w') (Y w)) (allBits n)) :
    sumL (fun w => bv (P w) * sumL (fun s => bv (T s (Y w) (rT m w s))) (allBits (m * n))) (allBits n) *
        pow2 m * pow2 e <=
      sumL (fun w => bv (P w) * sumL (fun s => sumL (fun z => bv (T s (Y w) z)) (allBits m)) (allBits (m * n)))
          (allBits n) * pow2 e +
        pow2 (m * n) * pow2 m * count P (allBits n) := by
  have hy : forall y,
      sumL (fun w => bv (P w && beqL (Y w) y) * sumL (fun s => bv (T s y (rT m w s))) (allBits (m * n)))
          (allBits n) * pow2 m * pow2 e <=
        sumL (fun w => bv (P w && beqL (Y w) y) *
            sumL (fun s => sumL (fun z => bv (T s y z)) (allBits m)) (allBits (m * n))) (allBits n) * pow2 e +
          pow2 (m * n) * pow2 m * sumL (fun w => bv (P w && beqL (Y w) y) * 1) (allBits n) := by
    intro y
    have hS : forall x, InL x (filt (fun w => P w && beqL (Y w) y) (allBits n)) -> x.length = n :=
      fun x hx => allBits_len n x (InL_filt _ x _ hx)
    have h := lhl_lin_c m n e _ hS (cls_cond m n e Y P y hK) (fun s z => T s y z)
    have hK1 : count (fun _ => true) (filt (fun w => P w && beqL (Y w) y) (allBits n)) =
        sumL (fun w => bv (P w && beqL (Y w) y) * 1) (allBits n) := by
      rw [count_filt_true, ← sumL_bv]
      exact sumL_congr _ _ (fun w => (Nat.mul_one _).symm) _
    have eL : sumL (fun s => sumL (fun z => bv (T s y z) *
          (N m (filt (fun w => P w && beqL (Y w) y) (allBits n)) s z * pow2 m)) (allBits m)) (allBits (m * n)) =
        sumL (fun w => bv (P w && beqL (Y w) y) * sumL (fun s => bv (T s y (rT m w s))) (allBits (m * n)))
          (allBits n) * pow2 m := by
      have e1 : forall s, InL s (allBits (m * n)) ->
          sumL (fun z => bv (T s y z) * (N m (filt (fun w => P w && beqL (Y w) y) (allBits n)) s z * pow2 m))
            (allBits m) =
          sumL (fun w => bv (P w && beqL (Y w) y) * bv (T s y (rT m w s))) (allBits n) * pow2 m := by
        intro s hs
        rw [sumL_congr _ _ (fun z => (mul_assoc' _ _ _).symm), sumL_mulR,
          ← bucket m n _ hS s (allBits_len _ s hs) (T s y), sumL_filt]
      rw [sumL_congr_mem _ _ _ e1, sumL_mulR, sumL_swap _ (allBits n) (allBits (m * n))]
      refine congrArg (fun t => t * pow2 m) (sumL_congr _ _ (fun w => ?_) _)
      exact sumL_mulL (fun s => bv (T s y (rT m w s))) _ _
    have eR : sumL (fun s => sumL (fun z => bv (T s y z) *
          count (fun _ => true) (filt (fun w => P w && beqL (Y w) y) (allBits n))) (allBits m)) (allBits (m * n)) =
        sumL (fun w => bv (P w && beqL (Y w) y) *
          sumL (fun s => sumL (fun z => bv (T s y z)) (allBits m)) (allBits (m * n))) (allBits n) := by
      rw [sumL_congr _ _ (fun s => sumL_mulR (fun z => bv (T s y z)) _ (allBits m))]
      rw [sumL_mulR (fun s => sumL (fun z => bv (T s y z)) (allBits m)), hK1,
        Nat.mul_comm (sumL (fun s => sumL (fun z => bv (T s y z)) (allBits m)) (allBits (m * n))), ← sumL_mulR]
      refine sumL_congr _ _ (fun w => ?_) _
      rw [Nat.mul_one]
    rw [eL, eR, hK1] at h
    exact h
  have hs := sumL_mono _ _ (allBits L) (fun y _ => hy y)
  rw [sumL_mulR (fun y => sumL (fun w => bv (P w && beqL (Y w) y) * sumL (fun s => bv (T s y (rT m w s)))
      (allBits (m * n))) (allBits n) * pow2 m), sumL_mulR, sumL_add, sumL_mulR, sumL_mulL] at hs
  rw [cls L n Y P (fun w y => sumL (fun s => bv (T s y (rT m w s))) (allBits (m * n))) hY,
    cls L n Y P (fun w y => sumL (fun s => sumL (fun z => bv (T s y z)) (allBits m)) (allBits (m * n))) hY,
    cls L n Y P (fun _ _ => 1) hY] at hs
  refine Nat.le_trans hs (Nat.le_of_eq ?_)
  rw [sumL_congr _ _ (fun w => Nat.mul_one (bv (P w))), sumL_bv]

end Found.Owf97

#print axioms Found.Owf97.cls
#print axioms Found.Owf97.count_filt_true
#print axioms Found.Owf97.cls_cond
#print axioms Found.Owf97.cond_lhl
