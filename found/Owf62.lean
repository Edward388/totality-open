/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 62. found/Owf62 -- the collision count of the all-length function Freg of a regular f:
  on every length N, coll(Freg(U_N)) * 2 <= 3 * 2^N (at most 1.5 times a one-to-one function).

    * coll_img_eq: coll(img F A) as a double sum of equality tests;
    * sumL_split3: a sum over N = n + m + r bits as a triple sum over s1, s and x;
    * col1: summing an equality indicator picks one term;
    * beqL_pre, bv3: equality tests of Freg outputs split into seed, extra seed and hash parts;
    * coll_Freg: the bound, from reg_hash (Owf53) with kf n + 1 hash bits.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf61

namespace Found.Owf62

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf21 (sumL_split)
open Found.Owf33 (sumL_mulL)
open Found.Owf36 (img count_img)
open Found.Owf41 (sumL_img beqL_app)
open Found.Owf48 (nOf)
open Found.Owf52 (coll Reg)
open Found.Owf53 (gH coll_gH reg_hash)
open Found.Owf58 (ones Nl Freg)
open Found.Owf60 (Freg_eq)

theorem coll_img_eq (F : List Bool -> List Bool) (A : List (List Bool)) :
    coll (img F A) = sumL (fun w => sumL (fun w' => bv (beqL (F w') (F w))) A) A := by
  unfold coll
  rw [sumL_img]
  refine sumL_congr _ _ (fun w => ?_) _
  rw [count_img, sumL_bv]

theorem sumL_split3 (g : List Bool -> Nat) (n m r : Nat) :
    sumL g (allBits (n + m + r)) =
      sumL (fun s1 => sumL (fun s => sumL (fun x => g (x ++ (s ++ s1))) (allBits n)) (allBits m)) (allBits r) := by
  rw [Nat.add_assoc, sumL_split (m + r) n]
  have e1 : forall x, sumL (fun t => g (x ++ t)) (allBits (m + r)) =
      sumL (fun s1 => sumL (fun s => g (x ++ (s ++ s1))) (allBits m)) (allBits r) := by
    intro x
    rw [sumL_split r m]
    exact sumL_swap (fun s s1 => g (x ++ (s ++ s1))) (allBits r) (allBits m)
  rw [sumL_congr _ _ e1 _]
  rw [sumL_swap (fun x s1 => sumL (fun s => g (x ++ (s ++ s1))) (allBits m)) (allBits r) (allBits n)]
  refine sumL_congr _ _ (fun s1 => ?_) _
  exact sumL_swap (fun x s => g (x ++ (s ++ s1))) (allBits m) (allBits n)

theorem col1 (j : Nat) (h : List Bool) (hl : h.length = j) (g : List Bool -> Nat) :
    sumL (fun y => bv (beqL y h) * g y) (allBits j) = g h := by
  rw [sumL_congr _ (fun y => g y * bv (beqL h y)) (fun y => by rw [Found.Pnp211.beqL_symm y h, Nat.mul_comm]) _]
  exact Found.Owf42.pick j g h hl

theorem beqL_pre (n : Nat) (A' A : List Bool) :
    beqL (ones n ++ false :: A') (ones n ++ false :: A) = beqL A' A := by
  rw [beqL_app _ _ _ _ rfl, Found.Owf2.beqL_refl]
  rfl

theorem bv3 (a b c : Bool) : bv ((a && b) && c) = bv b * (bv a * bv c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem coll_Freg (f : List Bool -> List Bool) (kf Lf : Nat -> Nat) (hr : forall n, Reg f n (kf n))
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (n r1 : Nat)
    (hn : nOf (Nl kf) (Nl kf n + r1) = n) :
    coll (img (Freg f kf) (allBits (Nl kf n + r1))) * 2 <= 3 * pow2 (Nl kf n + r1) := by
  let k := kf n + 1
  have inner : forall s1 s x, InL s1 (allBits r1) -> InL s (allBits (k * n)) -> InL x (allBits n) ->
      sumL (fun w' => bv (beqL (Freg f kf w') (Freg f kf (x ++ (s ++ s1))))) (allBits (n + k * n + r1)) =
        sumL (fun x' => bv (beqL (gH f k s x') (gH f k s x))) (allBits n) := by
    intro s1 s x hs1 hs hx
    have l1 := allBits_len r1 s1 hs1
    have l2 := allBits_len (k * n) s hs
    have l3 := allBits_len n x hx
    rw [sumL_split3 _ n (k * n) r1]
    have e1 : forall s1', InL s1' (allBits r1) ->
        sumL (fun s' => sumL (fun x' => bv (beqL (Freg f kf (x' ++ (s' ++ s1'))) (Freg f kf (x ++ (s ++ s1)))))
            (allBits n)) (allBits (k * n)) =
          bv (beqL s1' s1) * sumL (fun x' => bv (beqL (gH f k s x') (gH f k s x))) (allBits n) := by
      intro s1' hs1'
      have l1' := allBits_len r1 s1' hs1'
      have e2 : forall s', InL s' (allBits (k * n)) ->
          sumL (fun x' => bv (beqL (Freg f kf (x' ++ (s' ++ s1'))) (Freg f kf (x ++ (s ++ s1))))) (allBits n) =
            bv (beqL s1' s1) * (bv (beqL s' s) * sumL (fun x' => bv (beqL (gH f k s' x') (gH f k s x))) (allBits n)) := by
        intro s' hs'
        have l2' := allBits_len (k * n) s' hs'
        rw [← sumL_mulL, ← sumL_mulL]
        refine sumL_congr_mem _ _ _ (fun x' hx' => ?_)
        have l3' := allBits_len n x' hx'
        show bv (beqL (Freg f kf (x' ++ (s' ++ s1'))) (Freg f kf (x ++ (s ++ s1)))) =
          bv (beqL s1' s1) * (bv (beqL s' s) * bv (beqL (gH f k s' x') (gH f k s x)))
        rw [Freg_eq f kf n r1 x' s' s1' l3' l2' l1' hn, Freg_eq f kf n r1 x s s1 l3 l2 l1 hn, beqL_pre,
          beqL_app _ _ _ _ (by rw [Found.Owf37.len_app, Found.Owf37.len_app, l1, l2, l1', l2']),
          beqL_app _ _ _ _ (by rw [l2, l2'])]
        exact bv3 _ _ _
      rw [sumL_congr_mem _ _ _ e2, sumL_mulL]
      exact congrArg (HMul.hMul (bv (beqL s1' s1)))
        (col1 (k * n) s l2 (fun s' => sumL (fun x' => bv (beqL (gH f k s' x') (gH f k s x))) (allBits n)))
    rw [sumL_congr_mem _ _ _ e1]
    exact col1 r1 s1 l1 (fun _ => sumL (fun x' => bv (beqL (gH f k s x') (gH f k s x))) (allBits n))
  rw [coll_img_eq]
  show sumL (fun w => sumL (fun w' => bv (beqL (Freg f kf w') (Freg f kf w))) (allBits (n + k * n + r1)))
      (allBits (n + k * n + r1)) * 2 <= 3 * pow2 (n + k * n + r1)
  rw [sumL_split3 _ n (k * n) r1]
  have e3 : forall s1, InL s1 (allBits r1) ->
      sumL (fun s => sumL (fun x => sumL (fun w' => bv (beqL (Freg f kf w') (Freg f kf (x ++ (s ++ s1)))))
          (allBits (n + k * n + r1))) (allBits n)) (allBits (k * n)) =
        sumL (fun s => coll (img (gH f k s) (allBits n))) (allBits (k * n)) := by
    intro s1 hs1
    refine sumL_congr_mem _ _ _ (fun s hs => ?_)
    rw [coll_gH]
    exact sumL_congr_mem _ _ _ (fun x hx => inner s1 s x hs1 hs hx)
  rw [sumL_congr_mem _ _ _ e3, Found.Owf20.sumL_const_eq, Found.Owf6.count_const]
  have hh := reg_hash f k n (kf n) (Lf n) (hr n) (hlf n)
  generalize sumL (fun s => coll (img (gH f k s) (allBits n))) (allBits (k * n)) = C at hh ⊢
  have ek : pow2 k = pow2 (kf n) + pow2 (kf n) := rfl
  rw [ek] at hh
  rw [Found.Owf5.pow2_add, Found.Owf5.pow2_add]
  have hP := Found.Owf1.pow2_pos (kf n)
  generalize pow2 (kf n) = P at hh hP
  generalize pow2 (k * n) = Hs at hh ⊢
  generalize pow2 n = Z at hh ⊢
  generalize pow2 r1 = R
  have e4 : C * (P + P) = P * (C * 2) := by lib_nat
  have e5 : Z * (Hs * (P + P) + P * Hs) = P * (3 * (Z * Hs)) := by lib_nat
  rw [e4, e5] at hh
  have h6 := Found.Owf10.mul_cancel_le P _ _ hP hh
  have h7 := Nat.mul_le_mul_left R h6
  have e6 : bv true * R * C * 2 = R * (C * 2) := by
    show 1 * R * C * 2 = R * (C * 2)
    lib_nat
  have e7 : 3 * (Z * Hs * R) = R * (3 * (Z * Hs)) := by lib_nat
  rw [e6, e7]
  exact h7

end Found.Owf62

#print axioms Found.Owf62.coll_img_eq
#print axioms Found.Owf62.sumL_split3
#print axioms Found.Owf62.col1
#print axioms Found.Owf62.beqL_pre
#print axioms Found.Owf62.bv3
#print axioms Found.Owf62.coll_Freg
