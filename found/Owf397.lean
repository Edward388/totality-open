/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 397. found/Owf397 -- the leftover hash lemma inside the fibers, without fiber
  weights (T332, Liu--Pass forward for general one-way functions, C2e (b5) 3).

  Owf363.fib_lhl bounds one fiber; summing it over the classes with Owf396.class_all (instead of
  weighting every x by its fiber size, as Owf363.fiber_lhl does) gives the additive form
      sum_x [q (f x)] Rx x 2^m 2^e <= sum_x [q (f x)] (Ux x 2^e + 2^(mn) 2^m)
  whenever every fiber on the event q holds at least 2^m 2^(2e) inputs: on the event,
  Pr[T (s, f x, h_s x)] <= Pr[T (s, f x, z)] + 2^(-e).
    * clsL, clsR, cls0: the class sums of the two sides;
    * fiber_lhlU.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf396

namespace Found.Owf397

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv beqL_eq beqL_refl)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf33 (bv_mul sumL_mulL)
open Found.Owf360 (fib)
open Found.Owf363 (Rx Ux Wx fib_lhl)

section
variable (f : List Bool -> List Bool) (m n e : Nat) (T : List Bool -> List Bool -> List Bool -> Bool)

theorem clsL (q : List Bool -> Bool) (x0 : List Bool) (hq : q (f x0) = true) :
    sumL (fun x => bv (beqL (f x) (f x0)) * (bv (q (f x)) * (Rx f m n T x * pow2 m * pow2 e))) (allBits n) =
      Wx f m n T x0 * pow2 m * pow2 e := by
  have p1 : forall x, bv (beqL (f x) (f x0)) * (bv (q (f x)) * (Rx f m n T x * pow2 m * pow2 e)) =
      bv (beqL (f x) (f x0)) * Rx f m n T x * pow2 m * pow2 e := by
    intro x
    cases hb : beqL (f x) (f x0) with
    | false =>
      show 0 * _ = 0 * _ * _ * _
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    | true =>
      rw [beqL_eq _ _ hb, hq]
      show 1 * (1 * (Rx f m n T x * pow2 m * pow2 e)) = 1 * Rx f m n T x * pow2 m * pow2 e
      rw [Nat.one_mul, Nat.one_mul, Nat.one_mul]
  rw [sumL_congr _ _ p1, sumL_mulR, sumL_mulR]
  refine congrArg (fun t => t * pow2 m * pow2 e) ?_
  have p2 : forall x, bv (beqL (f x) (f x0)) * Rx f m n T x =
      sumL (fun s => bv (beqL (f x) (f x0) && T s (f x) (rT m x s))) (allBits (m * n)) := by
    intro x
    unfold Rx
    rw [<- sumL_mulL]
    exact sumL_congr _ _ (fun s => bv_mul _ _) _
  rw [sumL_congr _ _ p2]
  unfold Wx
  exact (sumL_swap _ _ _).symm

theorem ux_eq (x x0 : List Bool) (h : f x = f x0) : Ux f m n T x = Ux f m n T x0 := by
  unfold Ux
  rw [h]

theorem clsR (q : List Bool -> Bool) (x0 : List Bool) (hq : q (f x0) = true) :
    sumL (fun x => bv (beqL (f x) (f x0)) * (bv (q (f x)) * (Ux f m n T x * pow2 e + pow2 (m * n) * pow2 m)))
        (allBits n) =
      Ux f m n T x0 * fib f n x0 * pow2 e + pow2 (m * n) * pow2 m * fib f n x0 := by
  have p1 : forall x, bv (beqL (f x) (f x0)) * (bv (q (f x)) * (Ux f m n T x * pow2 e + pow2 (m * n) * pow2 m)) =
      bv (beqL (f x) (f x0)) * (Ux f m n T x0 * pow2 e + pow2 (m * n) * pow2 m) := by
    intro x
    cases hb : beqL (f x) (f x0) with
    | false =>
      show 0 * _ = 0 * _
      rw [Nat.zero_mul, Nat.zero_mul]
    | true =>
      have hfx := beqL_eq _ _ hb
      rw [hfx, hq, ux_eq f m n T x x0 hfx]
      show 1 * (1 * _) = 1 * _
      rw [Nat.one_mul]
  rw [sumL_congr _ _ p1, sumL_mulR, sumL_bv]
  show fib f n x0 * (Ux f m n T x0 * pow2 e + pow2 (m * n) * pow2 m) = _
  generalize Ux f m n T x0 = U
  generalize fib f n x0 = F
  generalize pow2 e = E
  generalize pow2 (m * n) * pow2 m = Z
  lib_nat

theorem cls0 (q : List Bool -> Bool) (x0 : List Bool) (hq : q (f x0) = false) (c : List Bool -> Nat) :
    sumL (fun x => bv (beqL (f x) (f x0)) * (bv (q (f x)) * c x)) (allBits n) = 0 := by
  have p1 : forall x, bv (beqL (f x) (f x0)) * (bv (q (f x)) * c x) = c x * 0 := by
    intro x
    cases hb : beqL (f x) (f x0) with
    | false => show 0 * _ = c x * 0; rw [Nat.zero_mul, Nat.mul_zero]
    | true =>
      rw [beqL_eq _ _ hb, hq]
      show 1 * (0 * c x) = c x * 0
      rw [Nat.one_mul, Nat.zero_mul, Nat.mul_zero]
  rw [sumL_congr _ _ p1, sumL_mulR, Nat.mul_zero]

theorem fiber_lhlU (q : List Bool -> Bool)
    (hK : forall x0, x0.length = n -> q (f x0) = true -> pow2 m * pow2 (2 * e) <= fib f n x0) :
    sumL (fun x => bv (q (f x)) * (Rx f m n T x * pow2 m * pow2 e)) (allBits n) <=
      sumL (fun x => bv (q (f x)) * (Ux f m n T x * pow2 e + pow2 (m * n) * pow2 m)) (allBits n) := by
  have h := Found.Owf396.class_all (allBits n) f (fun x => bv (q (f x)) * (Rx f m n T x * pow2 m * pow2 e))
    (fun x => bv (q (f x)) * (Ux f m n T x * pow2 e + pow2 (m * n) * pow2 m)) (fun x0 hx0 => by
      cases hq : q (f x0) with
      | false =>
        rw [cls0 f n q x0 hq, cls0 f n q x0 hq]
        exact Nat.le_refl 0
      | true =>
        rw [clsL f m n e T q x0 hq, clsR f m n e T q x0 hq]
        exact fib_lhl f m n e T x0 (hK x0 (allBits_len n x0 hx0) hq)) (fun _ => true)
  have e1 : forall (c : List Bool -> Nat), sumL (fun x => bv ((fun _ => true) (f x)) * c x) (allBits n) =
      sumL c (allBits n) := fun c => sumL_congr _ _ (fun x => Nat.one_mul (c x)) _
  rw [e1, e1] at h
  exact h
end

end Found.Owf397

#print axioms Found.Owf397.clsL
#print axioms Found.Owf397.ux_eq
#print axioms Found.Owf397.clsR
#print axioms Found.Owf397.cls0
#print axioms Found.Owf397.fiber_lhlU
