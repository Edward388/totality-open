/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 363. found/Owf363 -- hashing inside the fibers: an inverter for the hashed function
  gives an inverter for f (T332, Liu--Pass forward for general one-way functions, C2d 2).

  For a test T s y z (for instance: an inverter for x |-> (s, f x, h_s x) succeeds on (s, y, z))
  and an event q on images whose fibers hold at least 2^m 2^(2e) inputs, the leftover hash lemma
  (Owf362) on every fiber, weighted by the fiber size, gives
      sum_x Rx x * [q (f x)] fib x * 2^m 2^e
        <= sum_x [q (f x)] (Ux x * fib x * 2^e + 2^(mn) 2^m fib x),
  where Rx x counts the seeds s with T s (f x) (h_s x) and Ux x the pairs (s, z) with
  T s (f x) z (the hash value replaced by a uniform z).
    * cls_fib, cls_sum: the fiber of x as a filtered list;
    * fib_lhl: the leftover hash lemma on one fiber;
    * pick: summing the fiber indicator over x0;
    * fiber_lhl: the weighted bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf362

namespace Found.Owf363

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv beqL_eq beqL_refl)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf33 (bv_mul sumL_mulL)
open Found.Owf55 (filt cls sumL_filt count_filt InL_filt)
open Found.Owf360 (fib)

section
variable (f : List Bool -> List Bool) (m n e : Nat) (T : List Bool -> List Bool -> List Bool -> Bool)

def Rx (x : List Bool) : Nat := sumL (fun s => bv (T s (f x) (rT m x s))) (allBits (m * n))

def Ux (x : List Bool) : Nat := sumL (fun s => sumL (fun z => bv (T s (f x) z)) (allBits m)) (allBits (m * n))

def Wx (x0 : List Bool) : Nat :=
  sumL (fun s => sumL (fun x => bv (beqL (f x) (f x0) && T s (f x) (rT m x s))) (allBits n)) (allBits (m * n))

theorem cls_fib (x0 : List Bool) : count (fun _ => true) (cls f n x0) = fib f n x0 := by
  unfold cls
  rw [count_filt]
  exact Found.Owf3.count_ext _ _ (fun x => by cases beqL (f x) (f x0) <;> rfl) _

theorem cls_sum (x0 s : List Bool) :
    sumL (fun x => bv (T s (f x0) (rT m x s))) (cls f n x0) =
      sumL (fun x => bv (beqL (f x) (f x0) && T s (f x) (rT m x s))) (allBits n) := by
  unfold cls
  rw [sumL_filt]
  refine sumL_congr _ _ (fun x => ?_) _
  cases h : beqL (f x) (f x0) with
  | false =>
    show 0 * bv (T s (f x0) (rT m x s)) = 0
    exact Nat.zero_mul _
  | true =>
    rw [beqL_eq _ _ h]
    exact bv_mul _ _

theorem fib_lhl (x0 : List Bool) (hK : pow2 m * pow2 (2 * e) <= fib f n x0) :
    Wx f m n T x0 * pow2 m * pow2 e <= Ux f m n T x0 * fib f n x0 * pow2 e + pow2 (m * n) * pow2 m * fib f n x0 := by
  have hS : forall x, InL x (cls f n x0) -> x.length = n := fun x hx => allBits_len n x (InL_filt _ x _ hx)
  have h := (Found.Owf362.lhl_lin m n e (cls f n x0) hS (Found.Owf68.flat_filt _ n)
    (Nat.le_trans hK (Nat.le_of_eq (cls_fib f n x0).symm)) (fun s z => T s (f x0) z)).1
  rw [cls_fib] at h
  have eW : Wx f m n T x0 * pow2 m =
      sumL (fun s => sumL (fun x => bv (T s (f x0) (rT m x s))) (cls f n x0) * pow2 m) (allBits (m * n)) := by
    unfold Wx
    rw [<- sumL_mulR]
    exact sumL_congr _ _ (fun s => by rw [cls_sum]) _
  have eU : Ux f m n T x0 * fib f n x0 =
      sumL (fun s => sumL (fun z => bv (T s (f x0) z)) (allBits m) * fib f n x0) (allBits (m * n)) := by
    unfold Ux
    rw [<- sumL_mulR]
  rw [eW, eU]
  exact h

theorem pick (x : List Bool) (q : List Bool -> Bool) (G : Nat) :
    sumL (fun x0 => bv (q (f x0)) * (bv (beqL (f x) (f x0)) * G)) (allBits n) = G * (bv (q (f x)) * fib f n x) := by
  have e1 : forall x0, bv (q (f x0)) * (bv (beqL (f x) (f x0)) * G) = G * (bv (q (f x)) * bv (beqL (f x0) (f x))) := by
    intro x0
    cases h : beqL (f x) (f x0) with
    | false =>
      rw [Found.Owf340.beqL_comm (f x0) (f x), h]
      show bv (q (f x0)) * (0 * G) = G * (bv (q (f x)) * 0)
      rw [Nat.zero_mul, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
    | true =>
      rw [<- beqL_eq _ _ h, beqL_refl]
      show bv (q (f x)) * (1 * G) = G * (bv (q (f x)) * 1)
      rw [Nat.one_mul, Nat.mul_one, Nat.mul_comm]
  rw [sumL_congr _ _ e1, sumL_mulL, sumL_mulL, sumL_bv]
  rfl

theorem fiber_lhl (q : List Bool -> Bool) (hK : forall x0, x0.length = n -> q (f x0) = true -> pow2 m * pow2 (2 * e) <= fib f n x0) :
    sumL (fun x => Rx f m n T x * (bv (q (f x)) * fib f n x)) (allBits n) * pow2 m * pow2 e <=
      sumL (fun x => bv (q (f x)) * (Ux f m n T x * fib f n x * pow2 e + pow2 (m * n) * pow2 m * fib f n x)) (allBits n) := by
  have step : forall x0, InL x0 (allBits n) ->
      bv (q (f x0)) * (Wx f m n T x0 * pow2 m * pow2 e) <=
        bv (q (f x0)) * (Ux f m n T x0 * fib f n x0 * pow2 e + pow2 (m * n) * pow2 m * fib f n x0) := by
    intro x0 hx0
    cases hq : q (f x0) with
    | false =>
      show 0 * _ <= 0 * _
      rw [Nat.zero_mul, Nat.zero_mul]
      exact Nat.le_refl 0
    | true =>
      exact Nat.mul_le_mul_left _ (fib_lhl f m n e T x0 (hK x0 (allBits_len n x0 hx0) hq))
  refine Nat.le_trans (Nat.le_of_eq ?_) (sumL_mono _ _ _ step)
  have e2 : sumL (fun x0 => bv (q (f x0)) * (Wx f m n T x0 * pow2 m * pow2 e)) (allBits n) =
      sumL (fun x0 => bv (q (f x0)) * Wx f m n T x0) (allBits n) * pow2 m * pow2 e := by
    rw [Found.Owf10.mul_assoc' _ (pow2 m), <- sumL_mulR]
    exact sumL_congr _ _ (fun x0 => by
      rw [Found.Owf10.mul_assoc' (Wx f m n T x0), Found.Owf10.mul_assoc']) _
  rw [e2]
  refine congrArg (fun t => t * pow2 m * pow2 e) ?_
  have e3 : forall x0, bv (q (f x0)) * Wx f m n T x0 =
      sumL (fun s => sumL (fun x => bv (q (f x0)) * (bv (beqL (f x) (f x0)) * bv (T s (f x) (rT m x s)))) (allBits n))
        (allBits (m * n)) := by
    intro x0
    unfold Wx
    rw [<- sumL_mulL]
    exact sumL_congr _ _ (fun s => by
      rw [<- sumL_mulL]
      exact sumL_congr _ _ (fun x => congrArg (fun t => bv (q (f x0)) * t) (bv_mul _ _).symm) _) _
  rw [sumL_congr _ _ e3]
  rw [sumL_swap (fun x0 s => sumL (fun x => bv (q (f x0)) * (bv (beqL (f x) (f x0)) * bv (T s (f x) (rT m x s)))) (allBits n))]
  have e4 : forall s, sumL (fun x0 => sumL (fun x => bv (q (f x0)) * (bv (beqL (f x) (f x0)) * bv (T s (f x) (rT m x s))))
      (allBits n)) (allBits n) =
      sumL (fun x => bv (T s (f x) (rT m x s)) * (bv (q (f x)) * fib f n x)) (allBits n) := by
    intro s
    rw [sumL_swap (fun x0 x => bv (q (f x0)) * (bv (beqL (f x) (f x0)) * bv (T s (f x) (rT m x s))))]
    exact sumL_congr _ _ (fun x => pick f n x q _) _
  rw [sumL_congr _ _ e4]
  rw [sumL_swap (fun s x => bv (T s (f x) (rT m x s)) * (bv (q (f x)) * fib f n x))]
  exact sumL_congr _ _ (fun x => (sumL_mulR (fun s => bv (T s (f x) (rT m x s))) _ _).symm) _

end

end Found.Owf363

#print axioms Found.Owf363.cls_fib
#print axioms Found.Owf363.cls_sum
#print axioms Found.Owf363.fib_lhl
#print axioms Found.Owf363.pick
#print axioms Found.Owf363.fiber_lhl
