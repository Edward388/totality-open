/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 401. found/Owf401 -- lifting the layer hash bound through extra summed parameters
  (T332, Liu--Pass forward for general one-way functions, C2e (b5) 5).

  The statistical step replaces the second hash rT d (f x) s2 inside sums over further
  parameters (z, R, u, a, zz).  A bound A_p M <= B_p + c_p for each parameter p sums to the
  same bound for the sum over p, with the parameter sums moved inside:
    * lift: sum_s sum_x sum_p W p s x * M <= sum_s sum_p V p s + sum_p c p;
    * hash_layerM: Owf400.hash_layerQ with one multiplier M = 2^d 2^e;
    * fib_ql: on the layer ql f n j, fibres inside the layer have at most 2^(j+1) inputs;
    * hash_ql: hash_layerM on the layer of Owf364.ql.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf400

namespace Found.Owf401

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf364 (ql)

theorem lift (S X P : List (List Bool)) (W : List Bool -> List Bool -> List Bool -> Nat) (V : List Bool -> List Bool -> Nat)
    (c : List Bool -> Nat) (M : Nat)
    (h : forall p, InL p P -> sumL (fun s => sumL (fun x => W p s x) X) S * M <= sumL (fun s => V p s) S + c p) :
    sumL (fun s => sumL (fun x => sumL (fun p => W p s x) P) X) S * M <=
      sumL (fun s => sumL (fun p => V p s) P) S + sumL c P := by
  have e1 : sumL (fun s => sumL (fun x => sumL (fun p => W p s x) P) X) S =
      sumL (fun p => sumL (fun s => sumL (fun x => W p s x) X) S) P := by
    rw [sumL_congr _ _ (fun s => sumL_swap (fun x p => W p s x) P X) S]
    exact sumL_swap (fun s p => sumL (fun x => W p s x) X) P S
  rw [e1, <- sumL_mulR]
  refine Nat.le_trans (sumL_mono _ _ _ h) (Nat.le_of_eq ?_)
  rw [sumL_add, sumL_swap]

section
variable (f : List Bool -> List Bool) (n L : Nat)

theorem hash_layerM (lay : List Bool -> Bool) (d e r q : Nat) (hlf : forall x, x.length = n -> (f x).length = L)
    (hfib : forall x, x.length = n -> lay x = true -> count (fun x' => lay x' && beqL (f x') (f x)) (allBits n) <= pow2 r)
    (hK : pow2 d * pow2 r * pow2 (2 * e) <= count lay (allBits n)) (T : List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun x => bv (lay x) * bv (T s (rT d (f x) s))) (allBits n)) (allBits (d * L + q)) *
        (pow2 d * pow2 e) <=
      sumL (fun s => sumL (fun z => bv (T s z)) (allBits d) * (count lay (allBits n) * pow2 e)) (allBits (d * L + q)) +
        pow2 q * (pow2 (d * L) * pow2 d * count lay (allBits n)) := by
  have h := Found.Owf400.hash_layerQ f n L lay d e r q hlf hfib hK T
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h (Nat.le_of_eq ?_))
  · rw [sumL_mulR, Found.Owf10.mul_assoc']
  · refine congrArg (fun t => t + _) ?_
    rw [<- sumL_mulR]
    exact sumL_congr _ _ (fun s => Found.Owf10.mul_assoc' _ _ _) _

theorem fib_ql (j : Nat) (x : List Bool) (hx : ql f n j (f x) = true) :
    count (fun x' => ql f n j (f x') && beqL (f x') (f x)) (allBits n) <= pow2 (j + 1) := by
  refine Nat.le_trans (Found.Owf2.count_mono _ (fun x' => beqL (f x') (f x)) (fun u hu => ?_) (allBits n)) ?_
  · cases hq : ql f n j (f u) with
    | false => rw [hq] at hu; exact Bool.noConfusion hu
    | true => rw [hq] at hu; exact hu
  · have h := Found.Owf360.fib_up f n x
    rw [Found.Owf364.lay_of f n j x hx] at h
    exact h

theorem hash_ql (j d e q : Nat) (hlf : forall x, x.length = n -> (f x).length = L)
    (hK : pow2 d * pow2 (j + 1) * pow2 (2 * e) <= count (fun x => ql f n j (f x)) (allBits n))
    (T : List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun x => bv (ql f n j (f x)) * bv (T s (rT d (f x) s))) (allBits n)) (allBits (d * L + q)) *
        (pow2 d * pow2 e) <=
      sumL (fun s => sumL (fun z => bv (T s z)) (allBits d) *
          (count (fun x => ql f n j (f x)) (allBits n) * pow2 e)) (allBits (d * L + q)) +
        pow2 q * (pow2 (d * L) * pow2 d * count (fun x => ql f n j (f x)) (allBits n)) :=
  hash_layerM f n L (fun x => ql f n j (f x)) d e (j + 1) q hlf (fun x _ hx => fib_ql f n j x hx) hK T

end

end Found.Owf401

#print axioms Found.Owf401.lift
#print axioms Found.Owf401.hash_layerM
#print axioms Found.Owf401.fib_ql
#print axioms Found.Owf401.hash_ql
