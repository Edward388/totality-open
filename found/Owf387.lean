/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 387. found/Owf387 -- the hard-core inequalities summed over the advice give the
  hybrid bound (T332, Liu--Pass forward for general one-way functions, C2e (b3) 8).

  With G1 U and G0 U the two sides of Owf384 for the distinguisher with advice tail U (step j
  uses tk (G - (j+1)) U), and hh j the hybrid with m + j real bits and G - j uniform bits summed
  over the layer points x, the rests s2 and z:
    * sum_layer: sum_U sum_x c x rS (P U x) G = sN (2 sum_x c x Y x j) G when the advice sum of
      step j is 2^(j+1) Y x j;
    * hh, G1, G0; sum_G1, sum_G0;
    * hyb_bound: if (G1 U + G1 U) E <= G0 U E + Z for every advice U, then
        hh G 2^G (E + E) <= hh 0 (E + E) + 2^G Z.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf386

namespace Found.Owf387

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (mul_assoc' mul_comm')
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf33 (sumL_mulL)
open Found.Owf37 (tk)
open Found.Owf372 (sN)
open Found.Owf375 (HY)
open Found.Owf378 (nb_sum)
open Found.Owf381 (rS rS_congr)
open Found.Owf382 (H1u H0u)
open Found.Owf385 (sum_rS rS_mulL rS_sN)
open Found.Owf386 (sN_mulL sN_congr blkU1 blkU0)

theorem ar1 (c p Y : Nat) : c * ((p + p) * Y) = p * (c * (2 * Y)) := by lib_nat

theorem ar2 (c Y : Nat) : c * (2 * Y) = 2 * (c * Y) := by lib_nat

theorem sum_layer (c : List Bool -> Nat) (P : List Bool -> List Bool -> Nat -> Nat) (Yf : List Bool -> Nat -> Nat)
    (A AU : List (List Bool)) (G : Nat)
    (hP : forall x j, j < G -> sumL (fun U => P U x j) AU = pow2 (j + 1) * Yf x j) :
    sumL (fun U => sumL (fun x => c x * rS (P U x) G) A) AU =
      sN (fun j => 2 * sumL (fun x => c x * Yf x j) A) G := by
  rw [sumL_swap (fun U x => c x * rS (P U x) G) A AU]
  refine Eq.trans (sumL_congr_mem _ (fun x => rS (fun j => pow2 j * (c x * (2 * Yf x j))) G) _ (fun x _ => ?_)) ?_
  · rw [sumL_mulL, sum_rS, <- rS_mulL]
    refine rS_congr _ _ G (fun j hj => ?_)
    show c x * sumL (fun U => P U x j) AU = _
    rw [hP x j hj]
    exact ar1 _ _ _
  · rw [sum_rS (fun x j => pow2 j * (c x * (2 * Yf x j))) A G, <- rS_sN]
    refine rS_congr _ _ G (fun j _ => ?_)
    show sumL (fun x => pow2 j * (c x * (2 * Yf x j))) A = pow2 j * (2 * sumL (fun x => c x * Yf x j) A)
    rw [sumL_mulL, <- sumL_mulL (fun x => c x * Yf x j) 2]
    refine congrArg (fun q => pow2 j * q) (sumL_congr_mem _ _ _ (fun x _ => ar2 _ _))

def hh (Tz : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool) (lay : List Bool -> Bool)
    (n r1 zl m G C : Nat) (j : Nat) : Nat :=
  sumL (fun x => bv (lay x) * sumL (fun s2 => sumL (fun z => HY (Tz x s2 z) x (m + j) (G - j)) (allBits zl) * C)
    (allBits r1)) (allBits n)

def G1 (Tz : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool) (lay : List Bool -> Bool)
    (n r1 zl m G C : Nat) (U : List Bool) : Nat :=
  sumL (fun x => bv (lay x) * rS (fun j => sumL (fun s2 => sumL (fun z =>
    H1u (Tz x s2 z) x (m + j) (G - (j + 1)) (tk (G - (j + 1)) U)) (allBits zl) * C) (allBits r1)) G) (allBits n)

def G0 (Tz : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool) (lay : List Bool -> Bool)
    (n r1 zl m G C : Nat) (U : List Bool) : Nat :=
  sumL (fun x => bv (lay x) * rS (fun j => sumL (fun s2 => sumL (fun z =>
    H0u (Tz x s2 z) x (m + j) (G - (j + 1)) (tk (G - (j + 1)) U)) (allBits zl) * C) (allBits r1)) G) (allBits n)

theorem sum_G1 (Tz : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool) (lay : List Bool -> Bool)
    (n r1 zl m G C : Nat) :
    sumL (G1 Tz lay n r1 zl m G C) (allBits G) = sN (fun j => 2 * hh Tz lay n r1 zl m G C (j + 1)) G :=
  sum_layer (fun x => bv (lay x))
    (fun U x j => sumL (fun s2 => sumL (fun z =>
      H1u (Tz x s2 z) x (m + j) (G - (j + 1)) (tk (G - (j + 1)) U)) (allBits zl) * C) (allBits r1))
    (fun x j => sumL (fun s2 => sumL (fun z => HY (Tz x s2 z) x (m + j + 1) (G - (j + 1))) (allBits zl) * C)
      (allBits r1))
    (allBits n) (allBits G) G
    (fun x j hj => blkU1 (Tz x) x m j G C (allBits r1) (allBits zl) hj)

theorem sum_G0 (Tz : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool) (lay : List Bool -> Bool)
    (n r1 zl m G C : Nat) :
    sumL (G0 Tz lay n r1 zl m G C) (allBits G) = sN (fun j => 2 * hh Tz lay n r1 zl m G C j) G :=
  sum_layer (fun x => bv (lay x))
    (fun U x j => sumL (fun s2 => sumL (fun z =>
      H0u (Tz x s2 z) x (m + j) (G - (j + 1)) (tk (G - (j + 1)) U)) (allBits zl) * C) (allBits r1))
    (fun x j => sumL (fun s2 => sumL (fun z => HY (Tz x s2 z) x (m + j) (G - j)) (allBits zl) * C)
      (allBits r1))
    (allBits n) (allBits G) G
    (fun x j hj => blkU0 (Tz x) x m j G C (allBits r1) (allBits zl) hj)

theorem hyb_bound (Tz : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool) (lay : List Bool -> Bool)
    (n r1 zl m G C E Z : Nat)
    (hU : forall U, InL U (allBits G) ->
      (G1 Tz lay n r1 zl m G C U + G1 Tz lay n r1 zl m G C U) * E <= G0 Tz lay n r1 zl m G C U * E + Z) :
    hh Tz lay n r1 zl m G C G * pow2 G * (E + E) <= hh Tz lay n r1 zl m G C 0 * (E + E) + pow2 G * Z := by
  have hs := sumL_mono _ _ (allBits G) hU
  rw [sumL_add, sumL_mulR, sumL_mulR, Found.Owf380.const_sum, sumL_add, sum_G1, sum_G0] at hs
  let h := hh Tz lay n r1 zl m G C
  apply nb_sum h (E + E) (pow2 G * Z) G
  have e1 : sN (fun j => h (j + 1) * 2 * (E + E)) G =
      (sN (fun j => 2 * h (j + 1)) G + sN (fun j => 2 * h (j + 1)) G) * E := by
    have : (sN (fun j => 2 * h (j + 1)) G + sN (fun j => 2 * h (j + 1)) G) * E =
        (E + E) * sN (fun j => 2 * h (j + 1)) G := by lib_nat
    rw [this, <- sN_mulL]
    exact sN_congr _ _ G (fun j _ => by lib_nat)
  have e2 : sN (fun j => h j * (E + E)) G = sN (fun j => 2 * h j) G * E := by
    rw [Nat.mul_comm (sN _ G) E, <- sN_mulL]
    exact sN_congr _ _ G (fun j _ => by lib_nat)
  rw [e1, e2]
  refine Nat.le_trans hs (Nat.le_of_eq ?_)
  rw [Nat.mul_comm Z (pow2 G)]

end Found.Owf387

#print axioms Found.Owf387.ar1
#print axioms Found.Owf387.ar2
#print axioms Found.Owf387.sum_layer
#print axioms Found.Owf387.sum_G1
#print axioms Found.Owf387.sum_G0
#print axioms Found.Owf387.hyb_bound
