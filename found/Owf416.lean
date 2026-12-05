/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 416. found/Owf416 -- the power-of-two bookkeeping of the event and the slice
  (T332, Liu--Pass forward for general one-way functions, B6 10).

  With K = m + G, K + d = n + 1, r1 = d L + q, R = 2^(mn) 2^(r1) 2^(dn) 2^(Gn) (the seed part
  outside x for one layer point) and X = 2^G 2^m 2^d = 2^(n+1):
    * Rv, Xv; cntA;
    * f1: H0 M4 PD = R X;  f2: W5 = Kl R X;  f3: 2^N 2^N 2 = C C 2;
    * f4: #Ev = #layer R;  f5: #Sd 2 = R X;
    * const7, f6: #(O and T) <= R X;
    * f7: 64 #heavy <= 7 #layer R.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf415

namespace Found.Owf416

open Found.Pnp4 (enc)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL len_allBits)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf20 (sumL_const_eq)
open Found.Owf123 (lgC)
open Found.Owf404 (pre)
open Found.Owf408 (Ev bridge)
open Found.Owf409 (Sd Oc)
open Found.Owf415 (cnt)

def Rv (n m G d r1 : Nat) : Nat := pow2 (m * n) * pow2 r1 * pow2 (d * n) * pow2 (G * n)

def Xv (m G d : Nat) : Nat := pow2 G * pow2 m * pow2 d

theorem cntA (a : Nat) : cnt (allBits a) = pow2 a := len_allBits a

theorem f1 (n m G d r1 : Nat) :
    pow2 (m * n) * pow2 m * (cnt (allBits r1) * cnt (allBits (d * n)) * cnt (allBits (G * n)) * cnt (allBits G)) * pow2 d =
      Rv n m G d r1 * Xv m G d := by
  rw [cntA, cntA, cntA, cntA]
  unfold Rv Xv
  lib_nat

theorem f2 (n m G d L q r1 Kl : Nat) (hq : d * L + q = r1) :
    cnt (allBits (d * n)) * (cnt (allBits (G * n)) * (cnt (allBits G) * (cnt (allBits (m * n)) * (cnt (allBits m) *
        (pow2 q * (pow2 (d * L) * pow2 d * Kl)))))) = Kl * Rv n m G d r1 * Xv m G d := by
  rw [cntA, cntA, cntA, cntA, cntA]
  unfold Rv Xv
  rw [<- hq, Found.Owf5.pow2_add]
  lib_nat

theorem f3 (n B : Nat) : pow2 (n + B) * pow2 (n + B) * 2 = (pow2 n * pow2 B) * (pow2 n * pow2 B) * 2 := by
  rw [Found.Owf5.pow2_add]

theorem f4 (lay : List Bool -> Bool) (n m G d r1 : Nat) (g0 : List Bool) (hg0 : g0.length = lgC n)
    (hsplit : (n + 1) * n = (m + G) * n + d * n) :
    count (Ev lay n (lgC n) g0) (allBits (n + ((n + 1) * n + (lgC n + r1)))) = count lay (allBits n) * Rv n m G d r1 := by
  rw [<- sumL_bv, sumL_congr _ (fun w => bv (Ev lay n (lgC n) g0 w) * 1) (fun w => (Nat.mul_one _).symm) _,
    bridge lay n (lgC n) r1 (m + G) d hsplit g0 hg0 (fun _ => 1)]
  rw [sumL_congr _ _ (fun x => congrArg (fun t => bv (lay x) * t)
    ((sumL_congr _ _ (fun h => (sumL_congr _ _ (fun z => sumL_const_eq 1 (allBits r1)) _).trans
      (sumL_const_eq _ _)) _).trans (sumL_const_eq _ _))) _]
  rw [sumL_mulR, sumL_bv]
  refine congrArg (fun t => count lay (allBits n) * t) ?_
  show cnt (allBits ((m + G) * n)) * (cnt (allBits (d * n)) * (cnt (allBits r1) * 1)) = _
  rw [cntA, cntA, cntA, Found.Owf3.add_mul', Found.Owf5.pow2_add]
  unfold Rv
  lib_nat

theorem f5 (n m G d r1 : Nat) (g0 : List Bool) (hg0 : g0.length = lgC n)
    (hsplit : (n + 1) * n = (m + G) * n + d * n) (hpw : pow2 n * 2 = Xv m G d) :
    count (Sd n (lgC n) g0) (allBits (n + ((n + 1) * n + (lgC n + r1)))) * 2 = Rv n m G d r1 * Xv m G d := by
  have e : count (Sd n (lgC n) g0) (allBits (n + ((n + 1) * n + (lgC n + r1)))) =
      count (Ev (fun _ => true) n (lgC n) g0) (allBits (n + ((n + 1) * n + (lgC n + r1)))) :=
    Found.Owf3.count_ext _ _ (fun _ => rfl) _
  rw [e, f4 (fun _ => true) n m G d r1 g0 hg0 hsplit, len_allBits, <- hpw]
  lib_nat

theorem const7 (c : Nat) (S Z Rl U A ZZ Y : List (List Bool)) :
    sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ => c)
      Y) ZZ) A) U) Rl) Z) S = cnt S * (cnt Z * (cnt Rl * (cnt U * (cnt A * (cnt ZZ * (cnt Y * c)))))) := by
  rw [sumL_congr _ _ (fun _ => sumL_congr _ _ (fun _ => sumL_congr _ _ (fun _ => sumL_congr _ _ (fun _ =>
      sumL_congr _ _ (fun _ => sumL_congr _ _ (fun _ => sumL_const_eq c Y) ZZ) A) U) Rl) Z) S,
    sumL_congr _ _ (fun _ => Found.Owf415.const5 _ Z Rl U A ZZ) S, sumL_const_eq]
  rfl

theorem f6 (n r1 m G d : Nat) (Tg : List Bool -> Bool) (Wt g0 : List Bool) (hg0 : g0.length = lgC n)
    (hKd : (m + G) + d = n + 1) (hsplit : (n + 1) * n = (m + G) * n + d * n) :
    count (fun o => Oc n (lgC n) g0 o && Tg (enc o (enc Wt []))) (allBits (n + ((n + 1) * n + (lgC n + r1)) + 1)) <=
      Rv n m G d r1 * Xv m G d := by
  have h := Found.Owf412.out_count n r1 m G d (fun _ => true) Wt g0 hg0 hKd hsplit
  have h' : count (fun o => Oc n (lgC n) g0 o && true) (allBits (n + ((n + 1) * n + (lgC n + r1)) + 1)) =
      sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ => 1)
        (allBits d)) (allBits m)) (allBits (m * n))) (allBits G)) (allBits (G * n))) (allBits (d * n))) (allBits r1) := h
  rw [const7, cntA, cntA, cntA, cntA, cntA, cntA, cntA] at h'
  refine Nat.le_trans (Found.Owf2.count_mono _ (fun o => Oc n (lgC n) g0 o && true) (fun o ho => by
    cases e : Oc n (lgC n) g0 o with
    | false => rw [e] at ho; exact ho
    | true => rfl) _) ?_
  rw [h']
  unfold Rv Xv
  exact Nat.le_of_eq (by lib_nat)

theorem f7 (n m G d L q r1 Kl hv : Nat) (hq : d * L + q = r1)
    (h : hv * (63 + 1) <= Kl * (7 * pow2 (d * n) * pow2 q * (pow2 ((m + G) * n) * pow2 (d * L)))) :
    hv * 64 <= 7 * (Kl * Rv n m G d r1) := by
  refine Nat.le_trans h (Nat.le_of_eq ?_)
  unfold Rv
  rw [<- hq, Found.Owf5.pow2_add, Found.Owf3.add_mul', Found.Owf5.pow2_add]
  lib_nat

end Found.Owf416

#print axioms Found.Owf416.cntA
#print axioms Found.Owf416.f1
#print axioms Found.Owf416.f2
#print axioms Found.Owf416.f3
#print axioms Found.Owf416.f4
#print axioms Found.Owf416.f5
#print axioms Found.Owf416.const7
#print axioms Found.Owf416.f6
#print axioms Found.Owf416.f7
