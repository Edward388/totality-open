/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 415. found/Owf415 -- the right-hand sums of the statistical steps in atom form
  (T332, Liu--Pass forward for general one-way functions, B6 9).

    * la: sum_t (f t a + b) = (sum f) a + |A| b;
    * lin_hs: the right side of Owf398.hh0_stat is PE C Y + C (H0 #lay |S||Z||R||U|);
    * pull6: a constant factor out of six sums;
    * const5: a constant summed over five lists.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf414

namespace Found.Owf415

open Found.Pnp8 (allBits InL allBits_len)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf20 (sumL_const_eq)

def cnt (A : List (List Bool)) : Nat := count (fun _ => true) A

theorem la (f : List Bool -> Nat) (a b : Nat) (A : List (List Bool)) :
    sumL (fun t => f t * a + b) A = sumL f A * a + cnt A * b := by
  rw [sumL_add, sumL_mulR, sumL_const_eq]
  rfl

theorem k1 (Y PE c3 C : Nat) : (Y * PE + c3) * C = Y * (PE * C) + c3 * C := by lib_nat

theorem k2 (b Y PE C K : Nat) : b * (Y * (PE * C) + K) = b * Y * (PE * C) + b * K := by lib_nat

theorem k3 (W PE C B K : Nat) : W * (PE * C) + B * K = PE * C * W + B * K := by lib_nat

theorem k4 (B cS cZ cR cU H0 C : Nat) :
    B * (cS * (cZ * (cR * (cU * H0)) * C)) = C * (H0 * B * (cS * cZ * cR * cU)) := by lib_nat

theorem lin_hs (lay : List Bool -> Bool) (I : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Nat)
    (PE H0 C : Nat) (X S Z Rl U : List (List Bool)) :
    sumL (fun x => bv (lay x) * sumL (fun s2 => sumL (fun z => sumL (fun R => sumL (fun u =>
        I x s2 z R u * PE + H0) U) Rl) Z * C) S) X =
      PE * C * sumL (fun x => bv (lay x) * sumL (fun s2 => sumL (fun z => sumL (fun R => sumL (fun u =>
        I x s2 z R u) U) Rl) Z) S) X + C * (H0 * count lay X * (cnt S * cnt Z * cnt Rl * cnt U)) := by
  have e1 : forall x s2, sumL (fun z => sumL (fun R => sumL (fun u => I x s2 z R u * PE + H0) U) Rl) Z * C =
      sumL (fun z => sumL (fun R => sumL (fun u => I x s2 z R u) U) Rl) Z * (PE * C) +
        cnt Z * (cnt Rl * (cnt U * H0)) * C := by
    intro x s2
    rw [sumL_congr _ _ (fun z => sumL_congr _ _ (fun R => la _ PE H0 U) Rl) Z,
      sumL_congr _ _ (fun z => la _ PE (cnt U * H0) Rl) Z, la _ PE (cnt Rl * (cnt U * H0)) Z, k1]
  rw [sumL_congr _ _ (fun x => congrArg (fun t => bv (lay x) * t) (sumL_congr _ _ (fun s2 => e1 x s2) S)) X]
  rw [sumL_congr _ _ (fun x => congrArg (fun t => bv (lay x) * t) (la _ (PE * C) _ S)) X]
  rw [sumL_congr _ _ (fun x => k2 _ _ _ _ _) X, sumL_add, sumL_mulR, sumL_mulR (fun x => bv (lay x)), sumL_bv, k3, k4]

theorem pull6 (F : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Nat) (c : Nat)
    (S Z Rl U A ZZ : List (List Bool)) :
    sumL (fun s => sumL (fun z => sumL (fun R => sumL (fun u => sumL (fun a => sumL (fun zz =>
        F s z R u a zz * c) ZZ) A) U) Rl) Z) S =
      sumL (fun s => sumL (fun z => sumL (fun R => sumL (fun u => sumL (fun a => sumL (fun zz =>
        F s z R u a zz) ZZ) A) U) Rl) Z) S * c := by
  rw [<- sumL_mulR]
  refine sumL_congr _ _ (fun s => ?_) _
  rw [<- sumL_mulR]
  refine sumL_congr _ _ (fun z => ?_) _
  rw [<- sumL_mulR]
  refine sumL_congr _ _ (fun R => ?_) _
  rw [<- sumL_mulR]
  refine sumL_congr _ _ (fun u => ?_) _
  rw [<- sumL_mulR]
  refine sumL_congr _ _ (fun a => ?_) _
  exact sumL_mulR _ _ _

theorem const5 (c : Nat) (Z Rl U A ZZ : List (List Bool)) :
    sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ => c) ZZ) A) U) Rl) Z =
      cnt Z * (cnt Rl * (cnt U * (cnt A * (cnt ZZ * c)))) := by
  rw [sumL_congr _ _ (fun _ => sumL_congr _ _ (fun _ => sumL_congr _ _ (fun _ => sumL_congr _ _ (fun _ =>
    sumL_const_eq c ZZ) A) U) Rl) Z]
  rw [sumL_congr _ _ (fun _ => sumL_congr _ _ (fun _ => sumL_congr _ _ (fun _ => sumL_const_eq _ A) U) Rl) Z]
  rw [sumL_congr _ _ (fun _ => sumL_congr _ _ (fun _ => sumL_const_eq _ U) Rl) Z]
  rw [sumL_congr _ _ (fun _ => sumL_const_eq _ Rl) Z, sumL_const_eq]
  rfl

end Found.Owf415

#print axioms Found.Owf415.la
#print axioms Found.Owf415.k1
#print axioms Found.Owf415.k2
#print axioms Found.Owf415.k3
#print axioms Found.Owf415.k4
#print axioms Found.Owf415.lin_hs
#print axioms Found.Owf415.pull6
#print axioms Found.Owf415.const5
