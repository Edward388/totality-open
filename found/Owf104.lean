/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 104. found/Owf104 -- the hybrid counts of piece 39 as sums over seed strings in the
  block order of piece 94: the real end H(t, 0) over the block list realB is 2^t times the number
  of real t-fold seeds W accepted through Gt RBu, and the pseudo end H(0, t) over idealS is the
  number of pseudo t-fold seeds accepted through Gt PBu.  (So the computational step of piece 96
  and the hash steps of pieces 101-102 speak about the same sums.)
    * sw_Gt: a list enumerating G over K-bit strings gives sw I j = Gt G K j over all seeds;
    * sw_comm, pw_sw: the two hybrid enumerations have the same sums;
    * realB_RBu, idealS_PBu: the block lists as maps of strings;
    * H_real, H_pseudo: the two ends of the hybrid.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf103

namespace Found.Owf104

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf21 (sumL_split)
open Found.Owf37 (tk dp)
open Found.Owf39 (H sw pw cat sumL_cat app_nil3 app_assoc3)
open Found.Owf40 (realB genI sumL_genI)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf83 (bl)
open Found.Owf93 (PB)
open Found.Owf94 (Gt)
open Found.Owf96 (idealS)
open Found.Owf100 (RBu PBu)

theorem sw_Gt (I : List (List Bool)) (G : List Bool -> List Bool) (K : Nat)
    (hI : forall phi : List Bool -> Nat, sumL phi I = sumL (fun u => phi (G u)) (allBits K)) :
    forall (j : Nat) (h : List Bool -> Nat), sumL h (sw I j) = sumL (fun W => h (Gt G K j W)) (allBits (bl K j))
  | 0, _ => rfl
  | j + 1, h => by
    refine (sumL_cat _ _ _).trans ?_
    refine (hI _).trans ?_
    refine Eq.trans ?_ (sumL_split (bl K j) K _).symm
    refine sumL_congr_mem _ _ _ (fun u hu => ?_)
    show sumL (fun q => h (G u ++ q)) (sw I j) = sumL (fun s => h (Gt G K (j + 1) (u ++ s))) (allBits (bl K j))
    rw [sw_Gt I G K hI j (fun q => h (G u ++ q))]
    refine sumL_congr_mem _ _ _ (fun s _ => ?_)
    show h (G u ++ Gt G K j s) = h (G (tk K (u ++ s)) ++ Gt G K j (dp K (u ++ s)))
    rw [tk_app' K u s (allBits_len K u hu), dp_app' K u s (allBits_len K u hu)]

theorem sw_comm (S : List (List Bool)) : forall (j : Nat) (h : List Bool -> Nat),
    sumL (fun z => sumL (fun q => h (z ++ q)) S) (sw S j) = sumL (fun z => sumL (fun q => h (z ++ q)) (sw S j)) S
  | 0, h => by
    show 0 + sumL (fun q => h q) S = sumL (fun z => 0 + h (z ++ [])) S
    rw [Nat.zero_add]
    refine sumL_congr _ _ (fun z => ?_) S
    rw [Nat.zero_add, app_nil3]
  | j + 1, h => by
    refine (sumL_cat _ _ _).trans ?_
    refine Eq.trans ?_ (sumL_congr _ _ (fun z => (sumL_cat (fun q => h (z ++ q)) (sw S j) S).symm) S)
    refine sumL_congr _ _ (fun a => ?_) S
    have e : sumL (fun b => sumL (fun q => h ((a ++ b) ++ q)) S) (sw S j) =
        sumL (fun b => sumL (fun q => (fun x => h (a ++ x)) (b ++ q)) S) (sw S j) :=
      sumL_congr _ _ (fun b => sumL_congr _ _ (fun q => by rw [app_assoc3]) S) (sw S j)
    refine e.trans ((sw_comm S j (fun x => h (a ++ x))).trans ?_)
    exact sumL_congr _ _ (fun z => sumL_congr _ _ (fun b => rfl) (sw S j)) S

theorem pw_sw (S : List (List Bool)) : forall (j : Nat) (h : List Bool -> Nat),
    sumL h (pw S j) = sumL h (sw S j)
  | 0, _ => rfl
  | j + 1, h => by
    refine (sumL_cat _ _ _).trans ?_
    refine (pw_sw S j _).trans ?_
    refine (sw_comm S j h).trans ?_
    exact (sumL_cat _ _ _).symm

theorem realB_RBu (F : List Bool -> List Bool) (n : Nat) (phi : List Bool -> Nat) :
    sumL phi (realB F n) = sumL (fun u => phi (RBu F n u)) (allBits (n + n)) :=
  Found.Owf44.sum_realB F n phi

theorem idealS_PBu (F : List Bool -> List Bool) (P : List Bool -> Bool) (n : Nat) (phi : List Bool -> Nat) :
    sumL phi (idealS F P n) = sumL (fun u => phi (PBu F P n u)) (allBits (n + (n + 1))) := by
  refine (sumL_genI _ _ _ _).trans ?_
  refine Eq.symm ((sumL_split (n + 1) n _).trans ?_)
  refine sumL_congr_mem _ _ _ (fun x hx => ?_)
  have hxl := allBits_len n x hx
  refine (sumL_split 1 n _).trans ?_
  refine sumL_congr_mem _ _ _ (fun r hr => ?_)
  have hrl := allBits_len n r hr
  have dec : forall c : Bool, PBu F P n (x ++ (r ++ [c])) = PB F P x r c := by
    intro c
    unfold PBu
    rw [dp_app' n x _ hxl, tk_app' n x _ hxl, tk_app' n r _ hrl, dp_app' n r _ hrl]
    rfl
  show 0 + phi (PBu F P n (x ++ (r ++ [true]))) + phi (PBu F P n (x ++ (r ++ [false]))) =
    phi (PB F P x r false) + phi (PB F P x r true)
  rw [dec true, dec false, Nat.zero_add, Nat.add_comm]

/-- The real end of the hybrid. -/
theorem H_real (F : List Bool -> List Bool) (n : Nat) (d : List Bool -> Bool) (I : List (List Bool)) (t : Nat) :
    H d (realB F n) I t 0 = pow2 t * sumL (fun W => bv (d (Gt (RBu F n) (n + n) t W))) (allBits (bl (n + n) t)) := by
  show pow2 t * sumL (fun p => 0 + bv (d (p ++ []))) (pw (realB F n) t) = _
  rw [pw_sw, sw_Gt (realB F n) (RBu F n) (n + n) (fun phi => realB_RBu F n phi)]
  refine congrArg (fun x => pow2 t * x) (sumL_congr _ _ (fun W => ?_) _)
  show 0 + bv (d (Gt (RBu F n) (n + n) t W ++ [])) = bv (d (Gt (RBu F n) (n + n) t W))
  rw [Nat.zero_add, app_nil3]

/-- The pseudo end of the hybrid. -/
theorem H_pseudo (F : List Bool -> List Bool) (P : List Bool -> Bool) (n : Nat) (d : List Bool -> Bool)
    (S : List (List Bool)) (t : Nat) :
    H d S (idealS F P n) 0 t =
      sumL (fun W => bv (d (Gt (PBu F P n) (n + (n + 1)) t W))) (allBits (bl (n + (n + 1)) t)) := by
  show 1 * (0 + sumL (fun q => bv (d q)) (sw (idealS F P n) t)) = _
  rw [Nat.one_mul, Nat.zero_add, sw_Gt (idealS F P n) (PBu F P n) (n + (n + 1)) (fun phi => idealS_PBu F P n phi)]

end Found.Owf104

#print axioms Found.Owf104.sw_Gt
#print axioms Found.Owf104.sw_comm
#print axioms Found.Owf104.pw_sw
#print axioms Found.Owf104.realB_RBu
#print axioms Found.Owf104.idealS_PBu
#print axioms Found.Owf104.H_real
#print axioms Found.Owf104.H_pseudo
