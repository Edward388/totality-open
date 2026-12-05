/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 109. found/Owf109 -- the block means of the pseudo and the real source agree.  A pseudo
  block u = w ++ r ++ [c] (N + (N + 1) bits) and a real block w ++ r (N + N bits) carry the same
  real count: gS(u) = pcB RBu (w ++ r).  So every weight read through gS sums to twice the real
  sum (the extra bit c), and the part indicator of the first N bits sums to 2^(N+1) #P:
      sum_{u} h(gS u) = 2 * sum_{v} h(pcB RBu v),
      sum_{u} [P(tk N u)] = 2^(N + 1) * #{w : P w}.
  With 2^(N + (N + 1)) = 2 * 2^(N + N) the normalized means of the windows of pieces 101 and 102
  coincide.
    * sum_pseudo: sums over pseudo blocks of functions of (w, r);
    * gS_eq: the real count of a pseudo block;
    * mean_gS: the weight sums; mean_P: the part sums; pow2_K1: the block sizes.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf108

namespace Found.Owf109

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL len_allBits)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (sumL_const_eq)
open Found.Owf21 (sumL_split)
open Found.Owf33 (sumL_mulL)
open Found.Owf37 (tk dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf94 (pcB)
open Found.Owf100 (RBu gS pcB_RBu)

theorem two_mul' (x : Nat) : x + x = 2 * x := by lib_nat

theorem sum_pseudo (N : Nat) (psi : List Bool -> List Bool -> Nat) :
    sumL (fun u => psi (tk N u) (tk N (dp N u))) (allBits (N + (N + 1))) =
      2 * sumL (fun v => psi (tk N v) (dp N v)) (allBits (N + N)) := by
  rw [sumL_split (N + 1) N, sumL_split N N, ← sumL_mulL]
  refine sumL_congr_mem _ _ _ (fun w hw => ?_)
  have hwl := allBits_len N w hw
  rw [sumL_split 1 N, ← sumL_mulL]
  refine sumL_congr_mem _ _ _ (fun r hr => ?_)
  have hrl := allBits_len N r hr
  show 0 + psi (tk N (w ++ (r ++ [true]))) (tk N (dp N (w ++ (r ++ [true])))) +
      psi (tk N (w ++ (r ++ [false]))) (tk N (dp N (w ++ (r ++ [false])))) =
    2 * psi (tk N (w ++ r)) (dp N (w ++ r))
  rw [tk_app' N w _ hwl, tk_app' N w _ hwl, dp_app' N w _ hwl, dp_app' N w _ hwl, tk_app' N w _ hwl,
    dp_app' N w _ hwl, tk_app' N r _ hrl, tk_app' N r _ hrl, Nat.zero_add]
  exact two_mul' _

theorem gS_eq (F : List Bool -> List Bool) (N : Nat) (u : List Bool) (hu : u.length = N + (N + 1)) :
    gS F N u = pcB (RBu F N) (N + N) (tk N u ++ tk N (dp N u)) := by
  have hw := Found.Owf37.len_tk N (N + 1) u hu
  have hr := Found.Owf37.len_tk N 1 (dp N u) (Found.Owf37.len_dp N (N + 1) u hu)
  rw [pcB_RBu F N _ _ hw hr]
  rfl

/-- The weight sums agree up to the factor two. -/
theorem mean_gS (F : List Bool -> List Bool) (N : Nat) (h : Nat -> Nat) :
    sumL (fun u => h (gS F N u)) (allBits (N + (N + 1))) =
      2 * sumL (fun v => h (pcB (RBu F N) (N + N) v)) (allBits (N + N)) := by
  have e1 : sumL (fun u => h (gS F N u)) (allBits (N + (N + 1))) =
      sumL (fun u => (fun w r => h (pcB (RBu F N) (N + N) (w ++ r))) (tk N u) (tk N (dp N u)))
        (allBits (N + (N + 1))) :=
    sumL_congr_mem _ _ _ (fun u hu => by
      show h (gS F N u) = h (pcB (RBu F N) (N + N) (tk N u ++ tk N (dp N u)))
      rw [gS_eq F N u (allBits_len _ u hu)])
  rw [e1]
  refine (sum_pseudo N (fun w r => h (pcB (RBu F N) (N + N) (w ++ r)))).trans ?_
  refine congrArg (fun x => 2 * x) (sumL_congr _ _ (fun v => ?_) _)
  show h (pcB (RBu F N) (N + N) (tk N v ++ dp N v)) = h (pcB (RBu F N) (N + N) v)
  rw [Found.Owf37.tk_dp]

/-- The part sums. -/
theorem mean_P (P : List Bool -> Bool) (N : Nat) :
    sumL (fun u => bv (P (tk N u))) (allBits (N + (N + 1))) = pow2 (N + 1) * count P (allBits N) := by
  rw [sumL_split (N + 1) N, ← sumL_bv, Nat.mul_comm, ← Found.Owf9.sumL_mulR]
  refine sumL_congr_mem _ _ _ (fun w hw => ?_)
  have hwl := allBits_len N w hw
  show sumL (fun s => bv (P (tk N (w ++ s)))) (allBits (N + 1)) = bv (P w) * pow2 (N + 1)
  have e : sumL (fun s => bv (P (tk N (w ++ s)))) (allBits (N + 1)) = sumL (fun _ => bv (P w)) (allBits (N + 1)) :=
    sumL_congr _ _ (fun s => by rw [tk_app' N w s hwl]) _
  rw [e, sumL_const_eq, len_allBits, Nat.mul_comm]

theorem pow2_K1 (N : Nat) : pow2 (N + (N + 1)) = 2 * pow2 (N + N) := by
  show pow2 (N + N) + pow2 (N + N) = 2 * pow2 (N + N)
  exact two_mul' _

end Found.Owf109

#print axioms Found.Owf109.two_mul'
#print axioms Found.Owf109.sum_pseudo
#print axioms Found.Owf109.gS_eq
#print axioms Found.Owf109.mean_gS
#print axioms Found.Owf109.mean_P
#print axioms Found.Owf109.pow2_K1
