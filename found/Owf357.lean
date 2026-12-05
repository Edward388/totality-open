/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 357. found/Owf357 -- counting through a map of bounded weight (T332, Liu--Pass
  forward for general one-way functions, C1).

  Owf340.inj_count needs G injective.  For a general generator only a bounded weight is
  available: on an event Q of the seeds every output y has at most K preimages.  Then the
  seeds in Q whose image passes P are at most K times the n-bit strings passing P.
    * wt_count: count (Q s && P (G s)) <= K * count P (allBits n);
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf356

namespace Found.Owf357

open Found.Pnp8 (allBits allBits_len)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_bv)

theorem wt_count (G : List Bool -> List Bool) (N n K : Nat) (Q P : List Bool -> Bool)
    (hl : forall s, s.length = N -> (G s).length = n)
    (hK : forall y, count (fun s => Q s && beqL (G s) y) (allBits N) <= K) :
    count (fun s => Q s && P (G s)) (allBits N) <= K * count P (allBits n) := by
  rw [<- sumL_bv]
  have h1 : sumL (fun s => bv (Q s && P (G s))) (allBits N) =
      sumL (fun s => sumL (fun y => bv (Q s && (P y && beqL y (G s)))) (allBits n)) (allBits N) := by
    refine Found.Owf18.sumL_congr_mem _ _ _ (fun s hs => ?_)
    have hp := Found.Owf340.point n P (G s) (hl s (allBits_len N s hs))
    cases Q s with
    | true =>
      rw [sumL_bv]
      exact hp.symm.trans (Found.Owf3.count_ext _ _ (fun y => rfl) _)
    | false =>
      rw [sumL_bv]
      exact (Found.Owf292.count_false _ (fun _ => rfl) _).symm
  rw [h1, Found.Owf14.sumL_swap (fun s y => bv (Q s && (P y && beqL y (G s)))) (allBits n) (allBits N)]
  refine Nat.le_trans (Found.Owf9.sumL_mono _ (fun y => bv (P y) * K) (allBits n) (fun y _ => ?_)) ?_
  · rw [sumL_bv]
    cases P y with
    | false =>
      refine Nat.le_trans (Nat.le_of_eq (Found.Owf292.count_false _ (fun s => ?_) _)) (Nat.zero_le _)
      cases Q s <;> rfl
    | true =>
      refine Nat.le_trans (Nat.le_of_eq (Found.Owf3.count_ext _ (fun s => Q s && beqL (G s) y) (fun s => ?_) _))
        (Nat.le_trans (hK y) (Nat.le_of_eq (Nat.one_mul K).symm))
      show (Q s && (true && beqL y (G s))) = (Q s && beqL (G s) y)
      rw [Found.Owf340.beqL_comm y (G s)]
      rfl
  · rw [Found.Owf9.sumL_mulR, sumL_bv]
    exact Nat.le_of_eq (Nat.mul_comm _ _)

end Found.Owf357

#print axioms Found.Owf357.wt_count
