/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 350. found/Owf350 -- the padded generator fools a test when Ggl fools it with the
  last seed bits fixed (T332, Liu--Pass forward in average form, 10).

  Owf29.pad_fool for an arbitrary test T on strings in place of a program with the advice law:
  seeds of length 2h + r (r <= 1) split into 2h bits and r copied bits w, and the inequality for
  Ggl f h with T (. ++ w) for each w sums to the inequality for Gp f.
    * pad_test.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf349

namespace Found.Owf350

open Found.Pnp8 (allBits allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf5 (pow2_add)
open Found.Owf8 (count_split len_allBits)
open Found.Owf9 (sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr mul_comm')
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (sumL_const_eq)
open Found.Owf28 (Ggl)
open Found.Owf29 (Gp Gp_app)

theorem pad_test (f : List Bool -> List Bool) (T : List Bool -> Bool) (h r E : Nat) (hr : r <= 1)
    (hw : forall w : List Bool, w.length = r ->
      count (fun s => T (Ggl f h s ++ w)) (allBits (h + h)) * 2 * E <=
        count (fun u => T (u ++ w)) (allBits (h + h + 1)) * E + pow2 (h + h + 1)) :
    count (fun s => T (Gp f s)) (allBits (h + h + r)) * 2 * E <=
      count T (allBits (h + h + r + 1)) * E + pow2 (h + h + r + 1) := by
  have hG : count (fun s => T (Gp f s)) (allBits (h + h + r)) =
      Found.Owf8.sumL (fun w => count (fun s' => T (Ggl f h s' ++ w)) (allBits (h + h))) (allBits r) := by
    rw [count_split r (h + h), sumL_congr _ _ (fun s' => (sumL_bv _ _).symm) _, sumL_swap]
    refine sumL_congr_mem _ _ _ (fun w hw' => ?_)
    rw [<- sumL_bv]
    refine sumL_congr_mem _ _ _ (fun s' hs' => ?_)
    have hwl := allBits_len r w hw'
    have hsl := allBits_len (h + h) s' hs'
    show Found.Owf2.bv (T (Gp f (s' ++ w))) = Found.Owf2.bv (T (Ggl f h s' ++ w))
    rw [Gp_app f h r hr s' w hsl hwl]
  have hU : count T (allBits (h + h + r + 1)) =
      Found.Owf8.sumL (fun w => count (fun u => T (u ++ w)) (allBits (h + h + 1))) (allBits r) := by
    rw [Nat.add_right_comm (h + h) r 1, count_split r (h + h + 1), sumL_congr _ _ (fun u => (sumL_bv _ _).symm) _,
      sumL_swap]
    refine sumL_congr_mem _ _ _ (fun w _ => ?_)
    rw [<- sumL_bv]
  rw [hG, hU, Nat.add_right_comm (h + h) r 1, pow2_add (h + h + 1) r]
  have hsum := Found.Owf9.sumL_mono _ _ (allBits r) (fun w hw' => hw w (allBits_len r w hw'))
  rw [sumL_add, sumL_const_eq, len_allBits, sumL_mulR (fun w => count _ _) E, sumL_mulR _ E,
    sumL_mulR (fun w => count _ _) 2] at hsum
  refine Nat.le_trans hsum (Nat.le_of_eq ?_)
  rw [mul_comm' (pow2 r)]

end Found.Owf350

#print axioms Found.Owf350.pad_test
