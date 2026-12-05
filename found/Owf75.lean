/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 75. found/Owf75 -- the collision count of the seeded source on a layer: the list of
  all outputs s ++ f x ++ h_s(x), s a seed and x in the layer S = Lay f n c, has collision count
  sum_s coll(x in S |-> f x h_s x), and with k = clog c and k + 1 hash bits
      coll(seeded source on S) * 2 <= 3 * |S| * 2^((k+1) n),
  i.e. at most 1.5 times the collision count of a source without repetitions of the same size.

    * coll_seeded: the collision count of the seeded source as a sum over seeds;
    * layer_coll: the bound (layer_hash of piece 68 with c <= 2^k).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf74

namespace Found.Owf75

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf33 (bv_mul sumL_mulL)
open Found.Owf36 (img)
open Found.Owf40 (gen2 sumL_gen2)
open Found.Owf41 (beqL_app)
open Found.Owf52 (coll)
open Found.Owf53 (gH)
open Found.Owf62 (col1)
open Found.Owf68 (layer_hash)
open Found.Owf69 (coll_gHS)
open Found.Owf71 (Lay len_Lay flat_Lay reg_Lay)
open Found.Owf73 (clog clog_up)

/-- The collision count of the seeded source is the sum over seeds. -/
theorem coll_seeded (G : List Bool -> List Bool -> List Bool) (S : List (List Bool)) (m : Nat) :
    coll (gen2 (fun s x => s ++ G s x) S (allBits m)) =
      sumL (fun s => sumL (fun x => sumL (fun x' => bv (beqL (G s x') (G s x))) S) S) (allBits m) := by
  unfold coll
  rw [sumL_gen2]
  refine sumL_congr_mem _ _ _ (fun s hs => ?_)
  refine sumL_congr _ _ (fun x => ?_) _
  rw [← sumL_bv, sumL_gen2]
  have e : forall s', InL s' (allBits m) ->
      sumL (fun x' => bv (beqL (s' ++ G s' x') (s ++ G s x))) S =
        bv (beqL s' s) * sumL (fun x' => bv (beqL (G s' x') (G s x))) S := by
    intro s' hs'
    rw [← sumL_mulL]
    refine sumL_congr _ _ (fun x' => ?_) _
    rw [beqL_app _ _ _ _ (by rw [allBits_len m s' hs', allBits_len m s hs]), bv_mul]
  rw [sumL_congr_mem _ _ _ e]
  exact col1 m s (allBits_len m s hs) (fun s' => sumL (fun x' => bv (beqL (G s' x') (G s x))) S)

/-- The seeded source on a layer has collision count at most 1.5 times its size. -/
theorem layer_coll (f : List Bool -> List Bool) (n c L : Nat)
    (hlf : forall x, x.length = n -> (f x).length = L) :
    coll (gen2 (fun s x => s ++ gH f (clog c + 1) s x) (Lay f n c) (allBits ((clog c + 1) * n))) * 2 <=
      3 * (count (fun _ => true) (Lay f n c) * pow2 ((clog c + 1) * n)) := by
  rw [coll_seeded]
  rw [sumL_congr _ _ (fun s => (coll_gHS f (clog c + 1) (Lay f n c) s).symm)]
  have h := layer_hash f (clog c + 1) n (clog c) L (Lay f n c) (len_Lay f n c) (flat_Lay f n c)
    (fun x hx => by rw [reg_Lay f n c x hx]; exact clog_up c) hlf
  generalize sumL (fun s => coll (img (gH f (clog c + 1) s) (Lay f n c))) (allBits ((clog c + 1) * n)) = C at h ⊢
  have hP := Found.Owf1.pow2_pos (clog c)
  have h' : C * (pow2 (clog c) + pow2 (clog c)) <= count (fun _ => true) (Lay f n c) *
      (pow2 ((clog c + 1) * n) * (pow2 (clog c) + pow2 (clog c)) + pow2 (clog c) * pow2 ((clog c + 1) * n)) := h
  generalize pow2 (clog c) = P at h' hP
  generalize pow2 ((clog c + 1) * n) = H at h' ⊢
  generalize count (fun _ => true) (Lay f n c) = K at h' ⊢
  apply Found.Owf10.mul_cancel_le P _ _ hP
  have e1 : C * (P + P) = P * (C * 2) := by lib_nat
  have e2 : K * (H * (P + P) + P * H) = P * (3 * (K * H)) := by lib_nat
  rw [e1, e2] at h'
  exact h'

end Found.Owf75

#print axioms Found.Owf75.coll_seeded
#print axioms Found.Owf75.layer_coll
