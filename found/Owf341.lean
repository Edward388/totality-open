/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 341. found/Owf341 -- few strings have a short description (T332, Liu--Pass forward
  in average form, 3).

  A description d of length at most N is written as the (N+1)-bit string 0^j 1 d
  (j + |d| = N); strip removes the leading zeros and the 1.  So every n-bit string x with
  kOf R N x <= N (Owf339.kOf_desc) is the output of R on strip s for an (N+1)-bit s, and by
  Owf2.image_count there are at most 2^(N+1) of them.
    * strip, strip_pad, pad_len;
    * hit_out': hit R x d gives outOf (R d) = x;
    * short_count: count (kOf R N . <= N) (allBits n) <= 2^(N+1).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf340

namespace Found.Owf341

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (beqL_eq)
open Found.Owf5 (outOf count_le_pow)
open Found.Owf20 (zs len_zs)
open Found.Owf140 (lenB_app)
open Found.Owf292 (hit kOf)

def strip : List Bool -> List Bool
  | [] => []
  | false :: s => strip s
  | true :: s => s

theorem strip_pad : forall (j : Nat) (d : List Bool), strip (zs j ++ true :: d) = d
  | 0, _ => rfl
  | j + 1, d => strip_pad j d

theorem pad_len (j : Nat) (d : List Bool) : (zs j ++ true :: d).length = j + (d.length + 1) := by
  rw [lenB_app, len_zs]
  try rfl

theorem hit_out' (R : List Bool -> Option (List Bool)) (x d : List Bool) (h : hit R x d = true) :
    outOf (R d) = x := by
  unfold hit at h
  cases e : R d with
  | none =>
    rw [e] at h
    cases h
  | some y =>
    rw [e] at h
    exact beqL_eq y x h

theorem short_count (R : List Bool -> Option (List Bool)) (N n : Nat) :
    count (fun x => Nat.ble (kOf R N x) N) (allBits n) <= pow2 (N + 1) := by
  have hpre : forall u, Nat.ble (kOf R N u) N = true ->
      Exists fun s => s.length = N + 1 /\ outOf (R (strip s)) = u := fun u hu => by
    have ⟨d, hd, hh⟩ := Found.Owf339.kOf_desc R N u (Found.Owf48.ble_t _ _ hu)
    have ⟨j, hj⟩ := Found.Owf10.exists_add _ _ hd
    refine Exists.intro (zs j ++ true :: d) (And.intro ?_ ?_)
    · rw [pad_len, <- hj]
      generalize d.length = D
      lib_nat
    · rw [strip_pad]
      exact hit_out' R u d hh
  exact Nat.le_trans (Found.Owf2.image_count (fun s => outOf (R (strip s))) _ (N + 1) (allBits n)
    (Found.Owf2.count_le_one n) hpre) (count_le_pow _ (N + 1))

end Found.Owf341

#print axioms Found.Owf341.strip_pad
#print axioms Found.Owf341.pad_len
#print axioms Found.Owf341.hit_out'
#print axioms Found.Owf341.short_count
