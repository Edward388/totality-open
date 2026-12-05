/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 275. found/Owf275 -- take, drop and tail as computed maps (T332L, P5e computability).

  On any set P of inputs, when h1 z = 1^(k z) and h2 is computed, z |-> tk (k z) (h2 z) and
  z |-> dp (k z) (h2 z) are computed (split, then first or third field), and so is the tail of a
  computed map (dp 1 = tl).
    * cf_tk2, cf_dp2, dp_one, cf_tl2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf274

namespace Found.Owf275

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf9 (tl)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp cf_ext IsE cf_fst fE_enc)
open Found.Owf221 (splitF IsE3 cf_third)
open Found.Owf227 (thr splitF_val thr_val)
open Found.Owf274 (cf_split2 cf_one)

set_option maxHeartbeats 0 in
theorem cf_tk2 (P : List Bool -> Prop) (h1 h2 : List Bool -> List Bool) (c1 : CompF P h1) (c2 : CompF P h2)
    (k : List Bool -> Nat) (hk : forall z, P z -> h1 z = tr (k z)) :
    CompF P (fun z => tk (k z) (h2 z)) := by
  have c := cf_comp P IsE _ Found.Owf219.fE (cf_split2 P h1 h2 c1 c2 (fun z hz => Exists.intro _ (hk z hz))) cf_fst
    (fun z hz => by
      show IsE (splitF (enc (h1 z) (enc (h2 z) [])))
      rw [hk z hz, splitF_val]
      exact Exists.intro _ (Exists.intro _ rfl))
  refine cf_ext P _ _ c (fun z hz => ?_)
  show tk (k z) (h2 z) = Found.Owf219.fE (splitF (enc (h1 z) (enc (h2 z) [])))
  rw [hk z hz, splitF_val, fE_enc]

set_option maxHeartbeats 0 in
theorem cf_dp2 (P : List Bool -> Prop) (h1 h2 : List Bool -> List Bool) (c1 : CompF P h1) (c2 : CompF P h2)
    (k : List Bool -> Nat) (hk : forall z, P z -> h1 z = tr (k z)) :
    CompF P (fun z => dp (k z) (h2 z)) := by
  have c := cf_comp P IsE3 _ thr (cf_split2 P h1 h2 c1 c2 (fun z hz => Exists.intro _ (hk z hz))) cf_third
    (fun z hz => by
      show IsE3 (splitF (enc (h1 z) (enc (h2 z) [])))
      rw [hk z hz, splitF_val]
      exact Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))))
  refine cf_ext P _ _ c (fun z hz => ?_)
  show dp (k z) (h2 z) = thr (splitF (enc (h1 z) (enc (h2 z) [])))
  rw [hk z hz, splitF_val, thr_val]

theorem dp_one : forall w : List Bool, dp 1 w = tl w
  | [] => rfl
  | _ :: [] => rfl
  | _ :: _ :: _ => rfl

set_option maxHeartbeats 0 in
theorem cf_tl2 (P : List Bool -> Prop) (h : List Bool -> List Bool) (c : CompF P h) :
    CompF P (fun z => tl (h z)) :=
  cf_ext P _ _ (cf_dp2 P (fun _ => tr 1) h (cf_one P) c (fun _ => 1) (fun _ _ => rfl))
    (fun z _ => (dp_one (h z)).symm)

end Found.Owf275

#print axioms Found.Owf275.cf_tk2
#print axioms Found.Owf275.cf_dp2
#print axioms Found.Owf275.dp_one
#print axioms Found.Owf275.cf_tl2
