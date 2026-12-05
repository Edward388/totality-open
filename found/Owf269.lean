/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 269. found/Owf269 -- unary multiplication is computed (T332L, P5e computability).

  With the constant block map G n u = 1^n, the block map Gt (Owf94) of t blocks is 1^(t n)
  (gt_tr), so the computed block map of Owf223 (cf_Gt) gives the product: on
  z = <1^a, <1^b, <w>>> the map gtF (fun n _ => 1^n) returns 1^(b a) (mulF_val, cf_mul).
    * gt_tr, cf_mul, mulF_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf268

namespace Found.Owf269

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf94 (Gt)
open Found.Owf147 (tr_len)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_mono IsE cf_fst)
open Found.Owf221 (IsG)
open Found.Owf223 (IsGt gtF cf_Gt)

theorem gt_tr (a K : Nat) : forall (t : Nat) (w : List Bool), Gt (fun _ => tr a) K t w = tr (t * a)
  | 0, _ => by
    show ([] : List Bool) = tr (0 * a)
    rw [Nat.zero_mul]
    rfl
  | t + 1, w => by
    show tr a ++ Gt (fun _ => tr a) K t (Found.Owf37.dp K w) = tr ((t + 1) * a)
    rw [gt_tr a K t, Found.Owf195.tr_app]
    have e : a + t * a = (t + 1) * a := by lib_nat
    rw [e]

set_option maxHeartbeats 0 in
theorem cf_mul : CompF IsGt (gtF (fun n _ => tr n)) := by
  refine cf_Gt (fun n _ => tr n) ?_ .x (fun n u _ => Nat.le_of_eq (tr_len n))
  refine Found.Owf219.cf_ext IsG fE _ (cf_mono IsE IsG fE cf_fst (fun z h => by
    have ⟨n, u, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ hz))) ?_
  intro z h
  have ⟨n, u, hz⟩ := h
  show tr (fE z).length = fE z
  rw [hz, fE_enc, tr_len]

theorem mulF_val (a b : Nat) (w : List Bool) :
    gtF (fun n _ => tr n) (enc (tr a) (enc (tr b) (enc w []))) = tr (b * a) := by
  show Gt (fun _ => tr (fE (enc (tr a) (enc (tr b) (enc w [])))).length)
      ((fE (enc (tr a) (enc (tr b) (enc w [])))).length + (fE (enc (tr a) (enc (tr b) (enc w [])))).length)
      (fE (sE (enc (tr a) (enc (tr b) (enc w []))))).length (fE (sE (sE (enc (tr a) (enc (tr b) (enc w [])))))) = _
  rw [fE_enc, sE_enc, fE_enc, tr_len, tr_len]
  exact gt_tr a (a + a) b _

end Found.Owf269

#print axioms Found.Owf269.gt_tr
#print axioms Found.Owf269.cf_mul
#print axioms Found.Owf269.mulF_val
