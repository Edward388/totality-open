/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 274. found/Owf274 -- combinators for computed maps (T332L, P5e computability).

  On any set P of inputs, computed maps h1, h2 combine to computed maps
    * cf_cons2: z |-> enc (h1 z) (h2 z) (pair, then Cons);
    * cf_app2: z |-> h1 z ++ h2 z (Owf219.cf_app);
    * cf_split2: z |-> splitF <h1 z, h2 z> when h1 z is unary (Owf219.cf_split);
    * cf_mul2: z |-> 1^(b a) when h1 z = 1^a, h2 z = 1^b (Owf269.cf_mul);
    * cf_one: z |-> 1^1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf273

namespace Found.Owf274

open Found.Pnp3 (pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF cf_comp cf_pair cf_mono cf_ext IsE2 cf_app IsSp cf_split)
open Found.Owf220 (IsU cf_poly)
open Found.Owf221 (splitF appF)
open Found.Owf222 (IsP cf_cons cf_len cf_nil)
open Found.Owf223 (IsGt gtF)
open Found.Owf227 (consF consF_val appF_val)

set_option maxHeartbeats 0 in
theorem cf_cons2 (P : List Bool -> Prop) (h1 h2 : List Bool -> List Bool) (c1 : CompF P h1) (c2 : CompF P h2) :
    CompF P (fun z => enc (h1 z) (h2 z)) := by
  have c := cf_comp P IsP (fun z => enc (h1 z) (enc (h2 z) [])) consF (cf_pair P h1 h2 c1 c2) cf_cons
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  exact cf_ext P _ _ c (fun z _ => (consF_val (h1 z) (h2 z) []).symm)

set_option maxHeartbeats 0 in
theorem cf_app2 (P : List Bool -> Prop) (h1 h2 : List Bool -> List Bool) (c1 : CompF P h1) (c2 : CompF P h2) :
    CompF P (fun z => h1 z ++ h2 z) := by
  have c := cf_comp P IsE2 (fun z => enc (h1 z) (enc (h2 z) [])) appF (cf_pair P h1 h2 c1 c2) cf_app
    (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  exact cf_ext P _ _ c (fun z _ => (appF_val (h1 z) (h2 z) []).symm)

set_option maxHeartbeats 0 in
theorem cf_split2 (P : List Bool -> Prop) (h1 h2 : List Bool -> List Bool) (c1 : CompF P h1) (c2 : CompF P h2)
    (hu : forall z, P z -> Exists fun n => h1 z = tr n) :
    CompF P (fun z => splitF (enc (h1 z) (enc (h2 z) []))) :=
  cf_comp P IsSp (fun z => enc (h1 z) (enc (h2 z) [])) splitF (cf_pair P h1 h2 c1 c2) cf_split
    (fun z hz => by
      have ⟨n, hn⟩ := hu z hz
      exact Exists.intro n (Exists.intro (h2 z) (by show enc (h1 z) (enc (h2 z) []) = _; rw [hn])))

set_option maxHeartbeats 0 in
theorem cf_one (P : List Bool -> Prop) : CompF P (fun _ => tr 1) := by
  have c := cf_comp P IsU (fun z => tr z.length) (fun z => tr (pe (.c 1) z.length)) (cf_len P) (cf_poly (.c 1))
    (fun z _ => Exists.intro _ rfl)
  exact cf_ext P _ _ c (fun _ _ => rfl)

set_option maxHeartbeats 0 in
theorem cf_mul2 (P : List Bool -> Prop) (h1 h2 : List Bool -> List Bool) (c1 : CompF P h1) (c2 : CompF P h2)
    (a b : List Bool -> Nat) (ha : forall z, P z -> h1 z = tr (a z)) (hb : forall z, P z -> h2 z = tr (b z)) :
    CompF P (fun z => tr (b z * a z)) := by
  have cIn : CompF P (fun z => enc (h1 z) (enc (h2 z) (enc [] []))) :=
    cf_cons2 P h1 (fun z => enc (h2 z) (enc [] [])) c1
      (cf_cons2 P h2 (fun _ => enc [] []) c2 (cf_cons2 P (fun _ => []) (fun _ => []) (cf_nil P) (cf_nil P)))
  have c := cf_comp P IsGt _ (gtF (fun n _ => tr n)) cIn Found.Owf269.cf_mul
    (fun z hz => by
      show IsGt (enc (h1 z) (enc (h2 z) (enc [] [])))
      rw [ha z hz, hb z hz]
      exact Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
  refine cf_ext P _ _ c (fun z hz => ?_)
  show tr (b z * a z) = gtF (fun n _ => tr n) (enc (h1 z) (enc (h2 z) (enc [] [])))
  rw [ha z hz, hb z hz, Found.Owf269.mulF_val]

end Found.Owf274

#print axioms Found.Owf274.cf_cons2
#print axioms Found.Owf274.cf_app2
#print axioms Found.Owf274.cf_split2
#print axioms Found.Owf274.cf_one
#print axioms Found.Owf274.cf_mul2
