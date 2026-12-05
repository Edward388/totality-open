/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 245. found/Owf245 -- the candidate family with its parameters in the advice
  (T332L, P5c (ii)).

  The parameter string of the candidate generator is pc n t1 m1 m2 A B, the six numbers in unary.
  WfP p says p has this shape.  insS p s puts the seed after the six fields, so
  insS (pc ..) s = gcI .. s (Owf227), and the family GCf F p s = gcF F (insS p s) is the candidate
  generator gcO on well-formed parameters.  Padding (Owf243) is kept computable on the restricted
  domain (cf_padTP).
    * pc, WfP, insS, insS_pc, GCf, GCf_pc, cf_padTP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf244

namespace Found.Owf245

open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf147 (tr_len)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_pair cf_mono cf_ext IsE cf_fst IsE2 cf_split IsSp)
open Found.Owf221 (sndF appF splitF cf_snd)
open Found.Owf222 (cf_len cf_nil)
open Found.Owf227 (splitF_val appF_val gcI gcF gcF_val)
open Found.Owf235 (GfF kOne)
open Found.Owf243 (padT kS kPad kOut kS_val kOut_val)
open Found.Owf244 (IsPSP)

/-- The parameter string. -/
def pc (n t1 m1 m2 A B : Nat) : List Bool :=
  enc (tr n) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr A) (enc (tr B) [])))))

/-- Well-formed parameter strings. -/
def WfP (p : List Bool) : Prop :=
  Exists fun n => Exists fun t1 => Exists fun m1 => Exists fun m2 => Exists fun A => Exists fun B =>
    p = pc n t1 m1 m2 A B

/-- The seed placed after the six fields. -/
def insS (p s : List Bool) : List Bool :=
  enc (fE p) (enc (fE (sE p)) (enc (fE (sE (sE p))) (enc (fE (sE (sE (sE p))))
    (enc (fE (sE (sE (sE (sE p))))) (enc (fE (sE (sE (sE (sE (sE p)))))) (enc s []))))))

theorem insS_pc (n t1 m1 m2 A B : Nat) (s : List Bool) : insS (pc n t1 m1 m2 A B) s = gcI n t1 m1 m2 A B s := by
  unfold insS pc gcI
  rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, fE_enc, fE_enc, fE_enc, fE_enc, fE_enc, fE_enc]

/-- The candidate family. -/
def GCf (F : List Bool -> List Bool) (p s : List Bool) : List Bool := gcF F (insS p s)

theorem GCf_pc (F : List Bool -> List Bool) (n t1 m1 m2 A B : Nat) (s : List Bool) :
    GCf F (pc n t1 m1 m2 A B) s = Found.Owf227.gcO F n t1 m1 m2 A B s := by
  show gcF F (insS (pc n t1 m1 m2 A B) s) = _
  rw [insS_pc, gcF_val]

set_option maxHeartbeats 0 in
theorem cf_padTP (Pp : List Bool -> Prop) (Gf : List Bool -> List Bool -> List Bool) (hG : CompF (IsPSP Pp) (GfF Gf)) :
    CompF (IsPSP Pp) (GfF (padT Gf)) := by
  have pE2 : forall w, (IsPSP Pp) w -> IsE2 w := fun w h => by
    have ⟨p, s, hw, _hp⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ hw))
  have cOne : CompF (IsPSP Pp) kOne := cf_comp (IsPSP Pp) Found.Owf220.IsU (fun w => tr w.length) _ (cf_len (IsPSP Pp))
    (Found.Owf220.cf_poly (.c 1)) (fun w _ => Exists.intro _ rfl)
  have cLs : CompF (IsPSP Pp) (fun w => tr (sndF w).length) :=
    cf_comp (IsPSP Pp) (fun _ => True) sndF (fun z => tr z.length) (cf_mono IsE2 (IsPSP Pp) _ cf_snd pE2) (cf_len _)
      (fun _ _ => trivial)
  have cS : CompF (IsPSP Pp) kS := cf_comp (IsPSP Pp) IsE2 _ appF (cf_pair (IsPSP Pp) kOne _ cOne cLs) Found.Owf219.cf_app
    (fun w _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  have cPad : CompF (IsPSP Pp) (kPad Gf) := cf_comp (IsPSP Pp) IsE2 _ appF (cf_pair (IsPSP Pp) (GfF Gf) kS hG cS)
    Found.Owf219.cf_app (fun w _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  have cSp : CompF (IsPSP Pp) (fun w => splitF (enc (kS w) (enc (kPad Gf w) []))) :=
    cf_comp (IsPSP Pp) IsSp _ splitF (cf_pair (IsPSP Pp) kS (kPad Gf) cS cPad) cf_split (fun w h => by
      have ⟨p, s, hw, _hp⟩ := h
      rw [hw, kS_val]
      exact Exists.intro _ (Exists.intro _ rfl))
  have cOut : CompF (IsPSP Pp) (kOut Gf) := cf_comp (IsPSP Pp) IsE _ fE cSp cf_fst (fun w h => by
    have ⟨p, s, hw, _hp⟩ := h
    show IsE (splitF (enc (kS w) (enc (kPad Gf w) [])))
    rw [hw, kS_val, splitF_val]
    exact Exists.intro _ (Exists.intro _ rfl))
  refine cf_ext (IsPSP Pp) _ _ cOut (fun w h => ?_)
  have ⟨p, s, hw, _hp⟩ := h
  rw [hw, kOut_val]
  show padT Gf (fE (enc p (enc s []))) (fE (sE (enc p (enc s [])))) = _
  rw [sE_enc, fE_enc, fE_enc]

end Found.Owf245

#print axioms Found.Owf245.insS_pc
#print axioms Found.Owf245.GCf_pc
#print axioms Found.Owf245.cf_padTP
