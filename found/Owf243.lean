/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 243. found/Owf243 -- making a family length-exact (T332L, P5c (ii)).

  Owf236.hyb_law_fam needs |Gf p s| = |s| + 1 for every p and s, while the candidate generator
  has that length only on seeds of its own length.  The padded family
      padT Gf p s = tk (|s| + 1) (Gf p s ++ 1^(|s|+1))
  always has length |s| + 1, equals Gf p s where Gf p s already has that length, is computed
  when Gf is (cf_padT), and its iterate agrees with that of Gf on seeds of a length m where
  Gf p keeps length m + 1 (gk_padT).
    * padT, padT_len, padT_eq, gk_padT, cf_padT.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf242

namespace Found.Owf243

open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf9 (Gk hd tl)
open Found.Owf147 (tr_len)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_pair cf_mono cf_ext IsE cf_fst IsE2 cf_split IsSp)
open Found.Owf221 (sndF appF splitF cf_snd)
open Found.Owf222 (cf_len cf_nil)
open Found.Owf227 (splitF_val appF_val)
open Found.Owf230 (tl_len)
open Found.Owf235 (GfF IsPS kOne)

/-- The padded family. -/
def padT (Gf : List Bool -> List Bool -> List Bool) (p s : List Bool) : List Bool :=
  tk (s.length + 1) (Gf p s ++ tr (s.length + 1))

theorem tk_len_ge : forall (k : Nat) (l : List Bool), k <= l.length -> (tk k l).length = k
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, _ :: l, h => congrArg Nat.succ (tk_len_ge k l (Nat.le_of_succ_le_succ h))

theorem len_app (u v : List Bool) : (u ++ v).length = u.length + v.length := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons b u ih =>
    show (u ++ v).length + 1 = u.length + 1 + v.length
    rw [ih]
    generalize u.length = a
    generalize v.length = c
    lib_nat

theorem padT_len (Gf : List Bool -> List Bool -> List Bool) (p s : List Bool) :
    (padT Gf p s).length = s.length + 1 := by
  refine tk_len_ge _ _ ?_
  rw [len_app, tr_len]
  exact Nat.le_add_left _ _

theorem padT_eq (Gf : List Bool -> List Bool -> List Bool) (p s : List Bool)
    (h : (Gf p s).length = s.length + 1) : padT Gf p s = Gf p s :=
  Found.Owf44.tk_app' _ _ _ h

theorem gk_padT (Gf : List Bool -> List Bool -> List Bool) (p : List Bool) (m : Nat)
    (h : forall s : List Bool, s.length = m -> (Gf p s).length = m + 1) :
    forall (j : Nat) (s : List Bool), s.length = m -> Gk (padT Gf p) j s = Gk (Gf p) j s
  | 0, _, _ => rfl
  | j + 1, s, hs => by
    have h1 : (Gf p s).length = s.length + 1 := (h s hs).trans (congrArg Nat.succ hs.symm)
    show hd (padT Gf p s) :: Gk (padT Gf p) j (tl (padT Gf p s)) = hd (Gf p s) :: Gk (Gf p) j (tl (Gf p s))
    rw [padT_eq Gf p s h1, gk_padT Gf p m h j (tl (Gf p s)) (tl_len _ m (h s hs))]

def kS (w : List Bool) : List Bool := appF (enc (kOne w) (enc (tr (sndF w).length) []))
def kPad (Gf : List Bool -> List Bool -> List Bool) (w : List Bool) : List Bool := appF (enc (GfF Gf w) (enc (kS w) []))
def kOut (Gf : List Bool -> List Bool -> List Bool) (w : List Bool) : List Bool := fE (splitF (enc (kS w) (enc (kPad Gf w) [])))

theorem kS_val (p s : List Bool) : kS (enc p (enc s [])) = tr (s.length + 1) := by
  show appF (enc (kOne (enc p (enc s []))) (enc (tr (fE (sE (enc p (enc s [])))).length) [])) = _
  rw [appF_val, sE_enc, fE_enc]
  all_goals rfl

theorem kOut_val (Gf : List Bool -> List Bool -> List Bool) (p s : List Bool) :
    kOut Gf (enc p (enc s [])) = padT Gf p s := by
  unfold kOut kPad
  rw [kS_val, appF_val, splitF_val, fE_enc]
  show tk (s.length + 1) (Gf (fE (enc p (enc s []))) (fE (sE (enc p (enc s [])))) ++ tr (s.length + 1)) = _
  rw [sE_enc, fE_enc, fE_enc]
  all_goals rfl

set_option maxHeartbeats 0 in
theorem cf_padT (Gf : List Bool -> List Bool -> List Bool) (hG : CompF IsPS (GfF Gf)) :
    CompF IsPS (GfF (padT Gf)) := by
  have pE2 : forall w, IsPS w -> IsE2 w := fun w h => by
    have ⟨p, s, hw⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ hw))
  have cOne : CompF IsPS kOne := cf_comp IsPS Found.Owf220.IsU (fun w => tr w.length) _ (cf_len IsPS)
    (Found.Owf220.cf_poly (.c 1)) (fun w _ => Exists.intro _ rfl)
  have cLs : CompF IsPS (fun w => tr (sndF w).length) :=
    cf_comp IsPS (fun _ => True) sndF (fun z => tr z.length) (cf_mono IsE2 IsPS _ cf_snd pE2) (cf_len _)
      (fun _ _ => trivial)
  have cS : CompF IsPS kS := cf_comp IsPS IsE2 _ appF (cf_pair IsPS kOne _ cOne cLs) Found.Owf219.cf_app
    (fun w _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  have cPad : CompF IsPS (kPad Gf) := cf_comp IsPS IsE2 _ appF (cf_pair IsPS (GfF Gf) kS hG cS)
    Found.Owf219.cf_app (fun w _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  have cSp : CompF IsPS (fun w => splitF (enc (kS w) (enc (kPad Gf w) []))) :=
    cf_comp IsPS IsSp _ splitF (cf_pair IsPS kS (kPad Gf) cS cPad) cf_split (fun w h => by
      have ⟨p, s, hw⟩ := h
      rw [hw, kS_val]
      exact Exists.intro _ (Exists.intro _ rfl))
  have cOut : CompF IsPS (kOut Gf) := cf_comp IsPS IsE _ fE cSp cf_fst (fun w h => by
    have ⟨p, s, hw⟩ := h
    show IsE (splitF (enc (kS w) (enc (kPad Gf w) [])))
    rw [hw, kS_val, splitF_val]
    exact Exists.intro _ (Exists.intro _ rfl))
  refine cf_ext IsPS _ _ cOut (fun w h => ?_)
  have ⟨p, s, hw⟩ := h
  rw [hw, kOut_val]
  show padT Gf (fE (enc p (enc s []))) (fE (sE (enc p (enc s [])))) = _
  rw [sE_enc, fE_enc, fE_enc]

end Found.Owf243

#print axioms Found.Owf243.padT_len
#print axioms Found.Owf243.padT_eq
#print axioms Found.Owf243.gk_padT
#print axioms Found.Owf243.cf_padT
