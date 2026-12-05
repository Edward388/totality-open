/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 246. found/Owf246 -- the candidate family is computed on well-formed parameters
  (T332L, P5c (ii)).

  On w = enc p (enc s []) with WfP p, the six fields of p are read by the tuple projections
  (Owf226.cf_proj), the seed is put after them with the cons stage, and Owf227.cf_gcF computes
  the candidate generator: CompF (IsPSP WfP) (GfF (GCf F)), and with padding (Owf245.cf_padTP)
  the padded family is computed too.
    * tup6, cf_insS, cf_GCf, cf_GCfPad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf245

namespace Found.Owf246

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf185 (Comp)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_pair cf_mono cf_ext IsE cf_fst IsE2)
open Found.Owf221 (sndF cf_snd)
open Found.Owf222 (IsP cf_cons cf_wrap)
open Found.Owf226 (IsTupF sEk cf_proj)
open Found.Owf227 (IsGC gcF consF consF_val cf_gcF tup_down)
open Found.Owf235 (GfF)
open Found.Owf243 (padT)
open Found.Owf244 (IsPSP)
open Found.Owf245 (pc WfP insS insS_pc GCf cf_padTP)

theorem tup6 (w : List Bool) (h : IsPSP WfP w) : IsTupF 6 (fE w) := by
  have ⟨p, s, hw, n, t1, m1, m2, A, B, hp⟩ := h
  rw [hw, hp, fE_enc]
  exact Exists.intro _ (Exists.intro _ (And.intro rfl (Exists.intro _ (Exists.intro _ (And.intro rfl
    (Exists.intro _ (Exists.intro _ (And.intro rfl (Exists.intro _ (Exists.intro _ (And.intro rfl
    (Exists.intro _ (Exists.intro _ (And.intro rfl (Exists.intro _ (Exists.intro _ (And.intro rfl
    True.intro)))))))))))))))))

/-- The k-th field of the parameter string. -/
def pk (k : Nat) (w : List Bool) : List Bool := fE (sEk k (fE w))

set_option maxHeartbeats 0 in
theorem cf_pk (k d : Nat) (hkd : (k + 1) + d = 6) : CompF (IsPSP WfP) (pk k) := by
  have cP : CompF (IsPSP WfP) fE := cf_mono IsE (IsPSP WfP) fE cf_fst (fun w h => by
    have ⟨p, s, hw, _hp⟩ := h
    exact Exists.intro _ (Exists.intro _ hw))
  exact cf_comp (IsPSP WfP) (IsTupF (k + 1)) fE (fun z => fE (sEk k z)) cP (cf_proj k)
    (fun w h => tup_down d (k + 1) (fE w) (by rw [hkd]; exact tup6 w h))

def q6 (w : List Bool) : List Bool := enc (sndF w) []
def qc (a b : List Bool -> List Bool) (w : List Bool) : List Bool := consF (enc (a w) (enc (b w) []))

set_option maxHeartbeats 0 in
theorem cf_qc (a b : List Bool -> List Bool) (ca : CompF (IsPSP WfP) a) (cb : CompF (IsPSP WfP) b) :
    CompF (IsPSP WfP) (qc a b) :=
  cf_comp (IsPSP WfP) IsP _ consF (cf_pair (IsPSP WfP) a b ca cb) cf_cons
    (fun _ _ => Exists.intro _ (Exists.intro _ rfl))

def qIns (w : List Bool) : List Bool :=
  qc (pk 0) (qc (pk 1) (qc (pk 2) (qc (pk 3) (qc (pk 4) (qc (pk 5) q6))))) w

theorem qIns_val (w : List Bool) : qIns w = insS (fE w) (sndF w) := by
  show consF (enc (pk 0 w) (enc (consF (enc (pk 1 w) (enc (consF (enc (pk 2 w) (enc (consF (enc (pk 3 w)
    (enc (consF (enc (pk 4 w) (enc (consF (enc (pk 5 w) (enc (q6 w) []))) []))) []))) []))) []))) [])) = _
  rw [consF_val, consF_val, consF_val, consF_val, consF_val, consF_val]
  all_goals rfl

set_option maxHeartbeats 0 in
theorem cf_insS : CompF (IsPSP WfP) (fun w => insS (fE w) (sndF w)) := by
  have cS : CompF (IsPSP WfP) sndF := cf_mono IsE2 (IsPSP WfP) _ cf_snd (fun w h => by
    have ⟨p, s, hw, _hp⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ hw)))
  have c6 : CompF (IsPSP WfP) q6 :=
    cf_comp (IsPSP WfP) (fun _ => True) sndF (fun z => enc z []) cS (cf_wrap _) (fun _ _ => True.intro)
  have cq : CompF (IsPSP WfP) qIns :=
    cf_qc _ _ (cf_pk 0 5 rfl) (cf_qc _ _ (cf_pk 1 4 rfl) (cf_qc _ _ (cf_pk 2 3 rfl) (cf_qc _ _ (cf_pk 3 2 rfl)
      (cf_qc _ _ (cf_pk 4 1 rfl) (cf_qc _ _ (cf_pk 5 0 rfl) c6)))))
  exact cf_ext (IsPSP WfP) _ _ cq (fun w _ => (qIns_val w).symm)

set_option maxHeartbeats 0 in
theorem cf_GCf (F : List Bool -> List Bool) (hF : Comp F) (cF : PE)
    (hFl : forall x : List Bool, (F x).length <= pe cF x.length) : CompF (IsPSP WfP) (GfF (GCf F)) :=
  cf_comp (IsPSP WfP) IsGC (fun w => insS (fE w) (sndF w)) (gcF F) cf_insS (cf_gcF F hF cF hFl) (fun w h => by
    have ⟨p, s, hw, n, t1, m1, m2, A, B, hp⟩ := h
    show IsGC (insS (fE w) (sndF w))
    rw [hw, hp, fE_enc]
    show IsGC (insS (pc n t1 m1 m2 A B) (fE (sE (enc (pc n t1 m1 m2 A B) (enc s [])))))
    rw [sE_enc, fE_enc, insS_pc]
    exact Exists.intro n (Exists.intro t1 (Exists.intro m1 (Exists.intro m2 (Exists.intro A (Exists.intro B
      (Exists.intro s rfl)))))))

set_option maxHeartbeats 0 in
theorem cf_GCfPad (F : List Bool -> List Bool) (hF : Comp F) (cF : PE)
    (hFl : forall x : List Bool, (F x).length <= pe cF x.length) :
    CompF (IsPSP WfP) (GfF (padT (GCf F))) :=
  cf_padTP WfP (GCf F) (cf_GCf F hF cF hFl)

end Found.Owf246

#print axioms Found.Owf246.tup6
#print axioms Found.Owf246.cf_pk
#print axioms Found.Owf246.qIns_val
#print axioms Found.Owf246.cf_insS
#print axioms Found.Owf246.cf_GCf
#print axioms Found.Owf246.cf_GCfPad
