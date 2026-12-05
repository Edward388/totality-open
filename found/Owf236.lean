/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 236. found/Owf236 -- the hybrid law for a family, with the index in the advice
  (T332L, the general generator, P5c 9).

  The good candidate depends on the seed length, so the program D' of the hybrid argument reads
  its parameter string p from the advice: encRF n p j r a = encPQu n [] [] (enc <p, 1^j, r> a).
  The map enc u (enc <p, 1^j, r> []) to r ++ (tk 1 u ++ Gk (Gf p) j (dp 1 u)) is computed (cf_phiF,
  using Owf235.cf_GkF), and Owf234.law_adv gives the law (hyb_law_fam).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf235

namespace Found.Owf236

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf9 (Gk hd tl)
open Found.Owf140 (enc_len)
open Found.Owf143 (encPQu)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_pair cf_mono IsE cf_fst IsE2 cf_app IsSp cf_split)
open Found.Owf221 (IsE3 cf_third sndF appF splitF cf_snd)
open Found.Owf222 (IsP cf_cons)
open Found.Owf227 (thr consF splitF_val thr_val appF_val consF_val)
open Found.Owf235 (GfF IsPS kOne IsJ3 cf_GkF)

def wF (u p : List Bool) (j : Nat) (r : List Bool) : List Bool := enc u (enc (enc p (enc (tr j) (enc r []))) [])

def QF (w : List Bool) : Prop := Exists fun u => Exists fun p => Exists fun j => Exists fun r => w = wF u p j r

def fP (w : List Bool) : List Bool := sndF w
def fI (w : List Bool) : List Bool := fE (fP w)
def fJ (w : List Bool) : List Bool := sndF (fP w)
def fR (w : List Bool) : List Bool := thr (fP w)
def fSp (w : List Bool) : List Bool := splitF (enc (kOne w) (enc (fE w) []))
def fH (w : List Bool) : List Bool := fE (fSp w)
def fTl (w : List Bool) : List Bool := thr (fSp w)
def fGin (w : List Bool) : List Bool := consF (enc (fI w) (enc (enc (fJ w) (enc (fTl w) [])) []))
def fGk (Gf : List Bool -> List Bool -> List Bool) (w : List Bool) : List Bool :=
  Gk (Gf (fE (fGin w))) (sndF (fGin w)).length (thr (fGin w))
def fY1 (Gf : List Bool -> List Bool -> List Bool) (w : List Bool) : List Bool := appF (enc (fH w) (enc (fGk Gf w) []))
def phiF (Gf : List Bool -> List Bool -> List Bool) (w : List Bool) : List Bool := appF (enc (fR w) (enc (fY1 Gf w) []))

section
variable (u p : List Bool) (j : Nat) (r : List Bool)

theorem xP : fP (wF u p j r) = enc p (enc (tr j) (enc r [])) := by
  show fE (sE (enc u (enc (enc p (enc (tr j) (enc r []))) []))) = _
  rw [sE_enc, fE_enc]
theorem xI : fI (wF u p j r) = p := by
  show fE (fP (wF u p j r)) = _
  rw [xP, fE_enc]
theorem xJ : fJ (wF u p j r) = tr j := by
  show fE (sE (fP (wF u p j r))) = _
  rw [xP, sE_enc, fE_enc]
theorem xR : fR (wF u p j r) = r := by
  show thr (fP (wF u p j r)) = _
  rw [xP, thr_val]
theorem xSp : fSp (wF u p j r) = enc (tk 1 u) (enc (tr 1) (enc (dp 1 u) [])) := by
  show splitF (enc (tr 1) (enc (fE (enc u (enc (enc p (enc (tr j) (enc r []))) []))) [])) = _
  rw [fE_enc, splitF_val]
theorem xGin : fGin (wF u p j r) = enc p (enc (tr j) (enc (dp 1 u) [])) := by
  show consF (enc (fI (wF u p j r)) (enc (enc (fJ (wF u p j r)) (enc (thr (fSp (wF u p j r))) [])) [])) = _
  rw [xI, xJ, xSp, thr_val, consF_val]

theorem x_phi (Gf : List Bool -> List Bool -> List Bool) :
    phiF Gf (wF u p j r) = r ++ (tk 1 u ++ Gk (Gf p) j (dp 1 u)) := by
  have eGk : fGk Gf (wF u p j r) = Gk (Gf p) j (dp 1 u) := by
    show Gk (Gf (fE (fGin (wF u p j r)))) (sndF (fGin (wF u p j r))).length (thr (fGin (wF u p j r))) = _
    rw [xGin, fE_enc, thr_val]
    show Gk (Gf p) (fE (sE (enc p (enc (tr j) (enc (dp 1 u) []))))).length (dp 1 u) = _
    rw [sE_enc, fE_enc, tr_len]
  have eH : fH (wF u p j r) = tk 1 u := by
    show fE (fSp (wF u p j r)) = _
    rw [xSp, fE_enc]
  have eY1 : fY1 Gf (wF u p j r) = tk 1 u ++ Gk (Gf p) j (dp 1 u) := by
    show appF (enc (fH (wF u p j r)) (enc (fGk Gf (wF u p j r)) [])) = _
    rw [eH, eGk, appF_val]
  show appF (enc (fR (wF u p j r)) (enc (fY1 Gf (wF u p j r)) [])) = _
  rw [xR, eY1, appF_val]

end

set_option maxHeartbeats 0 in
theorem cf_phiF (Gf : List Bool -> List Bool -> List Bool) (hG : CompF IsPS (GfF Gf))
    (hG1 : forall (p s : List Bool), (Gf p s).length = s.length + 1) : CompF QF (phiF Gf) := by
  have pE : forall w, QF w -> IsE w := fun w h => by
    have ⟨u, p, j, r, hw⟩ := h
    exact Exists.intro _ (Exists.intro _ hw)
  have pE2 : forall w, QF w -> IsE2 w := fun w h => by
    have ⟨u, p, j, r, hw⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ hw))
  have cU : CompF QF fE := cf_mono IsE QF fE cf_fst pE
  have cP : CompF QF fP := cf_mono IsE2 QF _ cf_snd pE2
  have cI : CompF QF fI := cf_comp QF IsE fP fE cP cf_fst (fun w h => by
    have ⟨u, p, j, r, hw⟩ := h
    rw [hw, xP]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cJ : CompF QF fJ := cf_comp QF IsE2 fP _ cP cf_snd (fun w h => by
    have ⟨u, p, j, r, hw⟩ := h
    rw [hw, xP]
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
  have cR : CompF QF fR := cf_comp QF IsE3 fP _ cP cf_third (fun w h => by
    have ⟨u, p, j, r, hw⟩ := h
    rw [hw, xP]
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))))
  have cOne : CompF QF kOne := cf_comp QF Found.Owf220.IsU (fun w => tr w.length) _ (Found.Owf222.cf_len QF)
    (Found.Owf220.cf_poly (.c 1)) (fun w _ => Exists.intro _ rfl)
  have cSp : CompF QF fSp := cf_comp QF IsSp (fun w => enc (kOne w) (enc (fE w) [])) splitF
    (cf_pair QF kOne fE cOne cU) cf_split (fun w _ => Exists.intro 1 (Exists.intro _ rfl))
  have cH : CompF QF fH := cf_comp QF IsE fSp fE cSp cf_fst (fun w _ => Exists.intro _ (Exists.intro _ rfl))
  have cTl : CompF QF fTl := cf_comp QF IsE3 fSp _ cSp cf_third
    (fun w _ => Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro [] rfl))))
  have cGin : CompF QF fGin := cf_comp QF IsP _ consF (cf_pair QF fI _ cI (cf_pair QF fJ fTl cJ cTl)) cf_cons
    (fun w _ => Exists.intro _ (Exists.intro _ rfl))
  have cGk : CompF QF (fGk Gf) := cf_comp QF IsJ3 fGin _ cGin (cf_GkF Gf hG hG1) (fun w h => by
    have ⟨u, p, j, r, hw⟩ := h
    rw [hw, xGin]
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
  have cY1 : CompF QF (fY1 Gf) := cf_comp QF IsE2 _ appF (cf_pair QF fH (fGk Gf) cH cGk) cf_app
    (fun w _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  exact cf_comp QF IsE2 _ appF (cf_pair QF fR (fY1 Gf) cR cY1) cf_app
    (fun w _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))

def encRF (n : Nat) (p : List Bool) (j : Nat) (r a : List Bool) : List Bool := encPQu n [] [] (enc (enc p (enc (tr j) (enc r []))) a)

theorem hyb_law_fam (Gf : List Bool -> List Bool -> List Bool) (hG : CompF IsPS (GfF Gf))
    (hG1 : forall (p s : List Bool), (Gf p s).length = s.length + 1) (L : PE) (D : RMN.Prog) (b : PE) :
    Exists fun D' : RMN.Prog => Exists fun b' : PE =>
      forall n p j r a u, p.length + (j + 1 + r.length) <= pe L n -> u.length = n + 1 ->
        Found.Owf3.acc RMN D' (pe b' n) (enc u (encRF n p j r a)) =
          Found.Owf3.acc RMN D (pe b n) (enc (r ++ hd u :: Gk (Gf p) j (tl u)) a) := by
  let c : PE := .add (.add (.mul (.c 2) L) .x) (.c 4)
  have ⟨D', b', h⟩ := Found.Owf234.law_adv QF (phiF Gf) (cf_phiF Gf hG hG1) c D b
  refine Exists.intro D' (Exists.intro b' (fun n p j r a u hb hu => ?_))
  have hu' : u.length <= pe c n := by
    rw [hu]
    show n + 1 <= 2 * pe L n + n + 4
    exact Nat.add_le_add (Nat.le_add_left n _) (Nat.le_add_left 1 3)
  have hP : (enc p (enc (tr j) (enc r []))).length <= pe c n := by
    rw [enc_len, enc_len, enc_len, tr_len]
    show p.length + p.length + 2 + (j + j + 2 + (r.length + r.length + 2 + 0)) <= 2 * pe L n + n + 4
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left 2 hb) (Nat.le_add_right _ n)) 4)
    generalize r.length = R
    generalize p.length = P
    lib_nat
  have e := h n u (enc p (enc (tr j) (enc r []))) a
    (Exists.intro u (Exists.intro p (Exists.intro j (Exists.intro r rfl)))) hu' hP
  refine e.trans ?_
  show Found.Owf3.acc RMN D (pe b n) (enc (phiF Gf (wF u p j r)) a) = _
  rw [x_phi, Found.Owf232.y_eq (Gf p) r u j n hu]

end Found.Owf236

#print axioms Found.Owf236.xP
#print axioms Found.Owf236.xI
#print axioms Found.Owf236.xJ
#print axioms Found.Owf236.xR
#print axioms Found.Owf236.xSp
#print axioms Found.Owf236.xGin
#print axioms Found.Owf236.x_phi
#print axioms Found.Owf236.cf_phiF
#print axioms Found.Owf236.hyb_law_fam
