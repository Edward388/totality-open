/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 244. found/Owf244 -- the hybrid law for a family whose parameter satisfies a
  predicate Pp (T332L, P5c (ii)).

  Owf236.hyb_law_fam asks the family to be computed for every parameter string p.  The candidate
  family reads its parameters from p, which the stages can only do on well-formed p.  Here every
  domain carries Pp p (PS3P, IsPSP, IsJ3P, QFP); the proofs of Owf235.cf_gK3, Owf235.cf_GkF,
  Owf236.cf_phiF and Owf236.hyb_law_fam go through unchanged, since the iteration keeps p and
  Owf234.law_adv only looks at the actual input.  The law then holds for every p with Pp p.
    * PS3P, IsPSP, IsJ3P, QFP, ppf;
    * cf_gK3P, cf_GkFP, cf_phiFP, hyb_law_famP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf243

namespace Found.Owf244

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf9 (Gk hd tl)
open Found.Owf140 (enc_len)
open Found.Owf143 (encPQu)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf215 (iterL)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_pair cf_mono cf_ext IsE cf_fst IsE2 cf_app IsSp cf_split)
open Found.Owf220 (IsU cf_poly)
open Found.Owf221 (IsE3 cf_third sndF appF splitF cf_snd appA)
open Found.Owf222 (IsP cf_cons cf_len cf_nil)
open Found.Owf227 (thr consF splitF_val thr_val appF_val consF_val)
open Found.Owf229 (cf_iterG)
open Found.Owf230 (sK cons_of_len sK_len gk_len)
open Found.Owf235 (pr3 GfF kOne kG3 kSp3 kAcc3 kRest3 gK3 pr3_thr pr3_snd iter_gK3 kX03 pr3_len)
open Found.Owf236 (wF fP fI fJ fR fSp fH fTl fGin fGk fY1 phiF xP xI xJ xR xSp xGin x_phi encRF)

def PS3P (Pp : List Bool -> Prop) (z : List Bool) : Prop :=
  Exists fun acc => Exists fun s => Exists fun p => z = pr3 acc s p /\ Pp p

def IsPSP (Pp : List Bool -> Prop) (w : List Bool) : Prop :=
  Exists fun p => Exists fun s => w = enc p (enc s []) /\ Pp p

def IsJ3P (Pp : List Bool -> Prop) (z : List Bool) : Prop :=
  Exists fun p => Exists fun j => Exists fun s => z = enc p (enc (tr j) (enc s [])) /\ Pp p

def QFP (Pp : List Bool -> Prop) (w : List Bool) : Prop :=
  Exists fun u => Exists fun p => Exists fun j => Exists fun r => w = wF u p j r /\ Pp p

theorem ppf (Pp : List Bool -> Prop) (z : List Bool) (h : IsJ3P Pp z) : Pp (fE z) := by
  have ⟨p, j, s, hz, hp⟩ := h
  rw [hz, fE_enc]
  exact hp

set_option maxHeartbeats 0 in
theorem cf_gK3P (Pp : List Bool -> Prop) (Gf : List Bool -> List Bool -> List Bool) (hG : CompF (IsPSP Pp) (GfF Gf)) : CompF (PS3P Pp) (gK3 Gf) := by
  have pE : forall z, (PS3P Pp) z -> IsE z := fun z h => by
    have ⟨acc, s, p, hz, _hp⟩ := h
    exact Exists.intro _ (Exists.intro _ hz)
  have pE2 : forall z, (PS3P Pp) z -> IsE2 z := fun z h => by
    have ⟨acc, s, p, hz, _hp⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ hz))
  have pE3 : forall z, (PS3P Pp) z -> IsE3 z := fun z h => by
    have ⟨acc, s, p, hz, _hp⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro [] hz)))
  have cA : CompF (PS3P Pp) fE := cf_mono IsE (PS3P Pp) fE cf_fst pE
  have cS : CompF (PS3P Pp) sndF := cf_mono IsE2 (PS3P Pp) _ cf_snd pE2
  have cI : CompF (PS3P Pp) thr := cf_mono IsE3 (PS3P Pp) _ cf_third pE3
  have cG : CompF (PS3P Pp) (kG3 Gf) := cf_comp (PS3P Pp) (IsPSP Pp) (fun z => enc (thr z) (enc (sndF z) [])) (GfF Gf)
    (cf_pair (PS3P Pp) thr sndF cI cS) hG (fun z h => by
      have ⟨acc, s, p, hz, _hp⟩ := h
      rw [hz, pr3_thr, pr3_snd]
      exact Exists.intro _ (Exists.intro _ (And.intro rfl _hp)))
  have cOne : CompF (PS3P Pp) kOne := cf_comp (PS3P Pp) IsU (fun z => tr z.length) _ (cf_len (PS3P Pp)) (cf_poly (.c 1))
    (fun z _ => Exists.intro _ rfl)
  have cSp : CompF (PS3P Pp) (kSp3 Gf) := cf_comp (PS3P Pp) IsSp (fun z => enc (kOne z) (enc (kG3 Gf z) [])) splitF
    (cf_pair (PS3P Pp) kOne (kG3 Gf) cOne cG) cf_split (fun z _ => Exists.intro 1 (Exists.intro _ rfl))
  have cF : CompF (PS3P Pp) (fun z => fE (kSp3 Gf z)) := cf_comp (PS3P Pp) IsE (kSp3 Gf) fE cSp cf_fst
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have cT : CompF (PS3P Pp) (fun z => thr (kSp3 Gf z)) := cf_comp (PS3P Pp) IsE3 (kSp3 Gf) _ cSp cf_third
    (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro [] rfl))))
  have cAcc : CompF (PS3P Pp) (kAcc3 Gf) :=
    cf_comp (PS3P Pp) IsE2 _ appF (cf_pair (PS3P Pp) fE _ cA cF) cf_app (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  have cRest : CompF (PS3P Pp) (kRest3 Gf) := cf_pair (PS3P Pp) _ thr cT cI
  exact cf_comp (PS3P Pp) IsP _ consF (cf_pair (PS3P Pp) (kAcc3 Gf) (kRest3 Gf) cAcc cRest) cf_cons
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))

set_option maxHeartbeats 0 in
theorem cf_GkFP (Pp : List Bool -> Prop) (Gf : List Bool -> List Bool -> List Bool) (hG : CompF (IsPSP Pp) (GfF Gf))
    (hG1 : forall (p s : List Bool), (Gf p s).length = s.length + 1) :
    CompF (IsJ3P Pp) (fun z => Gk (Gf (fE z)) (sndF z).length (thr z)) := by
  have pE : forall z, (IsJ3P Pp) z -> IsE z := fun z h => by
    have ⟨p, j, s, hz, _hp⟩ := h
    exact Exists.intro _ (Exists.intro _ hz)
  have pE2 : forall z, (IsJ3P Pp) z -> IsE2 z := fun z h => by
    have ⟨p, j, s, hz, _hp⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ hz))
  have pE3 : forall z, (IsJ3P Pp) z -> IsE3 z := fun z h => by
    have ⟨p, j, s, hz, _hp⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro [] hz)))
  have vals : forall z, (IsJ3P Pp) z -> Exists fun p => Exists fun j => Exists fun s =>
      fE z = p /\ sndF z = tr j /\ thr z = s /\ z.length = p.length + p.length + 2 + (j + j + 2 + (s.length + s.length + 2 + 0)) := by
    intro z h
    have ⟨p, j, s, hz, _hp⟩ := h
    refine Exists.intro p (Exists.intro j (Exists.intro s (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
    · rw [hz, fE_enc]
    · rw [hz]
      show fE (sE (enc p (enc (tr j) (enc s [])))) = _
      rw [sE_enc, fE_enc]
    · rw [hz, thr_val]
    · rw [hz, enc_len, enc_len, enc_len, tr_len]
      all_goals rfl
  have cX0 : CompF (IsJ3P Pp) kX03 := cf_comp (IsJ3P Pp) IsP _ consF
    (cf_pair (IsJ3P Pp) _ _ (cf_nil (IsJ3P Pp)) (cf_pair (IsJ3P Pp) thr fE (cf_mono IsE3 (IsJ3P Pp) _ cf_third pE3) (cf_mono IsE (IsJ3P Pp) fE cf_fst pE)))
    cf_cons (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have vX0 : forall z, kX03 z = pr3 [] (thr z) (fE z) := by
    intro z
    show consF (enc [] (enc (enc (thr z) (enc (fE z) [])) [])) = _
    rw [consF_val]
    all_goals rfl
  have cIt := cf_iterG (IsJ3P Pp) (PS3P Pp) (gK3 Gf) kX03 sndF (fun z => (sndF z).length) (cf_gK3P Pp Gf hG) cX0
    (cf_mono IsE2 (IsJ3P Pp) _ cf_snd pE2)
    (fun z h => by
      have ⟨p, j, s, e1, e2, e3, e4⟩ := vals z h
      show sndF z = tr (sndF z).length
      rw [e2, tr_len])
    (.add (.mul (.c 4) .x) (.c 4))
    (fun z h k hk => by
      have ⟨p, j, s, e1, e2, e3, e4⟩ := vals z h
      rw [vX0 z, iter_gK3 Gf (fE z) (hG1 _) k [] (thr z)]
      refine And.intro (Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro rfl (ppf Pp z h))))) ?_
      rw [pr3_len, sK_len (Gf (fE z)) (hG1 _), e3, e1, e4]
      have hk' : k <= j := by
        rw [e2, tr_len] at hk
        exact Nat.le_of_lt hk
      show 2 * ([] ++ Gk (Gf p) k s).length + 2 * s.length + 2 * p.length + 6 <= _
      rw [show ([] ++ Gk (Gf p) k s) = Gk (Gf p) k s from rfl, gk_len]
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hk') _) _) 6) ?_
      show 2 * j + 2 * s.length + 2 * p.length + 6 <=
        4 * (p.length + p.length + 2 + (j + j + 2 + (s.length + s.length + 2 + 0))) + 4
      exact Nat.le.intro (k := 6 * p.length + 6 * j + 6 * s.length + 22) (by
        generalize s.length = q
        generalize p.length = c
        lib_nat))
  have cOut := cf_comp (IsJ3P Pp) (PS3P Pp) _ fE cIt (cf_mono IsE (PS3P Pp) fE cf_fst (fun z h => by
      have ⟨a, s, p, hz, _hp⟩ := h
      exact Exists.intro _ (Exists.intro _ hz)))
    (fun z h => by
      show (PS3P Pp) (iterL (gK3 Gf) (sndF z).length (kX03 z))
      rw [vX0 z, iter_gK3 Gf (fE z) (hG1 _)]
      exact Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro rfl (ppf Pp z h)))))
  refine cf_ext (IsJ3P Pp) _ _ cOut (fun z h => ?_)
  show Gk (Gf (fE z)) (sndF z).length (thr z) = fE (iterL (gK3 Gf) (sndF z).length (kX03 z))
  rw [vX0 z, iter_gK3 Gf (fE z) (hG1 _)]
  show _ = fE (enc ([] ++ Gk (Gf (fE z)) (sndF z).length (thr z)) (enc _ (enc _ [])))
  rw [fE_enc]
  all_goals rfl

set_option maxHeartbeats 0 in
theorem cf_phiFP (Pp : List Bool -> Prop) (Gf : List Bool -> List Bool -> List Bool) (hG : CompF (IsPSP Pp) (GfF Gf))
    (hG1 : forall (p s : List Bool), (Gf p s).length = s.length + 1) : CompF (QFP Pp) (phiF Gf) := by
  have pE : forall w, (QFP Pp) w -> IsE w := fun w h => by
    have ⟨u, p, j, r, hw, _hp⟩ := h
    exact Exists.intro _ (Exists.intro _ hw)
  have pE2 : forall w, (QFP Pp) w -> IsE2 w := fun w h => by
    have ⟨u, p, j, r, hw, _hp⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ hw))
  have cU : CompF (QFP Pp) fE := cf_mono IsE (QFP Pp) fE cf_fst pE
  have cP : CompF (QFP Pp) fP := cf_mono IsE2 (QFP Pp) _ cf_snd pE2
  have cI : CompF (QFP Pp) fI := cf_comp (QFP Pp) IsE fP fE cP cf_fst (fun w h => by
    have ⟨u, p, j, r, hw, _hp⟩ := h
    rw [hw, xP]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cJ : CompF (QFP Pp) fJ := cf_comp (QFP Pp) IsE2 fP _ cP cf_snd (fun w h => by
    have ⟨u, p, j, r, hw, _hp⟩ := h
    rw [hw, xP]
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
  have cR : CompF (QFP Pp) fR := cf_comp (QFP Pp) IsE3 fP _ cP cf_third (fun w h => by
    have ⟨u, p, j, r, hw, _hp⟩ := h
    rw [hw, xP]
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))))
  have cOne : CompF (QFP Pp) kOne := cf_comp (QFP Pp) Found.Owf220.IsU (fun w => tr w.length) _ (Found.Owf222.cf_len (QFP Pp))
    (Found.Owf220.cf_poly (.c 1)) (fun w _ => Exists.intro _ rfl)
  have cSp : CompF (QFP Pp) fSp := cf_comp (QFP Pp) IsSp (fun w => enc (kOne w) (enc (fE w) [])) splitF
    (cf_pair (QFP Pp) kOne fE cOne cU) cf_split (fun w _ => Exists.intro 1 (Exists.intro _ rfl))
  have cH : CompF (QFP Pp) fH := cf_comp (QFP Pp) IsE fSp fE cSp cf_fst (fun w _ => Exists.intro _ (Exists.intro _ rfl))
  have cTl : CompF (QFP Pp) fTl := cf_comp (QFP Pp) IsE3 fSp _ cSp cf_third
    (fun w _ => Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro [] rfl))))
  have cGin : CompF (QFP Pp) fGin := cf_comp (QFP Pp) IsP _ consF (cf_pair (QFP Pp) fI _ cI (cf_pair (QFP Pp) fJ fTl cJ cTl)) cf_cons
    (fun w _ => Exists.intro _ (Exists.intro _ rfl))
  have cGk : CompF (QFP Pp) (fGk Gf) := cf_comp (QFP Pp) (IsJ3P Pp) fGin _ cGin (cf_GkFP Pp Gf hG hG1) (fun w h => by
    have ⟨u, p, j, r, hw, _hp⟩ := h
    rw [hw, xGin]
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro rfl _hp))))
  have cY1 : CompF (QFP Pp) (fY1 Gf) := cf_comp (QFP Pp) IsE2 _ appF (cf_pair (QFP Pp) fH (fGk Gf) cH cGk) cf_app
    (fun w _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  exact cf_comp (QFP Pp) IsE2 _ appF (cf_pair (QFP Pp) fR (fY1 Gf) cR cY1) cf_app
    (fun w _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))

theorem hyb_law_famP (Pp : List Bool -> Prop) (Gf : List Bool -> List Bool -> List Bool) (hG : CompF (IsPSP Pp) (GfF Gf))
    (hG1 : forall (p s : List Bool), (Gf p s).length = s.length + 1) (L : PE) (D : RMN.Prog) (b : PE) :
    Exists fun D' : RMN.Prog => Exists fun b' : PE =>
      forall n p j r a u, Pp p -> p.length + (j + 1 + r.length) <= pe L n -> u.length = n + 1 ->
        Found.Owf3.acc RMN D' (pe b' n) (enc u (encRF n p j r a)) =
          Found.Owf3.acc RMN D (pe b n) (enc (r ++ hd u :: Gk (Gf p) j (tl u)) a) := by
  let c : PE := .add (.add (.mul (.c 2) L) .x) (.c 4)
  have ⟨D', b', h⟩ := Found.Owf234.law_adv (QFP Pp) (phiF Gf) (cf_phiFP Pp Gf hG hG1) c D b
  refine Exists.intro D' (Exists.intro b' (fun n p j r a u hpp hb hu => ?_))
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
    (Exists.intro u (Exists.intro p (Exists.intro j (Exists.intro r (And.intro rfl hpp))))) hu' hP
  refine e.trans ?_
  show Found.Owf3.acc RMN D (pe b n) (enc (phiF Gf (wF u p j r)) a) = _
  rw [x_phi, Found.Owf232.y_eq (Gf p) r u j n hu]

end Found.Owf244

#print axioms Found.Owf244.ppf
#print axioms Found.Owf244.cf_gK3P
#print axioms Found.Owf244.cf_GkFP
#print axioms Found.Owf244.cf_phiFP
#print axioms Found.Owf244.hyb_law_famP
