/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 234. found/Owf234 -- laws with a bounded parameter in the advice (T332L, the general
  generator, P5c 7).

  For a map Phi computed on QPhi, D' reads enc u (encPQu n [] [] (enc P a)) and acts as D on
  enc (Phi (enc u (enc P []))) a, when |u|, |P| <= pe c n: TrS (Owf143) cuts the advice a, the
  CompF map aOut builds enc (tk (pe b n + 1) (enc (Phi ..) a')) 1^n, CompN runs D (pre_acc), and
  D reads only the first pe b n + 1 bits (acc_local).  Every law of the counting model whose
  right side is "D on (advice, computed string)" is an instance (law_adv).
    * zA, QA, aOut, v_aout, cf_aOut;
    * law_adv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf232

namespace Found.Owf234

open Found.Pnp3 (PE pe pe_mono pe_comp)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf4 (resRM)
open Found.Owf125 (frun app_nil')
open Found.Owf139 (frun_le preB pre_acc)
open Found.Owf141 (tk acc_local)
open Found.Owf143 (TrS rU rU_pe trB_mono trs_res encPQu)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_pair IsE cf_fst cf_drop IsSp cf_split)
open Found.Owf220 (IsU cf_poly)
open Found.Owf221 (splitF)
open Found.Owf222 (IsP cf_cons)
open Found.Owf227 (consF splitF_val consF_val)
open Found.Owf232 (tk_enc tk_tail)

def zA (u P t : List Bool) (n : Nat) : List Bool := enc (enc u (enc P t)) (tr n)

def QA (QP : List Bool -> Prop) (z : List Bool) : Prop :=
  Exists fun u => Exists fun P => Exists fun t => Exists fun n => z = zA u P t n /\ QP (enc u (enc P []))

def aT (z : List Bool) : List Bool := fE z
def aN (z : List Bool) : List Bool := sE z
def aU (z : List Bool) : List Bool := fE (aT z)
def aR (z : List Bool) : List Bool := sE (aT z)
def aP (z : List Bool) : List Bool := fE (aR z)
def aTt (z : List Bool) : List Bool := sE (aR z)
def aIn (z : List Bool) : List Bool := enc (aU z) (enc (aP z) [])
def aY (Phi : List Bool -> List Bool) (z : List Bool) : List Bool := Phi (aIn z)
def aW (Phi : List Bool -> List Bool) (z : List Bool) : List Bool := consF (enc (aY Phi z) (enc (aTt z) []))
def aK (B : PE) (z : List Bool) : List Bool := tr (pe B (aN z).length)
def aO (Phi : List Bool -> List Bool) (B : PE) (z : List Bool) : List Bool :=
  fE (splitF (enc (aK B z) (enc (aW Phi z) [])))
def aOut (Phi : List Bool -> List Bool) (B : PE) (z : List Bool) : List Bool :=
  consF (enc (aO Phi B z) (enc (aN z) []))

section
variable (u P t : List Bool) (n : Nat)

theorem wT : aT (zA u P t n) = enc u (enc P t) := fE_enc _ _
theorem wN : aN (zA u P t n) = tr n := sE_enc _ _
theorem wR : aR (zA u P t n) = enc P t := by
  show sE (aT (zA u P t n)) = _
  rw [wT, sE_enc]
theorem wIn : aIn (zA u P t n) = enc u (enc P []) := by
  show enc (fE (aT (zA u P t n))) (enc (fE (aR (zA u P t n))) []) = _
  rw [wT, fE_enc, wR, fE_enc]

theorem v_aout (Phi : List Bool -> List Bool) (B : PE) :
    aOut Phi B (zA u P t n) = enc (Found.Owf37.tk (pe B n) (enc (Phi (enc u (enc P []))) t)) (tr n) := by
  have eW : aW Phi (zA u P t n) = enc (Phi (enc u (enc P []))) t := by
    show consF (enc (Phi (aIn (zA u P t n))) (enc (sE (aR (zA u P t n))) [])) = _
    rw [wIn, wR, sE_enc, consF_val]
  have eK : aK B (zA u P t n) = tr (pe B n) := by
    show tr (pe B (aN (zA u P t n)).length) = _
    rw [wN, tr_len]
  show consF (enc (fE (splitF (enc (aK B (zA u P t n)) (enc (aW Phi (zA u P t n)) [])))) (enc (aN (zA u P t n)) [])) = _
  rw [eK, eW, splitF_val, fE_enc, wN, consF_val]

end

theorem cf_aOut (QP : List Bool -> Prop) (Phi : List Bool -> List Bool) (hP : CompF QP Phi) (B : PE) :
    CompF (QA QP) (aOut Phi B) := by
  have fstC : forall (a : List Bool -> List Bool), CompF (QA QP) a -> (forall z, QA QP z -> IsE (a z)) ->
      CompF (QA QP) (fun z => fE (a z)) := fun a ca h => cf_comp (QA QP) IsE a fE ca cf_fst h
  have sndC : forall (a : List Bool -> List Bool), CompF (QA QP) a -> (forall z, QA QP z -> IsE (a z)) ->
      CompF (QA QP) (fun z => sE (a z)) := fun a ca h => cf_comp (QA QP) IsE a sE ca cf_drop h
  have cZ : CompF (QA QP) (fun z => z) := Found.Owf219.cf_id (QA QP)
  have cT : CompF (QA QP) aT := fstC (fun z => z) cZ (fun z h => by
    have ⟨u, P, t, n, hz, _⟩ := h
    rw [hz]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cN : CompF (QA QP) aN := sndC (fun z => z) cZ (fun z h => by
    have ⟨u, P, t, n, hz, _⟩ := h
    rw [hz]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cU : CompF (QA QP) aU := fstC aT cT (fun z h => by
    have ⟨u, P, t, n, hz, _⟩ := h
    rw [hz, wT]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cR : CompF (QA QP) aR := sndC aT cT (fun z h => by
    have ⟨u, P, t, n, hz, _⟩ := h
    rw [hz, wT]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cP : CompF (QA QP) aP := fstC aR cR (fun z h => by
    have ⟨u, P, t, n, hz, _⟩ := h
    rw [hz, wR]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cTt : CompF (QA QP) aTt := sndC aR cR (fun z h => by
    have ⟨u, P, t, n, hz, _⟩ := h
    rw [hz, wR]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cIn : CompF (QA QP) aIn := cf_pair (QA QP) aU aP cU cP
  have cY : CompF (QA QP) (aY Phi) := cf_comp (QA QP) QP aIn Phi cIn hP (fun z h => by
    have ⟨u, P, t, n, hz, hq⟩ := h
    rw [hz, wIn]
    exact hq)
  have cW : CompF (QA QP) (aW Phi) := cf_comp (QA QP) IsP _ consF (cf_pair (QA QP) (aY Phi) aTt cY cTt) cf_cons
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have cK : CompF (QA QP) (aK B) := cf_comp (QA QP) IsU aN (fun w => tr (pe B w.length)) cN (cf_poly B) (fun z h => by
    have ⟨u, P, t, n, hz, _⟩ := h
    rw [hz, wN]
    exact Exists.intro _ rfl)
  have cSp : CompF (QA QP) (fun z => splitF (enc (aK B z) (enc (aW Phi z) []))) :=
    cf_comp (QA QP) IsSp _ splitF (cf_pair (QA QP) (aK B) (aW Phi) cK cW) cf_split
      (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have cO : CompF (QA QP) (aO Phi B) := fstC _ cSp (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  exact cf_comp (QA QP) IsP _ consF (cf_pair (QA QP) (aO Phi B) aN cO cN) cf_cons
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))

theorem law_adv (QP : List Bool -> Prop) (Phi : List Bool -> List Bool) (hP : CompF QP Phi) (c : PE)
    (D : RMN.Prog) (b : PE) :
    Exists fun D' : RMN.Prog => Exists fun b' : PE =>
      forall n u P a, QP (enc u (enc P [])) -> u.length <= pe c n -> P.length <= pe c n ->
        Found.Owf3.acc RMN D' (pe b' n) (enc u (encPQu n [] [] (enc P a))) =
          Found.Owf3.acc RMN D (pe b n) (enc (Phi (enc u (enc P []))) a) := by
  have ⟨Fs, cf, hF⟩ := cf_aOut QP Phi hP (.add b (.c 1))
  let b0 : PE := .add (.add (.mul (.c 4) c) b) (.c 6)
  let Bd : PE := .add (.add (.mul (.c 2) b0) .x) (.c 4)
  let rP : PE := .add (rU c b0) (Found.Pnp3.comp cf Bd)
  refine Exists.intro (TrS b0, Fs ++ [Found.Owf132.CompN (D.1 :: D.2) b])
    (Exists.intro (preB rP (.add b (.c 1)) b (D.1 :: D.2).length) ?_)
  intro n u P a hq hu hp
  have hK : (u.length + u.length + 2) + ((P.length + P.length + 2) + (pe b n + 1)) <= pe b0 n + 1 := by
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hu hu) 2)
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hp hp) 2) _)) ?_
    show pe c n + pe c n + 2 + (pe c n + pe c n + 2 + (pe b n + 1)) <= 4 * pe c n + pe b n + 6 + 1
    refine Nat.le.intro (k := 2) ?_
    generalize pe c n = C
    generalize pe b n = Q
    lib_nat
  have ⟨d, hd⟩ := Found.Owf10.exists_add _ _ hK
  have eK : pe b0 n + 1 = (u.length + u.length + 2) + ((P.length + P.length + 2) + (pe b n + 1 + d)) := by
    rw [<- hd]
    generalize u.length = U
    generalize P.length = R
    generalize pe b n = Q
    lib_nat
  have eT : tk (pe b0 n + 1) (enc u (enc P a)) = enc u (enc P (tk (pe b n + 1 + d) a)) := by
    rw [eK, tk_enc u _ u.length _ rfl, tk_enc P _ P.length _ rfl]
  let rho : List Bool -> List Bool := fun _ =>
    Found.Owf37.tk (pe (.add b (.c 1)) n) (enc (Phi (enc u (enc P []))) (tk (pe b n + 1 + d) a))
  have hlen : (enc (tk (pe b0 n + 1) (enc u (enc P a))) (tr n)).length <= pe Bd n := by
    rw [Found.Owf140.enc_len, tr_len]
    have a1 := Found.Owf143.tk_len (pe b0 n + 1) (enc u (enc P a))
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add a1 a1) 2) n) (Nat.le_of_eq ?_)
    show pe b0 n + 1 + (pe b0 n + 1) + 2 + n = 2 * pe b0 n + n + 4
    generalize pe b0 n = Q
    lib_nat
  rw [eT] at hlen
  have hR : forall n' z, (n' = n /\ z = enc u (encPQu n [] [] (enc P a))) ->
      frun (TrS b0 :: Fs) (pe rP n') z = some (enc (rho z) (tr n')) := by
    intro n' z e
    have e1 := e.1
    have e2 := e.2
    rw [e1, e2]
    have ht : Found.Owf143.trB u.length n (pe b0 n + 1) (Found.Pnp36.ecost b0 n) <= pe rP n := by
      have a1 : Found.Owf143.trB u.length n (pe b0 n + 1) (Found.Pnp36.ecost b0 n) <= pe (rU c b0) n := by
        rw [rU_pe]
        exact trB_mono _ _ _ _ _ hu
      exact Nat.le_trans a1 (Nat.le_add_right _ _)
    have hres := trs_res b0 n [] [] (enc P a) u (pe rP n) ht
    show Found.Owf124.pick (resRM (TrS b0) (pe rP n) (enc u (enc (tr n) (enc [] (enc [] (enc P a))))))
      (frun Fs (pe rP n)) none = _
    rw [hres]
    show frun Fs (pe rP n) (enc (tk (pe b0 n + 1) (enc ([] ++ (u ++ [])) (enc P a))) (tr n)) = _
    rw [app_nil']
    show frun Fs (pe rP n) (enc (tk (pe b0 n + 1) (enc u (enc P a))) (tr n)) = _
    rw [eT]
    have hf := hF (zA u P (tk (pe b n + 1 + d) a) n) (aOut Phi (.add b (.c 1)) (zA u P (tk (pe b n + 1 + d) a) n))
      (And.intro (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro rfl hq))))) rfl)
    rw [v_aout] at hf
    refine frun_le Fs _ _ _ _ hf ?_
    show pe cf (zA u P (tk (pe b n + 1 + d) a) n).length <= pe (rU c b0) n + pe (Found.Pnp3.comp cf Bd) n
    rw [pe_comp]
    exact Nat.le_trans (pe_mono _ _ hlen cf) (Nat.le_add_left _ _)
  have hl : forall n' z, (n' = n /\ z = enc u (encPQu n [] [] (enc P a))) -> (rho z).length <= pe (.add b (.c 1)) n' := by
    intro n' z e
    rw [e.1]
    show (Found.Owf37.tk (pe b n + 1) (enc (Phi (enc u (enc P []))) (tk (pe b n + 1 + d) a))).length <= pe b n + 1
    rw [<- Found.Owf158.tk_eq]
    exact Found.Owf143.tk_len _ _
  have h1 := pre_acc (TrS b0 :: Fs) rP (.add b (.c 1)) rho (fun n' z => n' = n /\ z = enc u (encPQu n [] [] (enc P a)))
    hR hl (D.1 :: D.2) b n (enc u (encPQu n [] [] (enc P a))) (And.intro rfl rfl)
  refine h1.trans ?_
  refine acc_local (D.1 :: D.2) (pe b n) _ _ ?_
  show tk (pe b n + 1) (Found.Owf37.tk (pe b n + 1) (enc (Phi (enc u (enc P []))) (tk (pe b n + 1 + d) a))) =
    tk (pe b n + 1) (enc (Phi (enc u (enc P []))) a)
  rw [<- Found.Owf158.tk_eq, Found.Owf143.tk_tk]
  exact tk_tail _ a _ _ (Nat.le_add_right _ _)

end Found.Owf234

#print axioms Found.Owf234.wT
#print axioms Found.Owf234.wN
#print axioms Found.Owf234.wR
#print axioms Found.Owf234.wIn
#print axioms Found.Owf234.v_aout
#print axioms Found.Owf234.cf_aOut
#print axioms Found.Owf234.law_adv
