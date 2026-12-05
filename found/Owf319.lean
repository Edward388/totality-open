/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 319. found/Owf319 -- the padding law holds in RMN (T332L, weak to strong, 2).

  PadInvLaw c: for every program A with budget b there is A0 with budget e0 such that, for
  |y| <= pe c n, A0 on enc y (encPQu n [] [] adv) answers as A at budget pe b n on
  enc (padTo (2 pe c n + 2) (enc y [])) adv.  As in Owf232.hyb_law_n: the first stage TrS cuts
  the input to enc (tk K (enc y adv)) 1^n, a CompF map (cf_pOut) builds
  enc (tk (pe b n + 1) (enc (padTo L (enc y [])) adv')) 1^n, CompN runs A (Owf139.pre_clock),
  and A at budget pe b n reads only the first pe b n + 1 bits (Owf141.frun_local).
    * padTo_tk: padTo L l = tk L (l ++ zs K) when |l| <= L <= |l| + K;
    * zP, QP, the map pOut and its value v_out, cf_pOut;
    * pad_inv_law: PadInvLaw c holds in RMN for every c.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf318

namespace Found.Owf319

open Found.Pnp3 (PE pe pe_mono pe_comp)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Owf4 (resRM)
open Found.Owf20 (zs)
open Found.Owf81 (padTo)
open Found.Owf125 (frun app_nil')
open Found.Owf139 (frun_le preB pre_clock)
open Found.Owf141 (tk frun_local)
open Found.Owf143 (TrS rU rU_pe trB_mono trs_res encPQu)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp IsE cf_fst cf_drop)
open Found.Owf220 (IsU cf_poly)
open Found.Owf232 (tk_enc tk_tail)
open Found.Owf274 (cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2)

theorem padTo_tk : forall (L : Nat) (l : List Bool) (K : Nat), l.length <= L -> L <= l.length + K ->
    padTo L l = Found.Owf37.tk L (l ++ zs K)
  | 0, [], 0, _, _ => rfl
  | 0, [], _ + 1, _, _ => rfl
  | 0, _ :: _, _, h, _ => by cases h
  | _ + 1, [], 0, _, h2 => by cases h2
  | L + 1, [], K + 1, _, h2 =>
    congrArg (List.cons false) (padTo_tk L [] K (Nat.zero_le L) (Nat.le_of_succ_le_succ h2))
  | L + 1, b :: l, K, h1, h2 => by
    have h2' : L <= l.length + K := by
      have h3 : L + 1 <= l.length + 1 + K := h2
      rw [Found.Owf255.add_succ_r] at h3
      exact Nat.le_of_succ_le_succ h3
    exact congrArg (List.cons b) (padTo_tk L l K (Nat.le_of_succ_le_succ h1) h2')

/-! ## The map -/

def zP (y t : List Bool) (n : Nat) : List Bool := enc (enc y t) (tr n)

def QP (z : List Bool) : Prop := Exists fun y => Exists fun t => Exists fun n => z = zP y t n

def pT (z : List Bool) : List Bool := fE z
def pN (z : List Bool) : List Bool := sE z
def pY (z : List Bool) : List Bool := fE (pT z)
def pTt (z : List Bool) : List Bool := sE (pT z)
def pL (C : PE) (z : List Bool) : List Bool := tr (pe C (pN z).length)
def pE (z : List Bool) : List Bool := enc (pY z) []
def pZ (C : PE) (z : List Bool) : List Bool := pE z ++ zs (pL C z).length
def pP (C : PE) (z : List Bool) : List Bool := Found.Owf37.tk (pL C z).length (pZ C z)
def pW (C : PE) (z : List Bool) : List Bool := enc (pP C z) (pTt z)
def pK (B : PE) (z : List Bool) : List Bool := tr (pe B (pN z).length)
def pO (C B : PE) (z : List Bool) : List Bool := Found.Owf37.tk (pe B (pN z).length) (pW C z)
def pOut (C B : PE) (z : List Bool) : List Bool := enc (pO C B z) (pN z)

section
variable (y t : List Bool) (n : Nat)

theorem vT : pT (zP y t n) = enc y t := fE_enc _ _
theorem vN : pN (zP y t n) = tr n := sE_enc _ _
theorem vY : pY (zP y t n) = y := by
  show fE (pT (zP y t n)) = y
  rw [vT, fE_enc]
theorem vTt : pTt (zP y t n) = t := by
  show sE (pT (zP y t n)) = t
  rw [vT, sE_enc]

theorem v_out (C B : PE) :
    pOut C B (zP y t n) =
      enc (Found.Owf37.tk (pe B n) (enc (Found.Owf37.tk (pe C n) (enc y [] ++ zs (pe C n))) t)) (tr n) := by
  have eL : pL C (zP y t n) = tr (pe C n) := by
    show tr (pe C (pN (zP y t n)).length) = _
    rw [vN, tr_len]
  have eP : pP C (zP y t n) = Found.Owf37.tk (pe C n) (enc y [] ++ zs (pe C n)) := by
    show Found.Owf37.tk (pL C (zP y t n)).length (enc (pY (zP y t n)) [] ++ zs (pL C (zP y t n)).length) = _
    rw [eL, vY, tr_len]
  have eW : pW C (zP y t n) = enc (Found.Owf37.tk (pe C n) (enc y [] ++ zs (pe C n))) t := by
    show enc (pP C (zP y t n)) (pTt (zP y t n)) = _
    rw [eP, vTt]
  show enc (Found.Owf37.tk (pe B (pN (zP y t n)).length) (pW C (zP y t n))) (pN (zP y t n)) = _
  rw [eW, vN, tr_len]

end

theorem cf_pOut (C B : PE) : CompF QP (pOut C B) := by
  have fstC : forall (a : List Bool -> List Bool), CompF QP a -> (forall z, QP z -> IsE (a z)) ->
      CompF QP (fun z => fE (a z)) := fun a ca h => cf_comp QP IsE a fE ca cf_fst h
  have sndC : forall (a : List Bool -> List Bool), CompF QP a -> (forall z, QP z -> IsE (a z)) ->
      CompF QP (fun z => sE (a z)) := fun a ca h => cf_comp QP IsE a sE ca cf_drop h
  have cZ : CompF QP (fun z => z) := Found.Owf219.cf_id QP
  have cT : CompF QP pT := fstC (fun z => z) cZ (fun z h => by
    have ⟨y, t, n, hz⟩ := h
    rw [hz]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cN : CompF QP pN := sndC (fun z => z) cZ (fun z h => by
    have ⟨y, t, n, hz⟩ := h
    rw [hz]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cY : CompF QP pY := fstC pT cT (fun z h => by
    have ⟨y, t, n, hz⟩ := h
    rw [hz, vT]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cTt : CompF QP pTt := sndC pT cT (fun z h => by
    have ⟨y, t, n, hz⟩ := h
    rw [hz, vT]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cL : CompF QP (pL C) := cf_comp QP IsU pN (fun w => tr (pe C w.length)) cN (cf_poly C) (fun z h => by
    have ⟨y, t, n, hz⟩ := h
    rw [hz, vN]
    exact Exists.intro _ rfl)
  have cE : CompF QP pE := cf_cons2 QP pY (fun _ => []) cY (Found.Owf222.cf_nil QP)
  have cZs : CompF QP (fun z => zs (pL C z).length) :=
    cf_comp QP IsU (pL C) (fun w => zs w.length) cL Found.Owf280.cf_zsU (fun z _ => Exists.intro _ rfl)
  have cZ2 : CompF QP (pZ C) := cf_app2 QP pE _ cE cZs
  have cP : CompF QP (pP C) := cf_tk2 QP (pL C) (pZ C) cL cZ2 (fun z => (pL C z).length) (fun z _ => by
    show tr (pe C (pN z).length) = tr (tr (pe C (pN z).length)).length
    rw [tr_len])
  have cW : CompF QP (pW C) := cf_cons2 QP (pP C) pTt cP cTt
  have cK : CompF QP (pK B) := cf_comp QP IsU pN (fun w => tr (pe B w.length)) cN (cf_poly B) (fun z h => by
    have ⟨y, t, n, hz⟩ := h
    rw [hz, vN]
    exact Exists.intro _ rfl)
  have cO : CompF QP (pO C B) := cf_tk2 QP (pK B) (pW C) cK cW (fun z => pe B (pN z).length) (fun _ _ => rfl)
  exact cf_cons2 QP (pO C B) pN cO cN

/-! ## The law -/

def PadInvLaw (c : PE) : Prop :=
  forall (A : RMN.Prog) (b : PE), Exists fun A0 : RMN.Prog => Exists fun e0 : PE =>
    forall (n : Nat) (y adv : List Bool), y.length <= pe c n ->
      RMN.run A0 (pe e0 n) (enc y (encPQu n [] [] adv)) =
        RMN.run A (pe b n) (enc (padTo (pe c n + pe c n + 2) (enc y [])) adv)

def cc2 (c : PE) : PE := .add (.add c c) (.c 2)
def bb0 (c b : PE) : PE := .add (.add (.add c c) b) (.c 3)
def bBd (c b : PE) : PE := .add (.add (.mul (.c 2) (bb0 c b)) .x) (.c 4)

theorem pad_inv_law (c : PE) : PadInvLaw c := by
  intro A b
  have ⟨Fs, cf, hF⟩ := cf_pOut (cc2 c) (.add b (.c 1))
  refine Exists.intro (TrS (bb0 c b), Fs ++ [Found.Owf132.CompN (A.1 :: A.2) b])
    (Exists.intro (preB (.add (rU c (bb0 c b)) (Found.Pnp3.comp cf (bBd c b))) (.add b (.c 1)) b (A.1 :: A.2).length) ?_)
  intro n y adv hy
  have hK : (y.length + y.length + 2) + (pe b n + 1) <= pe (bb0 c b) n + 1 := by
    show _ <= pe c n + pe c n + pe b n + 3 + 1
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hy hy) 2) (pe b n + 1))
      (Nat.le_succ_of_le (Nat.le_of_eq ?_))
    generalize pe c n = C
    generalize pe b n = P
    lib_nat
  have ⟨d, hdd⟩ := Found.Owf10.exists_add _ _ hK
  have eK : pe (bb0 c b) n + 1 = (y.length + y.length + 2) + (pe b n + 1 + d) := by
    rw [<- hdd]
    generalize y.length = Y
    generalize pe b n = P
    lib_nat
  have eT : tk (pe (bb0 c b) n + 1) (enc y adv) = enc y (tk (pe b n + 1 + d) adv) := by
    rw [eK, tk_enc y _ y.length _ rfl]
  let rho : List Bool -> List Bool := fun _ =>
    Found.Owf37.tk (pe (.add b (.c 1)) n)
      (enc (Found.Owf37.tk (pe (cc2 c) n) (enc y [] ++ zs (pe (cc2 c) n))) (tk (pe b n + 1 + d) adv))
  have hlen : (enc (tk (pe (bb0 c b) n + 1) (enc y adv)) (tr n)).length <= pe (bBd c b) n := by
    rw [Found.Owf140.enc_len, tr_len]
    have a1 := Found.Owf143.tk_len (pe (bb0 c b) n + 1) (enc y adv)
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add a1 a1) 2) n) (Nat.le_of_eq ?_)
    show pe (bb0 c b) n + 1 + (pe (bb0 c b) n + 1) + 2 + n = 2 * pe (bb0 c b) n + n + 4
    generalize pe (bb0 c b) n = P
    lib_nat
  rw [eT] at hlen
  have hR : forall n' z, (n' = n /\ z = enc y (encPQu n [] [] adv)) ->
      frun (TrS (bb0 c b) :: Fs) (pe (.add (rU c (bb0 c b)) (Found.Pnp3.comp cf (bBd c b))) n') z =
        some (enc (rho z) (tr n')) := by
    intro n' z e
    have e1 := e.1
    have e2 := e.2
    rw [e1, e2]
    have ht : Found.Owf143.trB y.length n (pe (bb0 c b) n + 1) (Found.Pnp36.ecost (bb0 c b) n) <=
        pe (.add (rU c (bb0 c b)) (Found.Pnp3.comp cf (bBd c b))) n := by
      have a1 : Found.Owf143.trB y.length n (pe (bb0 c b) n + 1) (Found.Pnp36.ecost (bb0 c b) n) <=
          pe (rU c (bb0 c b)) n := by
        rw [rU_pe]
        exact trB_mono _ _ _ _ _ hy
      exact Nat.le_trans a1 (Nat.le_add_right _ _)
    have hres := trs_res (bb0 c b) n [] [] adv y _ ht
    show Found.Owf124.pick (resRM (TrS (bb0 c b)) (pe (.add (rU c (bb0 c b)) (Found.Pnp3.comp cf (bBd c b))) n)
      (enc y (enc (tr n) (enc [] (enc [] adv)))))
      (frun Fs (pe (.add (rU c (bb0 c b)) (Found.Pnp3.comp cf (bBd c b))) n)) none = _
    rw [hres]
    show frun Fs (pe (.add (rU c (bb0 c b)) (Found.Pnp3.comp cf (bBd c b))) n)
      (enc (tk (pe (bb0 c b) n + 1) (enc ([] ++ (y ++ [])) adv)) (tr n)) = _
    rw [app_nil']
    show frun Fs (pe (.add (rU c (bb0 c b)) (Found.Pnp3.comp cf (bBd c b))) n)
      (enc (tk (pe (bb0 c b) n + 1) (enc y adv)) (tr n)) = _
    rw [eT]
    have hf := hF (zP y (tk (pe b n + 1 + d) adv) n) (pOut (cc2 c) (.add b (.c 1)) (zP y (tk (pe b n + 1 + d) adv) n))
      (And.intro (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))) rfl)
    rw [v_out] at hf
    refine frun_le Fs _ _ _ _ hf ?_
    show pe cf (zP y (tk (pe b n + 1 + d) adv) n).length <=
      pe (rU c (bb0 c b)) n + pe (Found.Pnp3.comp cf (bBd c b)) n
    rw [pe_comp]
    exact Nat.le_trans (pe_mono _ _ hlen cf) (Nat.le_add_left _ _)
  have hl : forall n' z, (n' = n /\ z = enc y (encPQu n [] [] adv)) -> (rho z).length <= pe (.add b (.c 1)) n' := by
    intro n' z e
    rw [e.1]
    show (Found.Owf37.tk (pe b n + 1)
      (enc (Found.Owf37.tk (pe (cc2 c) n) (enc y [] ++ zs (pe (cc2 c) n))) (tk (pe b n + 1 + d) adv))).length <=
        pe b n + 1
    rw [<- Found.Owf158.tk_eq]
    exact Found.Owf143.tk_len _ _
  have h1 := pre_clock (TrS (bb0 c b) :: Fs) (.add (rU c (bb0 c b)) (Found.Pnp3.comp cf (bBd c b))) (.add b (.c 1)) rho
    (fun n' z => n' = n /\ z = enc y (encPQu n [] [] adv)) hR hl
    (A.1 :: A.2) b n (enc y (encPQu n [] [] adv)) (And.intro rfl rfl)
  refine h1.trans ?_
  refine frun_local A.1 A.2 (pe b n) _ _ ?_
  have hE : (enc y []).length <= pe c n + pe c n + 2 := by
    rw [Found.Owf140.enc_len]
    exact Nat.add_le_add_right (Nat.add_le_add hy hy) 2
  have hPY : Found.Owf37.tk (pe (cc2 c) n) (enc y [] ++ zs (pe (cc2 c) n)) =
      padTo (pe c n + pe c n + 2) (enc y []) :=
    (padTo_tk (pe c n + pe c n + 2) (enc y []) (pe c n + pe c n + 2) hE (Nat.le_add_left _ _)).symm
  show tk (pe b n + 1) (Found.Owf37.tk (pe b n + 1)
      (enc (Found.Owf37.tk (pe (cc2 c) n) (enc y [] ++ zs (pe (cc2 c) n))) (tk (pe b n + 1 + d) adv))) =
    tk (pe b n + 1) (enc (padTo (pe c n + pe c n + 2) (enc y [])) adv)
  rw [hPY, <- Found.Owf158.tk_eq, Found.Owf143.tk_tk]
  exact tk_tail _ adv _ _ (Nat.le_add_right _ _)

end Found.Owf319

#print axioms Found.Owf319.padTo_tk
#print axioms Found.Owf319.vT
#print axioms Found.Owf319.vN
#print axioms Found.Owf319.vY
#print axioms Found.Owf319.vTt
#print axioms Found.Owf319.v_out
#print axioms Found.Owf319.cf_pOut
#print axioms Found.Owf319.pad_inv_law
