/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 264. found/Owf264 -- laws with a bounded parameter hold at every larger fuel
  (T332L, P5e padding).

  Owf234.law_adv with the fuel of D' any t >= pe b' n: the same D' and b', and the same proof with
  Owf263.pre_acc_ge in place of pre_acc.
    * law_adv_ge.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf263

namespace Found.Owf264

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
open Found.Owf234 (zA QA aOut v_aout cf_aOut)

theorem law_adv_ge (QP : List Bool -> Prop) (Phi : List Bool -> List Bool) (hP : CompF QP Phi) (c : PE)
    (D : RMN.Prog) (b : PE) :
    Exists fun D' : RMN.Prog => Exists fun b' : PE =>
      forall n u P a t, QP (enc u (enc P [])) -> u.length <= pe c n -> P.length <= pe c n -> pe b' n <= t ->
        Found.Owf3.acc RMN D' t (enc u (encPQu n [] [] (enc P a))) =
          Found.Owf3.acc RMN D (pe b n) (enc (Phi (enc u (enc P []))) a) := by
  have ⟨Fs, cf, hF⟩ := cf_aOut QP Phi hP (.add b (.c 1))
  let b0 : PE := .add (.add (.mul (.c 4) c) b) (.c 6)
  let Bd : PE := .add (.add (.mul (.c 2) b0) .x) (.c 4)
  let rP : PE := .add (rU c b0) (Found.Pnp3.comp cf Bd)
  refine Exists.intro (TrS b0, Fs ++ [Found.Owf132.CompN (D.1 :: D.2) b])
    (Exists.intro (preB rP (.add b (.c 1)) b (D.1 :: D.2).length) ?_)
  intro n u P a t hq hu hp htt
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
  have h1 := Found.Owf263.pre_acc_ge (TrS b0 :: Fs) rP (.add b (.c 1)) rho
    (fun n' z => n' = n /\ z = enc u (encPQu n [] [] (enc P a)))
    hR hl (D.1 :: D.2) b n (enc u (encPQu n [] [] (enc P a))) t (And.intro rfl rfl) htt
  refine h1.trans ?_
  refine acc_local (D.1 :: D.2) (pe b n) _ _ ?_
  show tk (pe b n + 1) (Found.Owf37.tk (pe b n + 1) (enc (Phi (enc u (enc P []))) (tk (pe b n + 1 + d) a))) =
    tk (pe b n + 1) (enc (Phi (enc u (enc P []))) a)
  rw [<- Found.Owf158.tk_eq, Found.Owf143.tk_tk]
  exact tk_tail _ a _ _ (Nat.le_add_right _ _)

end Found.Owf264

#print axioms Found.Owf264.law_adv_ge
