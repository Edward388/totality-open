/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 302. found/Owf302 -- one step of the length split, computed (T332L, Liu--Pass
  backward, 11).

  The state sst B N P = enc (1^B) (enc (1^N) (enc (1^P) [])) carries the binary-length part B,
  the description part N and P = 2^B.  One step adds a bit to N when N + 2 <= P and otherwise
  adds a bit to B and doubles P (Owf300.spl):
    * dp_tr_add, dp_tr_le, le_of_ltB_false: unary drops and the order;
    * cS: the indicator tk 1 (dp (N + 1) (1^P)), cS_lt, cS_ge: its two values;
    * sstep, cf_sstep: the step is computed on states (Owf274/275 combinators);
    * sstep_lt, sstep_ge: its values;
    * it_spl: m steps from sst 0 0 1 give sst B N (2^B) with (B, N) = spl m.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf301

namespace Found.Owf302

open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf195 (tr_app)
open Found.Owf215 (iterL)
open Found.Owf219 (fE sE fE_enc sE_enc CompF)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2 cf_one cf_mul2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf292 (ltB)
open Found.Owf296 (le_of_ltB)
open Found.Owf300 (spl)

/-! ## Unary facts -/

theorem dp_tr_add : forall (a r : Nat), dp a (tr (r + a)) = tr r
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | a + 1, r => dp_tr_add a r

theorem dp_tr_le : forall (a b : Nat), b <= a -> dp a (tr b) = []
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, b + 1, h => by
    have h' : b + 1 <= 0 := h
    cases h'
  | a + 1, b + 1, h => dp_tr_le a b (Nat.le_of_succ_le_succ h)

theorem le_of_ltB_false : forall k m : Nat, ltB k m = false -> m <= k
  | _, 0, _ => Nat.zero_le _
  | 0, _ + 1, h => Bool.noConfusion (h : true = false)
  | k + 1, m + 1, h => Nat.succ_le_succ (le_of_ltB_false k m h)

/-! ## States -/

def sst (B N P : Nat) : List Bool := enc (tr B) (enc (tr N) (enc (tr P) []))

def IsS (z : List Bool) : Prop := Exists fun B => Exists fun N => Exists fun P => z = sst B N P

theorem p0_s (B N P : Nat) : pk 0 (sst B N P) = tr B := by
  show fE (sst B N P) = _
  unfold sst
  rw [fE_enc]

theorem p1_s (B N P : Nat) : pk 1 (sst B N P) = tr N := by
  show fE (sE (sst B N P)) = _
  unfold sst
  rw [sE_enc, fE_enc]

theorem p2_s (B N P : Nat) : pk 2 (sst B N P) = tr P := by
  show fE (sE (sE (sst B N P))) = _
  unfold sst
  rw [sE_enc, sE_enc, fE_enc]

theorem tupS (z : List Bool) (h : IsS z) : IsTupF 3 z := by
  have ⟨B, N, P, hz⟩ := h
  rw [hz]
  exact Found.Owf276.tup_enc 2 _ _ (Found.Owf276.tup_enc 1 _ _ (Found.Owf276.tup_enc 0 _ _ True.intro))

theorem cf_pkS (k d : Nat) (hkd : (k + 1) + d = 3) : CompF IsS (pk k) :=
  Found.Owf219.cf_mono (IsTupF (k + 1)) IsS (pk k) (cf_proj k) (fun z h => by
    have h3 := tupS z h
    rw [<- hkd] at h3
    exact Found.Owf227.tup_down d (k + 1) z h3)

/-! ## The step -/

theorem dp0 : forall l : List Bool, dp 0 l = l
  | [] => rfl
  | _ :: _ => rfl

def cS (z : List Bool) : List Bool := tk 1 (dp ((pk 1 z).length + 1) (pk 2 z))

theorem cS_lt (B N P : Nat) (h : ltB (N + 1) P = true) : cS (sst B N P) = tr 1 := by
  unfold cS
  rw [p1_s, p2_s, tr_len]
  have ⟨r, hr⟩ := Found.Owf10.exists_add _ _ (le_of_ltB _ _ h)
  have e : P = (r + 1) + (N + 1) := by
    rw [<- hr]
    lib_nat
  rw [e, dp_tr_add]
  show true :: tk 0 (tr r) = tr 1
  rw [Found.Owf282.tk0]
  try rfl

theorem cS_ge (B N P : Nat) (h : ltB (N + 1) P = false) : cS (sst B N P) = [] := by
  unfold cS
  rw [p1_s, p2_s, tr_len, dp_tr_le _ _ (le_of_ltB_false _ _ h)]
  try rfl

theorem cS_tr (z : List Bool) (h : IsS z) : cS z = tr (cS z).length := by
  have ⟨B, N, P, hz⟩ := h
  rw [hz]
  cases hl : ltB (N + 1) P with
  | true => exact (cS_lt B N P hl).trans (congrArg (fun l => tr (List.length l)) (cS_lt B N P hl)).symm
  | false => exact (cS_ge B N P hl).trans (congrArg (fun l => tr (List.length l)) (cS_ge B N P hl)).symm

def sstep (z : List Bool) : List Bool :=
  enc (pk 0 z ++ dp (cS z).length (tr 1))
    (enc (pk 1 z ++ cS z) (enc (pk 2 z ++ dp ((cS z).length * (pk 2 z).length) (pk 2 z)) []))

set_option maxHeartbeats 0 in
theorem cf_sstep : CompF IsS sstep := by
  have c0 := cf_pkS 0 2 rfl
  have c1 := cf_pkS 1 1 rfl
  have c2 := cf_pkS 2 0 rfl
  have hN : forall z, IsS z -> pk 1 z ++ tr 1 = tr ((pk 1 z).length + 1) := by
    intro z hz
    have ⟨B, N, P, e⟩ := hz
    rw [e, p1_s, tr_app, tr_len]
  have hP : forall z, IsS z -> pk 2 z = tr (pk 2 z).length := by
    intro z hz
    have ⟨B, N, P, e⟩ := hz
    rw [e, p2_s, tr_len]
  have cN1 := cf_app2 IsS (pk 1) (fun _ => tr 1) c1 (cf_one IsS)
  have cD := cf_dp2 IsS (fun z => pk 1 z ++ tr 1) (pk 2) cN1 c2 (fun z => (pk 1 z).length + 1) hN
  have cC : CompF IsS cS := cf_tk2 IsS (fun _ => tr 1) _ (cf_one IsS) cD (fun _ => 1) (fun _ _ => rfl)
  have cB' := cf_app2 IsS (pk 0) _ c0 (cf_dp2 IsS cS (fun _ => tr 1) cC (cf_one IsS) (fun z => (cS z).length) cS_tr)
  have cN' := cf_app2 IsS (pk 1) cS c1 cC
  have cM := cf_mul2 IsS (pk 2) cS c2 cC (fun z => (pk 2 z).length) (fun z => (cS z).length) hP cS_tr
  have cP' := cf_app2 IsS (pk 2) _ c2
    (cf_dp2 IsS _ (pk 2) cM c2 (fun z => (cS z).length * (pk 2 z).length) (fun _ _ => rfl))
  exact cf_cons2 IsS _ _ cB' (cf_cons2 IsS _ _ cN' (cf_cons2 IsS _ _ cP' (Found.Owf222.cf_nil IsS)))

theorem sstep_lt (B N P : Nat) (h : ltB (N + 1) P = true) : sstep (sst B N P) = sst B (N + 1) P := by
  unfold sstep
  rw [cS_lt B N P h, p0_s, p1_s, p2_s, tr_len, tr_len, tr_app, Found.Pnp115.one_mul', dp_tr_le P P (Nat.le_refl P),
    Found.Owf125.app_nil']
  show enc (tr B ++ []) _ = _
  rw [Found.Owf125.app_nil']
  try rfl

theorem sstep_ge (B N P : Nat) (h : ltB (N + 1) P = false) : sstep (sst B N P) = sst (B + 1) N (P + P) := by
  unfold sstep
  rw [cS_ge B N P h, p0_s, p1_s, p2_s, tr_len, Found.Owf125.app_nil']
  show enc (tr B ++ tr 1) (enc (tr N) (enc (tr P ++ dp (0 * P) (tr P)) [])) = _
  rw [Found.Pnp97.zero_mul', tr_app, dp0]
  show enc (tr (B + 1)) (enc (tr N) (enc (tr P ++ tr P) [])) = _
  rw [tr_app]
  try rfl

theorem it_spl : forall m, iterL sstep m (sst 0 0 1) = sst (spl m).1 (spl m).2 (pow2 (spl m).1) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Found.Owf272.iterL_snoc, ih]
    cases hc : ltB ((spl m).2 + 1) (pow2 (spl m).1) with
    | true =>
      rw [sstep_lt _ _ _ hc]
      have e : spl (m + 1) = ((spl m).1, (spl m).2 + 1) := by
        show (match ltB ((spl m).2 + 1) (pow2 (spl m).1) with
          | true => ((spl m).1, (spl m).2 + 1) | false => ((spl m).1 + 1, (spl m).2)) = _
        rw [hc]
      rw [e]
      try rfl
    | false =>
      rw [sstep_ge _ _ _ hc]
      have e : spl (m + 1) = ((spl m).1 + 1, (spl m).2) := by
        show (match ltB ((spl m).2 + 1) (pow2 (spl m).1) with
          | true => ((spl m).1, (spl m).2 + 1) | false => ((spl m).1 + 1, (spl m).2)) = _
        rw [hc]
      rw [e]
      try rfl

end Found.Owf302

#print axioms Found.Owf302.dp_tr_add
#print axioms Found.Owf302.dp_tr_le
#print axioms Found.Owf302.le_of_ltB_false
#print axioms Found.Owf302.p0_s
#print axioms Found.Owf302.p1_s
#print axioms Found.Owf302.p2_s
#print axioms Found.Owf302.tupS
#print axioms Found.Owf302.cf_pkS
#print axioms Found.Owf302.dp0
#print axioms Found.Owf302.cS_lt
#print axioms Found.Owf302.cS_ge
#print axioms Found.Owf302.cS_tr
#print axioms Found.Owf302.cf_sstep
#print axioms Found.Owf302.sstep_lt
#print axioms Found.Owf302.sstep_ge
#print axioms Found.Owf302.it_spl
