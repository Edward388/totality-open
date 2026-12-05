/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 308. found/Owf308 -- binary increment, computed (T332L, Liu--Pass backward, 17).

  The decider tries the descriptions lengths i = 0, 1, ... and must hand the inverter the B-bit
  little-endian q with val q = i, so it keeps q and increments it.  A stage counts the leading
  ones (the loop pops 1s and stops at the first 0 or at the end), and
  inc q = 0^c ++ tk |dp c q| (1 :: tl (dp c q)) with c the number of leading ones.
    * lead, frag_lead_run, LeadS, lead_res, cf_lead;
    * inc, inc_eq, inc_len, val_inc (val (inc q) = val q + 1 below 2^|q|), cf_inc;
    * binB, binB_len, binB_val: i increments from 0^B give the B-bit binary of i.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf307

namespace Found.Owf308

open Found.Pnp20
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf9 (tl)
open Found.Owf20 (zs)
open Found.Owf37 (tk dp)
open Found.Owf125 (res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf137 (inp_other)
open Found.Owf148 (mvR)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_id)
open Found.Owf222 (cf_len)
open Found.Owf274 (cf_app2 cf_one)
open Found.Owf275 (cf_tk2 cf_dp2 cf_tl2)
open Found.Owf295 (val)

def lead : List Bool -> Nat
  | [] => 0
  | false :: _ => 0
  | true :: l => lead l + 1

theorem lead_le : forall l : List Bool, lead l <= l.length
  | [] => Nat.le_refl 0
  | false :: _ => Nat.zero_le _
  | true :: l => Nat.succ_le_succ (lead_le l)

def leadP (r s : Nat) : List Ins := [.pop r 3 3 1, .push s true, .jmp 0]

theorem frag_lead_run (prog : List Ins) (o r s : Nat) (hf : Frag prog o (leadP r s)) (hrs : Nat.beq r s = false) :
    forall (l m : List Bool) (x : Nat -> List Bool), x r = l -> x s = m ->
    (run prog (3 * lead l + 1) (Cfg.mk o x)).pc = o + 3 /\
    (run prog (3 * lead l + 1) (Cfg.mk o x)).regs s = tr (lead l) ++ m /\
    (forall i, Nat.beq i r = false -> Nat.beq i s = false ->
      (run prog (3 * lead l + 1) (Cfg.mk o x)).regs i = x i) := by
  have hsr : Nat.beq s r = false :=
    Found.Pnp2.beq_false_of_ne s r (fun e => by rw [e, beq_refl'] at hrs; exact Bool.noConfusion hrs)
  have i0 : nthI prog o = some (.pop r (o + 3) (o + 3) (o + 1)) := hf 0 _ rfl
  have i1 : nthI prog (o + 1) = some (.push s true) := hf 1 _ rfl
  have i2 : nthI prog (o + 2) = some (.jmp (o + 0)) := hf 2 _ rfl
  intro l
  induction l with
  | nil =>
    intro m x hr hs
    have e1 : run prog (3 * lead [] + 1) (Cfg.mk o x) = Cfg.mk (o + 3) x := by
      show run prog 0 (exec (Cfg.mk o x) (nthI prog o)) = _
      rw [i0]
      show popTo (Cfg.mk o x) r (o + 3) (o + 3) (o + 1) (x r) = _
      rw [hr]; rfl
    rw [e1]
    exact And.intro rfl (And.intro hs (fun i _ _ => rfl))
  | cons b l ih =>
    intro m x hr hs
    cases b with
    | false =>
      have e1 : run prog (3 * lead (false :: l) + 1) (Cfg.mk o x) = Cfg.mk (o + 3) (upd x r l) := by
        show run prog 0 (exec (Cfg.mk o x) (nthI prog o)) = _
        rw [i0]
        show popTo (Cfg.mk o x) r (o + 3) (o + 3) (o + 1) (x r) = _
        rw [hr]; rfl
      rw [e1]
      refine And.intro rfl (And.intro ?_ (fun i hir _ => upd_other x r i l hir))
      show upd x r l s = m
      rw [upd_other x r s l hsr, hs]
    | true =>
      have e : run prog 3 (Cfg.mk o x) = Cfg.mk o (upd (upd x r l) s (true :: upd x r l s)) := by
        show run prog 2 (exec (Cfg.mk o x) (nthI prog o)) = _
        rw [i0]
        show run prog 2 (popTo (Cfg.mk o x) r (o + 3) (o + 3) (o + 1) (x r)) = _
        rw [hr]
        show run prog 1 (exec (Cfg.mk (o + 1) (upd x r l)) (nthI prog (o + 1))) = _
        rw [i1]
        show run prog 0 (exec (Cfg.mk (o + 1 + 1) (upd (upd x r l) s (true :: upd x r l s))) (nthI prog (o + 2))) = _
        rw [i2]; rfl
      have hlen : 3 * lead (true :: l) + 1 = 3 + (3 * lead l + 1) := by
        show 3 * (lead l + 1) + 1 = 3 + (3 * lead l + 1)
        rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm (3 * lead l) 3, Nat.add_assoc]
      have hx2r : upd (upd x r l) s (true :: upd x r l s) r = l := by
        rw [upd_other (upd x r l) s r _ hrs]; exact upd_same x r l
      have hx2s : upd (upd x r l) s (true :: upd x r l s) s = true :: m := by
        rw [upd_same, upd_other x r s l hsr, hs]
      have hrec := ih (true :: m) _ hx2r hx2s
      rw [hlen, run_add, e]
      refine And.intro hrec.1 (And.intro ?_ (fun i hir his => ?_))
      · rw [hrec.2.1]
        exact Found.Owf304.tr_snoc (lead l) m
      · rw [hrec.2.2 i hir his, upd_other (upd x r l) s i _ his]
        exact upd_other x r i l hir

def LeadS : List Ins := (leadP 13 1).map (shift 0) ++ (move 1 16).map (shift 3)

theorem lead_res (z : List Bool) (t : Nat) (ht : (3 * z.length + 1) + (3 * z.length + 1) <= t) :
    resRM LeadS t z = some (tr (lead z)) := by
  have h0 : Sub LeadS 0 LeadS := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have s1 : Sub LeadS 3 ((move 1 16).map (shift 3)) := sub_app_r _ _ _ _ h0
  let x0 := inpR z
  have m1 := frag_lead_run LeadS 0 13 1 (sub_frag _ _ _ s0) rfl z [] x0 (inpR_13 z) (inp_other z 1 rfl)
  have r1 : Runs LeadS (3 * lead z + 1) 0 x0 (0 + 3) (fun i => (run LeadS (3 * lead z + 1) (Cfg.mk 0 x0)).regs i) :=
    And.intro m1.1 (fun _ => rfl)
  have hl1 : (run LeadS (3 * lead z + 1) (Cfg.mk 0 x0)).regs 1 = tr (lead z) := by
    rw [m1.2.1]
    exact Found.Owf125.app_nil' _
  have h16 : (run LeadS (3 * lead z + 1) (Cfg.mk 0 x0)).regs 16 = [] :=
    (m1.2.2 16 rfl rfl).trans (inp_other z 16 rfl)
  have ⟨y2, hy2⟩ := mvR LeadS 3 1 16 (sub_frag _ _ _ s1) rfl (tr (lead z)) _ hl1 h16
  have all : Runs LeadS _ 0 x0 LeadS.length y2 := runs_seq LeadS _ _ _ _ _ x0 _ y2 r1 hy2.1
  have hb : 3 * lead z + 1 + (3 * (tr (lead z)).length + 1) <= t := by
    rw [Found.Owf147.tr_len]
    have a := Nat.add_le_add_right (Nat.mul_le_mul_left 3 (lead_le z)) 1
    exact Nat.le_trans (Nat.add_le_add a a) ht
  rw [res_of_runs LeadS _ t _ y2 all hb, hy2.2.1]
  exact congrArg some (Found.Owf137.revApp_tr (lead z))

theorem cf_lead (P : List Bool -> Prop) : CompF P (fun z => tr (lead z)) := by
  refine Found.Owf188.compR_mono _ _ (Found.Owf187.compR_stage LeadS (.add (.mul (.c 6) .x) (.c 2))
    (fun z y => y = tr (lead z)) ?_) (fun z y h => h.2)
  intro z y hzy t ht
  rw [hzy]
  refine lead_res z t (Nat.le_trans (Nat.le_of_eq ?_) ht)
  show (3 * z.length + 1) + (3 * z.length + 1) = 6 * z.length + 2
  generalize z.length = L
  lib_nat

/-! ## Increment -/

def inc : List Bool -> List Bool
  | [] => []
  | false :: r => true :: r
  | true :: r => false :: inc r

def incF (q : List Bool) : List Bool :=
  zs (lead q) ++ tk (dp (lead q) q).length (true :: tl (dp (lead q) q))

theorem inc_eq : forall q : List Bool, inc q = incF q
  | [] => rfl
  | false :: r => by
    show true :: r = tk (r.length + 1) (true :: r)
    exact (congrArg (List.cons true) (Found.Owf307.tk_self r)).symm
  | true :: r => by
    show false :: inc r = false :: incF r
    rw [inc_eq r]

theorem inc_len : forall q : List Bool, (inc q).length = q.length
  | [] => rfl
  | false :: _ => rfl
  | true :: r => congrArg (fun k => k + 1) (inc_len r)

theorem val_inc : forall q : List Bool, val q + 2 <= pow2 q.length -> val (inc q) = val q + 1
  | [], h => False.elim (Found.Owf293.not_succ_le 0 (Nat.le_of_succ_le_succ h))
  | false :: _, _ => rfl
  | true :: r, h => by
    have h' : val r + val r + 1 + 2 <= pow2 r.length + pow2 r.length := h
    have hr : val r + 2 <= pow2 r.length := by
      cases Found.Owf299.le_or_gt (val r + 2) (pow2 r.length) with
      | inl a => exact a
      | inr a =>
        have a2 : pow2 r.length <= val r + 1 := Nat.le_of_succ_le_succ a
        have a3 := Nat.add_le_add a2 a2
        have a4 := Nat.le_trans h' a3
        have e : val r + val r + 1 + 2 = (val r + 1 + (val r + 1)) + 1 := by
          generalize val r = V
          lib_nat
        rw [e] at a4
        exact False.elim (Found.Owf293.not_succ_le _ a4)
    show val (inc r) + val (inc r) = val r + val r + 1 + 1
    rw [val_inc r hr]
    generalize val r = V
    lib_nat

set_option maxHeartbeats 0 in
theorem cf_inc (P : List Bool -> Prop) : CompF P inc := by
  have cC : CompF P (fun q => tr (lead q)) := cf_lead P
  have cZ : CompF P (fun q => zs (lead q)) :=
    cf_comp P Found.Owf220.IsU _ (fun z => zs z.length) cC Found.Owf280.cf_zsU
      (fun q _ => Exists.intro _ rfl) |> fun c => cf_ext P _ _ c (fun q _ => by
        show zs (lead q) = zs (tr (lead q)).length
        rw [Found.Owf147.tr_len])
  have cD : CompF P (fun q => dp (lead q) q) := cf_dp2 P _ (fun q => q) cC (cf_id P) lead (fun _ _ => rfl)
  have cDl : CompF P (fun q => tr (dp (lead q) q).length) :=
    cf_comp P (fun _ => True) _ (fun y => tr y.length) cD (cf_len _) (fun _ _ => True.intro)
  have cT : CompF P (fun q => tr 1 ++ tl (dp (lead q) q)) := cf_app2 P _ _ (cf_one P) (cf_tl2 P _ cD)
  have cK : CompF P (fun q => tk (dp (lead q) q).length (tr 1 ++ tl (dp (lead q) q))) :=
    cf_tk2 P _ _ cDl cT _ (fun _ _ => rfl)
  have c := cf_app2 P _ _ cZ cK
  exact cf_ext P _ _ c (fun q _ => inc_eq q)

/-! ## The binary counter -/

def binB (B i : Nat) : List Bool := iterL inc i (zs B)

theorem zs_len : forall B : Nat, (zs B).length = B
  | 0 => rfl
  | B + 1 => congrArg (fun k => k + 1) (zs_len B)

theorem zs_val : forall B : Nat, val (zs B) = 0
  | 0 => rfl
  | B + 1 => by
    show val (zs B) + val (zs B) = 0
    rw [zs_val B]

theorem binB_len (B : Nat) : forall i, (binB B i).length = B
  | 0 => zs_len B
  | i + 1 => by
    unfold binB
    rw [Found.Owf272.iterL_snoc, inc_len]
    exact binB_len B i

theorem binB_val (B : Nat) : forall i, i + 1 <= pow2 B -> val (binB B i) = i
  | 0, _ => zs_val B
  | i + 1, h => by
    have ih := binB_val B i (Nat.le_of_succ_le h)
    unfold binB
    rw [Found.Owf272.iterL_snoc]
    have hl : val (iterL inc i (zs B)) + 2 <= pow2 (iterL inc i (zs B)).length := by
      have e1 : (iterL inc i (zs B)).length = B := binB_len B i
      have e2 : val (iterL inc i (zs B)) = i := ih
      rw [e1, e2]
      exact h
    rw [val_inc _ hl]
    exact congrArg (fun k => k + 1) ih

end Found.Owf308

#print axioms Found.Owf308.lead_le
#print axioms Found.Owf308.frag_lead_run
#print axioms Found.Owf308.lead_res
#print axioms Found.Owf308.cf_lead
#print axioms Found.Owf308.inc_eq
#print axioms Found.Owf308.inc_len
#print axioms Found.Owf308.val_inc
#print axioms Found.Owf308.cf_inc
#print axioms Found.Owf308.zs_len
#print axioms Found.Owf308.zs_val
#print axioms Found.Owf308.binB_len
#print axioms Found.Owf308.binB_val
