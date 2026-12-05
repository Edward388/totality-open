/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 129. found/Owf129 -- one clocked, relocated stage inside a larger program
  (T332L, the clock tool, 4).

  Toward clocking a staged program (Owf125 RMF) inside one register machine: stage j is
  relocated to registers from s on (Pnp67) and instrumented with a counter C < s (Owf126).
  Proved:
    * Sub, sub_app_l, sub_app_r, nthI_map, sub_frag: a list sits inside a program at an offset;
    * untouched: a run never changes a register above the largest one the program names;
    * res_some_pc, res_none_pc: the end of a stage in terms of its runs;
    * stage_some: if I ends on y after m steps with output z, the clocked relocated block reaches
      its exit within 2m + 1 steps, with z in register 16 + s, registers below s other than C
      unchanged, and registers from s + maxR I + 17 on empty;
    * stage_none: if I has not ended on y after m steps, the block reaches its loop.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf128

namespace Found.Owf129

open Found.Pnp20 (Ins Cfg upd selR nthI step exec popTo run run_eqv run_add upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp59 (inpR)
open Found.Pnp67 (relocI relocP Rel run_reloc)
open Found.Owf4 (resRM selOL)
open Found.Owf126 (onesC tg ckI regOk Agree)
open Found.Owf127 (blk nth_blk_ins nth_blk_end regI maxR le_maxR)
open Found.Owf128 (CkB fwdB fwd_loop)

/-! ## Sub-lists at an offset -/

def Sub (prog : List Ins) (o : Nat) (P : List Ins) : Prop :=
  forall i ins, nthI P i = some ins -> nthI prog (o + i) = some ins

theorem nthI_app_l : forall (P Q : List Ins) (i : Nat) (ins : Ins), nthI P i = some ins -> nthI (P ++ Q) i = some ins
  | [], _, _, _, h => by cases h
  | a :: P, Q, 0, ins, h => h
  | a :: P, Q, i + 1, ins, h => nthI_app_l P Q i ins h

theorem sub_app_l (prog : List Ins) (o : Nat) (P Q : List Ins) (h : Sub prog o (P ++ Q)) : Sub prog o P :=
  fun i ins hi => h i ins (nthI_app_l P Q i ins hi)

theorem sub_app_r (prog : List Ins) (o : Nat) (P Q : List Ins) (h : Sub prog o (P ++ Q)) : Sub prog (o + P.length) Q := by
  intro i ins hi
  have a := h (P.length + i) ins (by rw [Found.Owf127.nthI_app P Q i]; exact hi)
  have e : o + (P.length + i) = o + P.length + i := (Nat.add_assoc o P.length i).symm
  rw [e] at a
  exact a

def optF (f : Ins -> Ins) : Option Ins -> Option Ins
  | none => none
  | some i => some (f i)

theorem nthI_map (f : Ins -> Ins) : forall (P : List Ins) (i : Nat), nthI (P.map f) i = optF f (nthI P i)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: P, i + 1 => nthI_map f P i

theorem sub_frag (prog : List Ins) (o : Nat) (P : List Ins) (h : Sub prog o (P.map (shift o))) : Frag prog o P := by
  intro i ins hi
  apply h i
  rw [nthI_map, hi]
  rfl

/-! ## Registers a program never names -/

theorem untouched_step (I : List Ins) (c : Cfg) (i : Nat) (hi : maxR I < i) : (step I c).regs i = c.regs i := by
  show (exec c (nthI I c.pc)).regs i = c.regs i
  cases h : nthI I c.pc with
  | none => rfl
  | some ins =>
    have l : regI ins < i := Nat.lt_of_le_of_lt (le_maxR I c.pc ins h) hi
    have b : Nat.beq i (regI ins) = false := Found.Pnp56.beq_gt i _ l
    cases ins with
    | push r v => exact upd_other c.regs r i _ b
    | jmp l => rfl
    | pop r e z w =>
      show (popTo c r e z w (c.regs r)).regs i = c.regs i
      cases c.regs r with
      | nil => rfl
      | cons v t =>
        cases v with
        | false => exact upd_other c.regs r i t b
        | true => exact upd_other c.regs r i t b

theorem untouched (I : List Ins) (i : Nat) (hi : maxR I < i) : forall n (c : Cfg), (run I n c).regs i = c.regs i := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    show (run I n (step I c)).regs i = c.regs i
    rw [ih (step I c)]
    exact untouched_step I c i hi

/-! ## Stage ends -/

theorem res_some_pc (I : List Ins) (n : Nat) (y : List Bool) (h : (run I n (Cfg.mk 0 (inpR y))).pc = I.length) :
    resRM I n y = some ((run I n (Cfg.mk 0 (inpR y))).regs 16) := by
  show selOL (Nat.beq (run I n (Cfg.mk 0 (inpR y))).pc I.length) _ none = _
  rw [h, Found.Pnp20.beq_refl']
  rfl

theorem res_none_pc (I : List Ins) (m : Nat) (y : List Bool) (h : resRM I m y = none) :
    forall n, n <= m -> (run I n (Cfg.mk 0 (inpR y))).pc = I.length -> False := by
  intro n hn e
  have a := res_some_pc I n y e
  cases Found.Pnp85.le_dest hn with
  | intro d hd =>
    have b := Found.Owf124.res_mono I n y _ a d
    rw [hd, h] at b
    cases b

/-! ## One clocked relocated stage -/

theorem ckB_of (prog : List Ins) (o C s : Nat) (I : List Ins) (hCs : C < s)
    (hsub : Sub prog o (blk o C (relocP s I).length 0 (relocP s I))) :
    CkB prog o C (relocP s I) (o + ((relocP s I).length + (relocP s I).length) + 2) := by
  have en := nth_blk_end o C (relocP s I).length (relocP s I) 0
  refine CkB.mk ?_ (hsub _ _ en.1) (hsub _ _ en.2.1) ?_
  · intro i ins h
    have a := nth_blk_ins o C (relocP s I).length (relocP s I) 0 i ins h
    rw [Nat.zero_add] at a
    exact And.intro (hsub _ _ a.1) (hsub _ _ a.2)
  · intro i ins h
    rw [Found.Pnp67.nthI_reloc] at h
    cases h0 : nthI I i with
    | none => rw [h0] at h; cases h
    | some ins0 =>
      rw [h0] at h
      have h' : some (relocI s ins0) = some ins := h
      cases h'
      have l : C < regI ins0 + s := Nat.lt_of_lt_of_le hCs (Nat.le_add_left s _)
      cases ins0 with
      | push r b => exact Found.Pnp56.beq_gt (r + s) C l
      | pop r e z w => exact Found.Pnp56.beq_gt (r + s) C l
      | jmp _ => exact True.intro

theorem stage_some (prog : List Ins) (o C s : Nat) (I : List Ins) (hCs : C < s)
    (hsub : Sub prog o (blk o C (relocP s I).length 0 (relocP s I)))
    (m : Nat) (y z : List Bool) (R : Nat -> List Bool) (hR : forall i, R (i + s) = inpR y i) (hC : R C = onesC m)
    (hz : resRM I m y = some z) :
    Exists fun N => Exists fun R' => N <= m + m + 1 /\
      Runs prog N o R (o + ((relocP s I).length + (relocP s I).length) + 2) R' /\
      R' (16 + s) = z /\ (forall i, i < s -> Nat.beq i C = false -> R' i = R i) /\
      (forall i, maxR I + 17 <= i -> R' (i + s) = []) := by
  have hc := Found.Owf124.res_cases I m y z hz
  have rel0 : Rel s (inpR y) R R := And.intro hR (fun _ _ => rfl)
  have rr := run_reloc s I m (Cfg.mk 0 (inpR y)) (Cfg.mk 0 R) R rfl rel0
  have hpc : (run (relocP s I) m (Cfg.mk 0 R)).pc = (relocP s I).length := by
    rw [rr.1, hc.1, Found.Pnp69.relocP_len]
  cases fwdB prog o C (relocP s I) _ (ckB_of prog o C s I hCs hsub) m 0 R R 0 (Nat.zero_le _)
      (fun _ _ => rfl) hC hpc with
  | intro N hN =>
    cases hN with
    | intro R' hR' =>
      refine Exists.intro N (Exists.intro R' (And.intro hR'.1 (And.intro hR'.2.1 (And.intro ?_ (And.intro ?_ ?_)))))
      · have b : Nat.beq (16 + s) C = false :=
          Found.Pnp56.beq_gt _ C (Nat.lt_of_lt_of_le hCs (Nat.le_add_left s 16))
        rw [hR'.2.2 (16 + s) b, Nat.add_comm 16 s]
        have e := rr.2.1 16
        rw [Nat.add_comm 16 s] at e
        rw [e, hc.2]
      · intro i hi hb
        rw [hR'.2.2 i hb]
        exact rr.2.2 i hi
      · intro i hi
        have b : Nat.beq (i + s) C = false :=
          Found.Pnp56.beq_gt _ C (Nat.lt_of_lt_of_le hCs (Nat.le_add_left s i))
        rw [hR'.2.2 (i + s) b, rr.2.1 i]
        have l : maxR I < i := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 16)) hi
        rw [untouched I i l m]
        show selR (Nat.beq i 13) y [] = []
        rw [Found.Pnp56.beq_gt i 13 (Nat.lt_of_lt_of_le (Nat.le_add_right 14 3)
          (Nat.le_trans (Nat.le_add_left 17 (maxR I)) hi))]
        rfl

theorem stage_none (prog : List Ins) (o C s : Nat) (I : List Ins) (hCs : C < s)
    (hsub : Sub prog o (blk o C (relocP s I).length 0 (relocP s I)))
    (m : Nat) (y : List Bool) (R : Nat -> List Bool) (hR : forall i, R (i + s) = inpR y i) (hC : R C = onesC m)
    (hn : resRM I m y = none) :
    Exists fun N => (run prog N (Cfg.mk o R)).pc = o + ((relocP s I).length + (relocP s I).length) + 1 := by
  have rel0 : Rel s (inpR y) R R := And.intro hR (fun _ _ => rfl)
  have hn' : forall n, n <= m -> (run (relocP s I) n (Cfg.mk 0 R)).pc = (relocP s I).length -> False := by
    intro n hnm e
    have rr := run_reloc s I n (Cfg.mk 0 (inpR y)) (Cfg.mk 0 R) R rfl rel0
    rw [rr.1, Found.Pnp69.relocP_len] at e
    exact res_none_pc I m y hn n hnm e
  cases fwd_loop prog o C (relocP s I) _ (ckB_of prog o C s I hCs hsub) m 0 R R (Nat.zero_le _)
      (fun _ _ => rfl) hC hn' with
  | intro N hN => exact Exists.intro N hN.2

end Found.Owf129

#print axioms Found.Owf129.nthI_app_l
#print axioms Found.Owf129.sub_app_l
#print axioms Found.Owf129.sub_app_r
#print axioms Found.Owf129.nthI_map
#print axioms Found.Owf129.sub_frag
#print axioms Found.Owf129.untouched_step
#print axioms Found.Owf129.untouched
#print axioms Found.Owf129.res_some_pc
#print axioms Found.Owf129.res_none_pc
#print axioms Found.Owf129.ckB_of
#print axioms Found.Owf129.stage_some
#print axioms Found.Owf129.stage_none
