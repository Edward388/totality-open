/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 67. found/Pnp67 -- relocating the registers of a register program (a tool for
  calling one program inside another; toward search-to-decision, open lemma O5).

  relocP k p adds k to every register a program names. Proved, for every program p:
    * nthI_reloc: the instruction at pc of relocP k p is the relocated instruction of p;
    * step_reloc, run_reloc: if registers i + k of y hold the registers i of x, then the
      relocated program on y keeps the same counter as p on x, keeps this correspondence,
      and leaves the registers below k unchanged, for any number of steps.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp20
import found.Pnp56

namespace Found.Pnp67

open Found.Pnp20 (Ins Cfg selR upd nthI step exec popTo run)

def relocI (k : Nat) : Ins -> Ins
  | .push r b => .push (r + k) b
  | .pop r e z o => .pop (r + k) e z o
  | .jmp l => .jmp l

def relocP (k : Nat) : List Ins -> List Ins
  | [] => []
  | i :: p => relocI k i :: relocP k p

def optMap (k : Nat) : Option Ins -> Option Ins
  | none => none
  | some i => some (relocI k i)

theorem nthI_reloc (k : Nat) : forall (p : List Ins) (n : Nat), nthI (relocP k p) n = optMap k (nthI p n) := by
  intro p
  induction p with
  | nil => intro n; rfl
  | cons i p ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => exact ih n

/-- y holds x from register k on, and agrees with y0 below k. -/
def Rel (k : Nat) (x y y0 : Nat -> List Bool) : Prop :=
  (forall i, y (i + k) = x i) /\ (forall i, i < k -> y i = y0 i)

theorem upd_rel (k : Nat) (x y y0 : Nat -> List Bool) (h : Rel k x y y0) (r : Nat) (v : List Bool) :
    Rel k (upd x r v) (upd y (r + k) v) y0 := by
  refine And.intro (fun i => ?_) (fun i hi => ?_)
  · show selR (Nat.beq (i + k) (r + k)) v (y (i + k)) = selR (Nat.beq i r) v (x i)
    rw [Found.Pnp56.beq_add_r, h.1 i]
  · show selR (Nat.beq i (r + k)) v (y i) = y0 i
    rw [Found.Pnp56.beq_lt i (r + k) (Nat.lt_of_lt_of_le hi (Nat.le_add_left k r))]
    exact h.2 i hi

theorem step_reloc (k : Nat) (p : List Ins) (pc : Nat) (x y y0 : Nat -> List Bool) (h : Rel k x y y0) :
    (step (relocP k p) (Cfg.mk pc y)).pc = (step p (Cfg.mk pc x)).pc /\
    Rel k (step p (Cfg.mk pc x)).regs (step (relocP k p) (Cfg.mk pc y)).regs y0 := by
  show (exec (Cfg.mk pc y) (nthI (relocP k p) pc)).pc = (exec (Cfg.mk pc x) (nthI p pc)).pc /\
    Rel k (exec (Cfg.mk pc x) (nthI p pc)).regs (exec (Cfg.mk pc y) (nthI (relocP k p) pc)).regs y0
  rw [nthI_reloc]
  cases nthI p pc with
  | none => exact And.intro rfl h
  | some ins =>
    cases ins with
    | push r b =>
      refine And.intro rfl ?_
      show Rel k (upd x r (b :: x r)) (upd y (r + k) (b :: y (r + k))) y0
      rw [h.1 r]
      exact upd_rel k x y y0 h r _
    | pop r e z o =>
      show (popTo (Cfg.mk pc y) (r + k) e z o (y (r + k))).pc = (popTo (Cfg.mk pc x) r e z o (x r)).pc /\
        Rel k (popTo (Cfg.mk pc x) r e z o (x r)).regs (popTo (Cfg.mk pc y) (r + k) e z o (y (r + k))).regs y0
      rw [h.1 r]
      cases x r with
      | nil => exact And.intro rfl h
      | cons b t =>
        cases b with
        | false => exact And.intro rfl (upd_rel k x y y0 h r t)
        | true => exact And.intro rfl (upd_rel k x y y0 h r t)
    | jmp l => exact And.intro rfl h

theorem run_reloc (k : Nat) (p : List Ins) : forall n (c d : Cfg) (y0 : Nat -> List Bool),
    d.pc = c.pc -> Rel k c.regs d.regs y0 ->
    (run (relocP k p) n d).pc = (run p n c).pc /\ Rel k (run p n c).regs (run (relocP k p) n d).regs y0 := by
  intro n
  induction n with
  | zero => intro c d y0 hp h; exact And.intro hp h
  | succ n ih =>
    intro c d y0 hp h
    cases c with
    | mk pc x =>
      cases d with
      | mk pd y =>
        have e : pd = pc := hp
        subst e
        have s := step_reloc k p pd x y y0 h
        exact ih (step p (Cfg.mk pd x)) (step (relocP k p) (Cfg.mk pd y)) y0 s.1 s.2

end Found.Pnp67

#print axioms Found.Pnp67.nthI_reloc
#print axioms Found.Pnp67.upd_rel
#print axioms Found.Pnp67.step_reloc
#print axioms Found.Pnp67.run_reloc
