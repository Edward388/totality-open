/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 38. found/Pnp38 -- growth of registers and the cost of blocks (CL3b, 19).

  Two tools for the step bound of the reduction program:
    * one step of the register machine adds at most one bit to any register, so after n
      steps a register is at most n bits longer than before (len_run, runs_len_le); in
      particular the output of a program is no longer than its step count;
    * a straight-line block (Pnp24) whose counter registers hold at most M ones costs at
      most esum ops + |ops| (7M + 3) steps, where esum ops is the total length of its fixed
      bit lists (a constant of the block).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp33

namespace Found.Pnp38

open Found.Pnp20
open Found.Pnp21
open Found.Pnp24 (Op cost)

/-! ## A step adds at most one bit to a register -/

theorem len_upd (x : Nat -> List Bool) (r i : Nat) (v : List Bool) (h : v.length <= (x r).length + 1) :
    (upd x r v i).length <= (x i).length + 1 := by
  show (selR (Nat.beq i r) v (x i)).length <= (x i).length + 1
  cases e : Nat.beq i r with
  | false => exact Nat.le_succ _
  | true =>
    have ei : i = r := Found.Pnp2.beq_eq i r e
    rw [ei]
    exact h

theorem len_step (p : List Ins) (c : Cfg) (i : Nat) : ((step p c).regs i).length <= (c.regs i).length + 1 := by
  show ((exec c (nthI p c.pc)).regs i).length <= _
  cases nthI p c.pc with
  | none => exact Nat.le_succ _
  | some ins =>
    cases ins with
    | push r b => exact len_upd c.regs r i (b :: c.regs r) (Nat.le_refl _)
    | jmp l => exact Nat.le_succ _
    | pop r e z o =>
      show ((popTo c r e z o (c.regs r)).regs i).length <= _
      cases h : c.regs r with
      | nil => exact Nat.le_succ _
      | cons b t =>
        cases b with
        | false =>
          exact len_upd c.regs r i t (by rw [h]; exact Nat.le_trans (Nat.le_succ t.length) (Nat.le_succ _))
        | true =>
          exact len_upd c.regs r i t (by rw [h]; exact Nat.le_trans (Nat.le_succ t.length) (Nat.le_succ _))

theorem len_run (p : List Ins) (i : Nat) : forall n (c : Cfg), ((run p n c).regs i).length <= (c.regs i).length + n := by
  intro n
  induction n with
  | zero => intro c; exact Nat.le_refl _
  | succ n ih =>
    intro c
    show ((run p n (step p c)).regs i).length <= (c.regs i).length + (n + 1)
    have a := ih (step p c)
    have b := Nat.add_le_add_right (len_step p c i) n
    have e : (c.regs i).length + 1 + n = (c.regs i).length + (n + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 n]
    exact Nat.le_trans a (Nat.le_trans b (Nat.le_of_eq e))

/-- After a fragment run of n steps, every register grew by at most n bits. -/
theorem runs_len_le (prog : List Ins) (n o o' : Nat) (x y : Nat -> List Bool) (h : Runs prog n o x o' y) (i : Nat) :
    (y i).length <= (x i).length + n := by
  rw [<- h.2 i]
  exact len_run prog i n (Cfg.mk o x)

/-! ## The cost of a block -/

/-- The total length of the fixed bit lists of a block. -/
def esum : List Op -> Nat
  | [] => 0
  | .emit w :: rest => w.length + esum rest
  | .un _ :: rest => esum rest

/-- Every counter register of the block holds at most M. -/
def UnBd (cnt : Nat -> Nat) (M : Nat) : List Op -> Prop
  | [] => True
  | .emit _ :: rest => UnBd cnt M rest
  | .un R :: rest => cnt R <= M /\ UnBd cnt M rest

theorem cost_le (cnt : Nat -> Nat) (M : Nat) :
    forall ops : List Op, UnBd cnt M ops -> cost cnt ops <= esum ops + ops.length * (4 * M + 1 + 1 + (3 * M + 1)) := by
  intro ops
  induction ops with
  | nil => intro _; exact Nat.zero_le _
  | cons op rest ih =>
    intro h
    have hK : forall a, a * (4 * M + 1 + 1 + (3 * M + 1)) <= (a + 1) * (4 * M + 1 + 1 + (3 * M + 1)) :=
      fun a => Nat.mul_le_mul (Nat.le_succ a) (Nat.le_refl _)
    cases op with
    | emit w =>
      show w.length + cost cnt rest <= (w.length + esum rest) + (rest.length + 1) * (4 * M + 1 + 1 + (3 * M + 1))
      have a : cost cnt rest <= esum rest + (rest.length + 1) * (4 * M + 1 + 1 + (3 * M + 1)) :=
        Nat.le_trans (ih h) (Nat.add_le_add_left (hK rest.length) _)
      exact Nat.le_trans (Nat.add_le_add_left a w.length) (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
    | un R =>
      show (4 * cnt R + 1 + 1 + (3 * cnt R + 1)) + cost cnt rest <=
        esum rest + (rest.length + 1) * (4 * M + 1 + 1 + (3 * M + 1))
      have k1 : 4 * cnt R <= 4 * M := Nat.mul_le_mul (Nat.le_refl 4) h.1
      have k2 : 3 * cnt R <= 3 * M := Nat.mul_le_mul (Nat.le_refl 3) h.1
      have k : 4 * cnt R + 1 + 1 + (3 * cnt R + 1) <= 4 * M + 1 + 1 + (3 * M + 1) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right k1 1) 1) (Nat.add_le_add_right k2 1)
      have a := Nat.add_le_add (ih h.2) k
      have e : esum rest + rest.length * (4 * M + 1 + 1 + (3 * M + 1)) + (4 * M + 1 + 1 + (3 * M + 1)) =
          esum rest + (rest.length + 1) * (4 * M + 1 + 1 + (3 * M + 1)) :=
        (Nat.add_assoc _ _ _).trans (congrArg (fun z => esum rest + z) (Nat.succ_mul rest.length _).symm)
      exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.le_trans a (Nat.le_of_eq e))

/-- A block whose counter registers all lie in 2..7 (Pnp26) is bounded when those registers are. -/
theorem unBd_of (cnt : Nat -> Nat) (M : Nat) (h : forall R, Found.Pnp26.InR R -> cnt R <= M) :
    forall ops, Found.Pnp26.UnIn ops -> UnBd cnt M ops := by
  intro ops
  induction ops with
  | nil => intro _; exact True.intro
  | cons op rest ih =>
    intro hu
    cases op with
    | emit w => exact ih hu
    | un R => exact And.intro (h R hu.1) (ih hu.2)

end Found.Pnp38

#print axioms Found.Pnp38.len_upd
#print axioms Found.Pnp38.len_step
#print axioms Found.Pnp38.len_run
#print axioms Found.Pnp38.runs_len_le
#print axioms Found.Pnp38.cost_le
#print axioms Found.Pnp38.unBd_of
