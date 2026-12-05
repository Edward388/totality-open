/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 22. found/Pnp22 -- the loop fragment (CL3b, 3).

  LOOP over a counter register c: at o, pop c (empty: go to the exit; 0 or 1: go to the
  body at o + 1); the body occupies o + 1 .. o + bl; at o + 1 + bl, jump back to o. The
  body is any code that, from o + 1, runs nb x steps and reaches o + 1 + bl with registers
  f x, leaving c unchanged. Proved: from o with c holding l, the loop runs
  steps l x steps and exits with registers iter l x (the body applied once per element of
  l, after each pop). Nested loops are loops whose body is a loop.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp21

namespace Found.Pnp22

open Found.Pnp20
open Found.Pnp21

variable (c : Nat) (nb : (Nat -> List Bool) -> Nat) (f : (Nat -> List Bool) -> (Nat -> List Bool))

/-- Steps of the loop. -/
def steps : List Bool -> (Nat -> List Bool) -> Nat
  | [], _ => 1
  | _ :: l, x => ((1 + nb (upd x c l)) + 1) + steps l (f (upd x c l))

/-- Registers after the loop. -/
def iter : List Bool -> (Nat -> List Bool) -> (Nat -> List Bool)
  | [], x => x
  | _ :: l, x => iter l (f (upd x c l))

theorem loop_run (prog : List Ins) (o bl ex : Nat)
    (hpop : nthI prog o = some (.pop c ex (o + 1) (o + 1)))
    (hjmp : nthI prog (o + 1 + bl) = some (.jmp o))
    (hbody : forall x, Runs prog (nb x) (o + 1) x (o + 1 + bl) (f x))
    (hkeep : forall x, f x c = x c) :
    forall (l : List Bool) (x : Nat -> List Bool), x c = l ->
      Runs prog (steps c nb f l x) o x ex (iter c f l x) := by
  intro l
  induction l with
  | nil =>
    intro x hx
    show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = ex /\
      forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = x i
    rw [hpop]
    show (popTo (Cfg.mk o x) c ex (o + 1) (o + 1) (x c)).pc = ex /\
      forall i, (popTo (Cfg.mk o x) c ex (o + 1) (o + 1) (x c)).regs i = x i
    rw [hx]
    exact And.intro rfl (fun _ => rfl)
  | cons b l ih =>
    intro x hx
    have h1 : Runs prog 1 o x (o + 1) (upd x c l) := by
      show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = o + 1 /\
        forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = upd x c l i
      rw [hpop]
      show (popTo (Cfg.mk o x) c ex (o + 1) (o + 1) (x c)).pc = o + 1 /\
        forall i, (popTo (Cfg.mk o x) c ex (o + 1) (o + 1) (x c)).regs i = upd x c l i
      rw [hx]
      cases b with
      | false => exact And.intro rfl (fun _ => rfl)
      | true => exact And.intro rfl (fun _ => rfl)
    have h2 := hbody (upd x c l)
    have h3 : Runs prog 1 (o + 1 + bl) (f (upd x c l)) o (f (upd x c l)) := by
      show (run prog 0 (exec (Cfg.mk (o + 1 + bl) (f (upd x c l))) (nthI prog (o + 1 + bl)))).pc = o /\
        forall i, (run prog 0 (exec (Cfg.mk (o + 1 + bl) (f (upd x c l))) (nthI prog (o + 1 + bl)))).regs i = f (upd x c l) i
      rw [hjmp]
      exact And.intro rfl (fun _ => rfl)
    have hc : f (upd x c l) c = l := (hkeep _).trans (upd_same x c l)
    have h4 := ih (f (upd x c l)) hc
    exact runs_seq prog _ _ o o ex x _ _
      (runs_seq prog _ _ o (o + 1 + bl) o x _ _ (runs_seq prog _ _ o (o + 1) (o + 1 + bl) x _ _ h1 h2) h3) h4

/-- A step bound: bodies of at most B steps give at most |l| (B + 2) + 1 steps. -/
theorem steps_le (B : Nat) (hB : forall x, nb x <= B) :
    forall (l : List Bool) (x : Nat -> List Bool), steps c nb f l x <= l.length * (B + 2) + 1 := by
  intro l
  induction l with
  | nil =>
    intro x
    show 1 <= 0 * (B + 2) + 1
    rw [Nat.zero_mul]
    exact Nat.le_refl 1
  | cons b l ih =>
    intro x
    show ((1 + nb (upd x c l)) + 1) + steps c nb f l (f (upd x c l)) <= (l.length + 1) * (B + 2) + 1
    have h1 : (1 + nb (upd x c l)) + 1 <= B + 2 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (hB _) 1) 1)
        (Nat.le_of_eq ((Nat.add_right_comm 1 B 1).trans (Nat.add_comm (1 + 1) B)))
    have h2 := Nat.add_le_add h1 (ih (f (upd x c l)))
    have e : (B + 2) + (l.length * (B + 2) + 1) = (l.length + 1) * (B + 2) + 1 := by
      show (B + 2) + (l.length * (B + 2) + 1) = Nat.succ l.length * (B + 2) + 1
      rw [Nat.succ_mul, Nat.add_comm (B + 2), Nat.add_right_comm]
    exact Nat.le_trans h2 (Nat.le_of_eq e)

end Found.Pnp22

#print axioms Found.Pnp22.loop_run
#print axioms Found.Pnp22.steps_le
