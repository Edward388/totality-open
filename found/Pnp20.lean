/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 20. found/Pnp20 -- a register machine for computing the reduction (CL3b, 1).

  To show that the Cook-Levin map x |-> enc (red x) is computed in polynomial time, it is
  first programmed on a machine that is easy to program: registers holding bit lists,
  with three instructions -- push a bit on a register, pop a register and jump on what was
  there (empty / 0 / 1), and jump. A program halts when the counter leaves the program.
  (The register machine is simulated by a Turing machine with polynomial overhead: open,
  CL3c.) Proved here:
    * register updates and the step function, with extensionality (pointwise registers,
      no funext): runs from pointwise equal configurations stay pointwise equal;
    * the first program, MOVE r s: moves register r onto s reversed, in exactly
      3 |r| + 1 steps, leaving every other register unchanged.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2

namespace Found.Pnp20

inductive Ins where
  | push : Nat -> Bool -> Ins
  | pop : Nat -> Nat -> Nat -> Nat -> Ins   -- register, target if empty, if 0, if 1
  | jmp : Nat -> Ins

structure Cfg where
  pc : Nat
  regs : Nat -> List Bool

def selR : Bool -> List Bool -> List Bool -> List Bool
  | true, v, _ => v
  | false, _, w => w

/-- Register r set to v. -/
def upd (regs : Nat -> List Bool) (r : Nat) (v : List Bool) : Nat -> List Bool :=
  fun i => selR (Nat.beq i r) v (regs i)

def nthI : List Ins -> Nat -> Option Ins
  | [], _ => none
  | i :: _, 0 => some i
  | _ :: p, n + 1 => nthI p n

def popTo (c : Cfg) (r e z o : Nat) : List Bool -> Cfg
  | [] => Cfg.mk e c.regs
  | false :: t => Cfg.mk z (upd c.regs r t)
  | true :: t => Cfg.mk o (upd c.regs r t)

def exec (c : Cfg) : Option Ins -> Cfg
  | none => c
  | some (.push r b) => Cfg.mk (c.pc + 1) (upd c.regs r (b :: c.regs r))
  | some (.pop r e z o) => popTo c r e z o (c.regs r)
  | some (.jmp l) => Cfg.mk l c.regs

def step (p : List Ins) (c : Cfg) : Cfg := exec c (nthI p c.pc)

def run (p : List Ins) : Nat -> Cfg -> Cfg
  | 0, c => c
  | n + 1, c => run p n (step p c)

/-- Pointwise equal configurations. -/
def Eqv (c d : Cfg) : Prop := c.pc = d.pc /\ forall i, c.regs i = d.regs i

theorem upd_eqv (x y : Nat -> List Bool) (h : forall i, x i = y i) (r : Nat) (v : List Bool) :
    forall i, upd x r v i = upd y r v i := by
  intro i
  show selR (Nat.beq i r) v (x i) = selR (Nat.beq i r) v (y i)
  rw [h i]

theorem step_eqv (p : List Ins) (c d : Cfg) (h : Eqv c d) : Eqv (step p c) (step p d) := by
  cases c with
  | mk pc x =>
    cases d with
    | mk pd y =>
      have e : pc = pd := h.1
      subst e
      show Eqv (exec (Cfg.mk pc x) (nthI p pc)) (exec (Cfg.mk pc y) (nthI p pc))
      cases nthI p pc with
      | none => exact h
      | some ins =>
        cases ins with
        | push r b =>
          refine And.intro rfl (fun i => ?_)
          show upd x r (b :: x r) i = upd y r (b :: y r) i
          have hxy : x r = y r := h.2 r
          rw [hxy]; exact upd_eqv x y h.2 r _ i
        | pop r e z o =>
          show Eqv (popTo (Cfg.mk pc x) r e z o (x r)) (popTo (Cfg.mk pc y) r e z o (y r))
          have hxy : x r = y r := h.2 r
          rw [hxy]
          cases y r with
          | nil => exact And.intro rfl h.2
          | cons b t =>
            cases b with
            | false => exact And.intro rfl (upd_eqv x y h.2 r t)
            | true => exact And.intro rfl (upd_eqv x y h.2 r t)
        | jmp l => exact And.intro rfl h.2

theorem run_eqv (p : List Ins) : forall n (c d : Cfg), Eqv c d -> Eqv (run p n c) (run p n d) := by
  intro n
  induction n with
  | zero => intro c d h; exact h
  | succ n ih => intro c d h; exact ih _ _ (step_eqv p c d h)

theorem run_add (p : List Ins) : forall m n (c : Cfg), run p (m + n) c = run p n (run p m c) := by
  intro m
  induction m with
  | zero => intro n c; rw [Nat.zero_add]; rfl
  | succ m ih =>
    intro n c
    rw [Nat.add_right_comm m 1 n]
    exact ih n (step p c)

/-! ## MOVE r s -/

/-- MOVE r s: pop r; on 0 push 0 on s and loop; on 1 push 1 on s and loop; on empty stop. -/
def move (r s : Nat) : List Ins :=
  [.pop r 5 1 3, .push s false, .jmp 0, .push s true, .jmp 0]

def revApp : List Bool -> List Bool -> List Bool
  | [], m => m
  | b :: l, m => revApp l (b :: m)

theorem beq_refl' : forall n : Nat, Nat.beq n n = true := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem upd_same (x : Nat -> List Bool) (r : Nat) (v : List Bool) : upd x r v r = v := by
  show selR (Nat.beq r r) v (x r) = v
  rw [beq_refl']; rfl

theorem upd_other (x : Nat -> List Bool) (r i : Nat) (v : List Bool) (h : Nat.beq i r = false) : upd x r v i = x i := by
  show selR (Nat.beq i r) v (x i) = x i
  rw [h]; rfl

/-- MOVE r s from the start, with r holding l and s holding m: after 3 |l| + 1 steps the
counter is 5 (halted), r is empty, s holds the reverse of l in front of m, and every other
register is as it was. -/
theorem move_run (r s : Nat) (hrs : Nat.beq r s = false) : forall (l m : List Bool) (x : Nat -> List Bool),
    x r = l -> x s = m ->
    (run (move r s) (3 * l.length + 1) (Cfg.mk 0 x)).pc = 5 /\
    (run (move r s) (3 * l.length + 1) (Cfg.mk 0 x)).regs r = [] /\
    (run (move r s) (3 * l.length + 1) (Cfg.mk 0 x)).regs s = revApp l m /\
    (forall i, Nat.beq i r = false -> Nat.beq i s = false ->
      (run (move r s) (3 * l.length + 1) (Cfg.mk 0 x)).regs i = x i) := by
  have hsr : Nat.beq s r = false :=
    Found.Pnp2.beq_false_of_ne s r (fun e => by rw [e, beq_refl'] at hrs; exact Bool.noConfusion hrs)
  intro l
  induction l with
  | nil =>
    intro m x hr hs
    have e : step (move r s) (Cfg.mk 0 x) = Cfg.mk 5 x := by
      show popTo (Cfg.mk 0 x) r 5 1 3 (x r) = Cfg.mk 5 x
      rw [hr]; rfl
    have e1 : run (move r s) (3 * ([] : List Bool).length + 1) (Cfg.mk 0 x) = Cfg.mk 5 x := by
      show run (move r s) 0 (step (move r s) (Cfg.mk 0 x)) = Cfg.mk 5 x
      rw [e]; rfl
    rw [e1]
    exact And.intro rfl (And.intro hr (And.intro hs (fun i _ _ => rfl)))
  | cons b l ih =>
    intro m x hr hs
    -- three steps: pop, push, jump
    have e : run (move r s) 3 (Cfg.mk 0 x) = Cfg.mk 0 (upd (upd x r l) s (b :: upd x r l s)) := by
      show run (move r s) 2 (popTo (Cfg.mk 0 x) r 5 1 3 (x r)) = _
      rw [hr]
      cases b with
      | false => rfl
      | true => rfl
    have hlen : 3 * (b :: l).length + 1 = 3 + (3 * l.length + 1) := by
      show 3 * (l.length + 1) + 1 = 3 + (3 * l.length + 1)
      rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm (3 * l.length) 3, Nat.add_assoc]
    have hx2r : upd (upd x r l) s (b :: upd x r l s) r = l := by
      rw [upd_other (upd x r l) s r _ hrs]; exact upd_same x r l
    have hx2s : upd (upd x r l) s (b :: upd x r l s) s = b :: m := by
      rw [upd_same, upd_other x r s l hsr, hs]
    have hrec := ih (b :: m) _ hx2r hx2s
    rw [hlen, run_add, e]
    refine And.intro hrec.1 (And.intro hrec.2.1 (And.intro hrec.2.2.1 (fun i hir his => ?_)))
    rw [hrec.2.2.2 i hir his, upd_other (upd x r l) s i _ his]
    exact upd_other x r i l hir

end Found.Pnp20

#print axioms Found.Pnp20.upd_eqv
#print axioms Found.Pnp20.step_eqv
#print axioms Found.Pnp20.run_eqv
#print axioms Found.Pnp20.run_add
#print axioms Found.Pnp20.beq_refl'
#print axioms Found.Pnp20.upd_same
#print axioms Found.Pnp20.upd_other
#print axioms Found.Pnp20.move_run
