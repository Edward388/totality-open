/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 21. found/Pnp21 -- code fragments: programs placed at an offset inside a
  larger program (CL3b, 2).

  A fragment P sits at offset o in a program prog when every instruction of P, with its
  jump targets moved by o, is in prog at o + i. A fragment theorem then holds in every
  program that contains the fragment, and fragments placed one after another compose by
  adding their step counts (Pnp20.run_add) -- no "first exit time" is needed. Proved:
    * sequencing two fragment runs;
    * the MOVE fragment at any offset (3 |l| + 1 steps, from o to o + 5);
    * the EMIT fragment (push a fixed bit list, one step per bit).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp20

namespace Found.Pnp21

open Found.Pnp20

def shift (o : Nat) : Ins -> Ins
  | .push r b => .push r b
  | .pop r e z w => .pop r (o + e) (o + z) (o + w)
  | .jmp l => .jmp (o + l)

/-- P sits at offset o in prog. -/
def Frag (prog : List Ins) (o : Nat) (P : List Ins) : Prop :=
  forall i ins, nthI P i = some ins -> nthI prog (o + i) = some (shift o ins)

/-- A fragment run: from pc o with registers x, n steps reach pc o' with registers y
(pointwise). -/
def Runs (prog : List Ins) (n o : Nat) (x : Nat -> List Bool) (o' : Nat) (y : Nat -> List Bool) : Prop :=
  (run prog n (Cfg.mk o x)).pc = o' /\ forall i, (run prog n (Cfg.mk o x)).regs i = y i

theorem runs_seq (prog : List Ins) (n1 n2 o1 o2 o3 : Nat) (x y z : Nat -> List Bool)
    (h1 : Runs prog n1 o1 x o2 y) (h2 : Runs prog n2 o2 y o3 z) : Runs prog (n1 + n2) o1 x o3 z := by
  have e : Eqv (run prog n1 (Cfg.mk o1 x)) (Cfg.mk o2 y) := And.intro h1.1 h1.2
  have e2 := run_eqv prog n2 _ _ e
  show (run prog (n1 + n2) (Cfg.mk o1 x)).pc = o3 /\ forall i, (run prog (n1 + n2) (Cfg.mk o1 x)).regs i = z i
  rw [run_add]
  exact And.intro (e2.1.trans h2.1) (fun i => (e2.2 i).trans (h2.2 i))

/-- Runs depend on the registers only pointwise. -/
theorem runs_congr (prog : List Ins) (n o o' : Nat) (x x' y : Nat -> List Bool) (hx : forall i, x i = x' i)
    (h : Runs prog n o x' o' y) : Runs prog n o x o' y := by
  have e := run_eqv prog n (Cfg.mk o x) (Cfg.mk o x') (And.intro rfl hx)
  exact And.intro (e.1.trans h.1) (fun i => (e.2 i).trans (h.2 i))

/-! ## MOVE at an offset -/

theorem frag_move_run (prog : List Ins) (o r s : Nat) (hf : Frag prog o (move r s)) (hrs : Nat.beq r s = false) :
    forall (l m : List Bool) (x : Nat -> List Bool), x r = l -> x s = m ->
    (run prog (3 * l.length + 1) (Cfg.mk o x)).pc = o + 5 /\
    (run prog (3 * l.length + 1) (Cfg.mk o x)).regs r = [] /\
    (run prog (3 * l.length + 1) (Cfg.mk o x)).regs s = revApp l m /\
    (forall i, Nat.beq i r = false -> Nat.beq i s = false ->
      (run prog (3 * l.length + 1) (Cfg.mk o x)).regs i = x i) := by
  have hsr : Nat.beq s r = false :=
    Found.Pnp2.beq_false_of_ne s r (fun e => by rw [e, beq_refl'] at hrs; exact Bool.noConfusion hrs)
  have i0 : nthI prog o = some (.pop r (o + 5) (o + 1) (o + 3)) := hf 0 _ rfl
  have i1 : nthI prog (o + 1) = some (.push s false) := hf 1 _ rfl
  have i2 : nthI prog (o + 2) = some (.jmp (o + 0)) := hf 2 _ rfl
  have i3 : nthI prog (o + 3) = some (.push s true) := hf 3 _ rfl
  have i4 : nthI prog (o + 4) = some (.jmp (o + 0)) := hf 4 _ rfl
  intro l
  induction l with
  | nil =>
    intro m x hr hs
    have e1 : run prog (3 * ([] : List Bool).length + 1) (Cfg.mk o x) = Cfg.mk (o + 5) x := by
      show run prog 0 (exec (Cfg.mk o x) (nthI prog o)) = _
      rw [i0]
      show popTo (Cfg.mk o x) r (o + 5) (o + 1) (o + 3) (x r) = _
      rw [hr]; rfl
    rw [e1]
    exact And.intro rfl (And.intro hr (And.intro hs (fun i _ _ => rfl)))
  | cons b l ih =>
    intro m x hr hs
    have e : run prog 3 (Cfg.mk o x) = Cfg.mk o (upd (upd x r l) s (b :: upd x r l s)) := by
      show run prog 2 (exec (Cfg.mk o x) (nthI prog o)) = _
      rw [i0]
      show run prog 2 (popTo (Cfg.mk o x) r (o + 5) (o + 1) (o + 3) (x r)) = _
      rw [hr]
      cases b with
      | false =>
        show run prog 1 (exec (Cfg.mk (o + 1) (upd x r l)) (nthI prog (o + 1))) = _
        rw [i1]
        show run prog 0 (exec (Cfg.mk (o + 1 + 1) (upd (upd x r l) s (false :: upd x r l s))) (nthI prog (o + 2))) = _
        rw [i2]; rfl
      | true =>
        show run prog 1 (exec (Cfg.mk (o + 3) (upd x r l)) (nthI prog (o + 3))) = _
        rw [i3]
        show run prog 0 (exec (Cfg.mk (o + 3 + 1) (upd (upd x r l) s (true :: upd x r l s))) (nthI prog (o + 4))) = _
        rw [i4]; rfl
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

/-! ## EMIT -/

def emit (r : Nat) : List Bool -> List Ins
  | [] => []
  | b :: w => .push r b :: emit r w

theorem emit_shift (r : Nat) : forall (w : List Bool) (i : Nat) (ins : Ins), nthI (emit r w) i = some ins ->
    forall a c, shift a ins = shift c ins := by
  intro w
  induction w with
  | nil => intro i ins h; cases i <;> cases h
  | cons b w ih =>
    intro i ins h a c
    cases i with
    | zero => cases h; rfl
    | succ i => exact ih i ins h a c

theorem frag_emit_tail (prog : List Ins) (o r : Nat) (b : Bool) (w : List Bool)
    (h : Frag prog o (emit r (b :: w))) : nthI prog o = some (.push r b) /\ Frag prog (o + 1) (emit r w) := by
  apply And.intro (h 0 _ rfl)
  intro i ins hi
  have h2 := h (i + 1) ins hi
  rw [← Nat.add_assoc] at h2
  rw [Nat.add_right_comm o 1 i, h2, emit_shift r w i ins hi o (o + 1)]

/-- Pushing the bits of w onto r, in order. -/
def pushAll (x : Nat -> List Bool) (r : Nat) : List Bool -> Nat -> List Bool
  | [], i => x i
  | b :: w, i => pushAll (upd x r (b :: x r)) r w i

theorem frag_emit_run (prog : List Ins) (r : Nat) : forall (w : List Bool) (o : Nat) (x : Nat -> List Bool),
    Frag prog o (emit r w) -> Runs prog w.length o x (o + w.length) (pushAll x r w) := by
  intro w
  induction w with
  | nil => intro o x _; exact And.intro rfl (fun _ => rfl)
  | cons b w ih =>
    intro o x hf
    have ht := frag_emit_tail prog o r b w hf
    have h1 : Runs prog 1 o x (o + 1) (upd x r (b :: x r)) := by
      show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = o + 1 /\
        forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = upd x r (b :: x r) i
      rw [ht.1]
      exact And.intro rfl (fun _ => rfl)
    have h2 := ih (o + 1) (upd x r (b :: x r)) ht.2
    have h3 := runs_seq prog 1 w.length o (o + 1) (o + 1 + w.length) x _ _ h1 h2
    rw [Nat.add_comm 1 w.length, Nat.add_assoc o 1 w.length, Nat.add_comm 1 w.length] at h3
    exact h3

end Found.Pnp21

#print axioms Found.Pnp21.runs_seq
#print axioms Found.Pnp21.runs_congr
#print axioms Found.Pnp21.frag_move_run
#print axioms Found.Pnp21.emit_shift
#print axioms Found.Pnp21.frag_emit_tail
#print axioms Found.Pnp21.frag_emit_run
