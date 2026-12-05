/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 27. found/Pnp27 -- CLEAR and COPY fragments (CL3b, 8).

  CLEAR r: pop r until it is empty (2 |r| + 1 steps).
  COPY A B D: with A holding n ones and B empty, put n more ones in front of D, leaving A
  as it was (loop: pop A, push 1 on D and on B; then MOVE B A), in 4n + 1 + (3n + 1) steps.
  Both change no other register. They reset and copy the cell and time counters between
  the rounds of the tableau loops.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp24

namespace Found.Pnp27

open Found.Pnp20
open Found.Pnp21
open Found.Pnp22 (steps iter loop_run)
open Found.Pnp23
open Found.Pnp24 (upd_upd)

/-! ## CLEAR -/

def clear (r : Nat) : List Ins := [.pop r 2 1 1, .jmp 0]

theorem steps_zero (r : Nat) : forall (l : List Bool) (x : Nat -> List Bool),
    steps r (fun _ => 0) (fun y => y) l x = 2 * l.length + 1 := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons b l ih =>
    intro x
    show 2 + steps r (fun _ => 0) (fun y => y) l (upd x r l) = 2 * Nat.succ l.length + 1
    rw [ih, Nat.mul_succ, Nat.add_comm 2, Nat.add_right_comm]

theorem iter_id (r : Nat) : forall (l : List Bool) (x : Nat -> List Bool), x r = l ->
    forall i, iter r (fun y => y) l x i = upd x r [] i := by
  intro l
  induction l with
  | nil =>
    intro x hx i
    show x i = selR (Nat.beq i r) [] (x i)
    cases h : Nat.beq i r with
    | false => rfl
    | true => rw [Found.Pnp2.beq_eq i r h, hx]; rfl
  | cons b l ih =>
    intro x _ i
    exact (ih (upd x r l) (upd_same x r l) i).trans (upd_upd x r l [] i)

theorem clear_run (prog : List Ins) (o r : Nat) (hf : Frag prog o (clear r)) (l : List Bool) (x : Nat -> List Bool)
    (hx : x r = l) : Runs prog (2 * l.length + 1) o x (o + 2) (upd x r []) := by
  have i0 : nthI prog o = some (.pop r (o + 2) (o + 1) (o + 1)) := hf 0 _ rfl
  have i1 : nthI prog (o + 1 + 0) = some (.jmp o) := hf 1 _ rfl
  have L := loop_run r (fun _ => 0) (fun y => y) prog o 0 (o + 2) i0 i1 (fun y => And.intro rfl (fun _ => rfl))
    (fun _ => rfl) l x hx
  rw [steps_zero] at L
  exact And.intro L.1 (fun i => (L.2 i).trans (iter_id r l x hx i))

/-! ## COPY -/

def copyF (A B D : Nat) : List Ins :=
  appI [.pop A 4 1 1, .push D true, .push B true, .jmp 0] (mapI (shift 4) (move B A))

theorem copy_run (prog : List Ins) (o A B D : Nat) (hf : Frag prog o (copyF A B D))
    (hAB : Nat.beq A B = false) (hAD : Nat.beq A D = false) (hBD : Nat.beq B D = false)
    (n : Nat) (x : Nat -> List Bool) (hA : x A = tr n) (hB : x B = []) :
    Runs prog (4 * n + 1 + (3 * n + 1)) o x (o + 9) (upd x D (tr n ++ x D)) := by
  have hBA := ne_symm' A B hAB
  have hDA := ne_symm' A D hAD
  have hDB := ne_symm' B D hBD
  have hfirst := frag_app_l prog o [.pop A 4 1 1, .push D true, .push B true, .jmp 0] _ hf
  have hmv : Frag prog (o + 4) (move B A) := frag_app prog o [.pop A 4 1 1, .push D true, .push B true, .jmp 0] _ hf
  have i0 : nthI prog o = some (.pop A (o + 4) (o + 1) (o + 1)) := hfirst 0 _ rfl
  have i1 : nthI prog (o + 1) = some (.push D true) := hfirst 1 _ rfl
  have i2 : nthI prog (o + 2) = some (.push B true) := hfirst 2 _ rfl
  have i3 : nthI prog (o + 1 + 2) = some (.jmp o) := hfirst 3 _ rfl
  have hbody : forall y, Runs prog 2 (o + 1) y (o + 1 + 2) (body B D y) := by
    intro y
    show (run prog 1 (exec (Cfg.mk (o + 1) y) (nthI prog (o + 1)))).pc = o + 1 + 2 /\
      forall i, (run prog 1 (exec (Cfg.mk (o + 1) y) (nthI prog (o + 1)))).regs i = body B D y i
    rw [i1]
    show (run prog 0 (exec (Cfg.mk (o + 2) (upd y D (true :: y D))) (nthI prog (o + 2)))).pc = o + 1 + 2 /\
      forall i, (run prog 0 (exec (Cfg.mk (o + 2) (upd y D (true :: y D))) (nthI prog (o + 2)))).regs i = body B D y i
    rw [i2]
    exact And.intro rfl (fun _ => rfl)
  have hkeep : forall y, body B D y A = y A := fun y => by
    show upd (upd y D _) B _ A = y A
    rw [upd_other _ B A _ hAB, upd_other _ D A _ hAD]
  have L := loop_run A (fun _ => 2) (body B D) prog o 2 (o + 4) i0 i3 hbody hkeep (tr n) x hA
  rw [steps_two, tr_len] at L
  have it := iter_body A B D hAB hAD hBD (tr n) x hA
  rw [tr_len, hB, app_nil''] at it
  have mv := frag_move_run prog (o + 4) B A hmv hBA (tr n) [] (iter A (body B D) (tr n) x) it.2.2.1 it.1
  rw [tr_len] at mv
  have M : Runs prog (3 * n + 1) (o + 4) (iter A (body B D) (tr n) x) (o + 9) (upd x D (tr n ++ x D)) := by
    refine And.intro mv.1 (fun i => ?_)
    cases hiB : Nat.beq i B with
    | true =>
      rw [Found.Pnp2.beq_eq i B hiB, mv.2.1, upd_other x D B _ hBD, hB]
    | false =>
      cases hiA : Nat.beq i A with
      | true =>
        rw [Found.Pnp2.beq_eq i A hiA, mv.2.2.1, revApp_tr, app_nil'', upd_other x D A _ hAD, hA]
      | false =>
        rw [mv.2.2.2 i hiB hiA]
        cases hiD : Nat.beq i D with
        | true =>
          rw [Found.Pnp2.beq_eq i D hiD, upd_same, it.2.1]
        | false =>
          rw [upd_other x D i _ hiD]
          exact it.2.2.2 i hiA hiB hiD
  exact runs_seq prog _ _ o (o + 4) (o + 9) x _ _ L M

end Found.Pnp27

#print axioms Found.Pnp27.steps_zero
#print axioms Found.Pnp27.iter_id
#print axioms Found.Pnp27.clear_run
#print axioms Found.Pnp27.copy_run
