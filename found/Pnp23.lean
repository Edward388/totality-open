/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 23. found/Pnp23 -- emitting a counter in unary (CL3b, 4).

  The output of the reduction is built by pushing the bits of enc (red x) in order onto
  an output register (which then holds them reversed; one final MOVE turns it around).
  Numbers are unary (Pnp19.un n = n ones then a zero), and the loop counters hold n ones.
  The fragment UNARY A B out pushes the bits of un n, where A holds n ones, onto out, using
  B as scratch, and leaves A as it was:
      o   : pop A -> exit o+4 / body o+1
      o+1 : push out 1;  o+2 : push B 1;  o+3 : jump o
      o+4 : push out 0;  o+5 .. o+9 : MOVE B A;  exit o+10.
  Proved: it runs 3n + 1 + 1 + 3n + 1 steps and leaves out = revApp (un n) out, A = n ones,
  B as it was (empty), other registers unchanged. Also: placing a shifted program after
  another (Frag of an append), and revApp facts.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp22
import found.Pnp19

namespace Found.Pnp23

open Found.Pnp20
open Found.Pnp21
open Found.Pnp22 (steps iter loop_run)

/-! ## Instruction lists -/

def mapI (g : Ins -> Ins) : List Ins -> List Ins
  | [] => []
  | i :: p => g i :: mapI g p

def appI : List Ins -> List Ins -> List Ins
  | [], q => q
  | i :: p, q => i :: appI p q

theorem nthI_app_r : forall (p q : List Ins) (i : Nat), nthI (appI p q) (p.length + i) = nthI q i := by
  intro p
  induction p with
  | nil => intro q i; show nthI q (0 + i) = nthI q i; rw [Nat.zero_add]
  | cons a p ih =>
    intro q i
    show nthI (a :: appI p q) (p.length + 1 + i) = nthI q i
    rw [Nat.add_right_comm]
    exact ih q i

theorem nthI_app_l : forall (p q : List Ins) (i : Nat) (ins : Ins), nthI p i = some ins -> nthI (appI p q) i = some ins := by
  intro p
  induction p with
  | nil => intro q i ins h; cases i <;> cases h
  | cons a p ih =>
    intro q i ins h
    cases i with
    | zero => exact h
    | succ i => exact ih q i ins h

theorem nthI_mapI (g : Ins -> Ins) : forall (p : List Ins) (i : Nat) (ins : Ins), nthI p i = some ins -> nthI (mapI g p) i = some (g ins) := by
  intro p
  induction p with
  | nil => intro i ins h; cases i <;> cases h
  | cons a p ih =>
    intro i ins h
    cases i with
    | zero => cases h; rfl
    | succ i => exact ih i ins h

theorem shift_shift (a b : Nat) (ins : Ins) : shift a (shift b ins) = shift (a + b) ins := by
  cases ins with
  | push r v => rfl
  | pop r e z w =>
    show Ins.pop r (a + (b + e)) (a + (b + z)) (a + (b + w)) = Ins.pop r (a + b + e) (a + b + z) (a + b + w)
    rw [Nat.add_assoc a b e, Nat.add_assoc a b z, Nat.add_assoc a b w]
  | jmp l =>
    show Ins.jmp (a + (b + l)) = Ins.jmp (a + b + l)
    rw [Nat.add_assoc]

/-- A shifted program placed after p sits after p. -/
theorem frag_app (prog : List Ins) (o : Nat) (p q : List Ins) (h : Frag prog o (appI p (mapI (shift p.length) q))) :
    Frag prog (o + p.length) q := by
  intro i ins hi
  have h1 := h (p.length + i) (shift p.length ins)
    ((nthI_app_r p _ i).trans (nthI_mapI (shift p.length) q i ins hi))
  rw [← Nat.add_assoc, shift_shift] at h1
  exact h1

theorem frag_app_l (prog : List Ins) (o : Nat) (p q : List Ins) (h : Frag prog o (appI p q)) : Frag prog o p :=
  fun i ins hi => h i ins (nthI_app_l p q i ins hi)

/-! ## Unary lists -/

def tr : Nat -> List Bool
  | 0 => []
  | n + 1 => true :: tr n

theorem tr_len : forall n : Nat, (tr n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => t + 1) ih

theorem tr_cons : forall (n : Nat) (m : List Bool), tr n ++ true :: m = true :: (tr n ++ m) := by
  intro n
  induction n with
  | zero => intro m; rfl
  | succ n ih => intro m; exact congrArg (fun t => true :: t) (ih m)

theorem revApp_tr : forall (n : Nat) (m : List Bool), revApp (tr n) m = tr n ++ m := by
  intro n
  induction n with
  | zero => intro m; rfl
  | succ n ih =>
    intro m
    show revApp (tr n) (true :: m) = true :: (tr n ++ m)
    rw [ih, tr_cons]

theorem revApp_app : forall (A B m : List Bool), revApp (A ++ B) m = revApp B (revApp A m) := by
  intro A
  induction A with
  | nil => intro B m; rfl
  | cons a A ih => intro B m; exact ih B (a :: m)

theorem un_tr : forall n : Nat, Found.Pnp19.un n = tr n ++ [false] := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => true :: t) ih

theorem revApp_un (n : Nat) (m : List Bool) : revApp (Found.Pnp19.un n) m = false :: (tr n ++ m) := by
  rw [un_tr, revApp_app, revApp_tr]
  rfl

theorem app_nil'' : forall A : List Bool, A ++ [] = A := by
  intro A
  induction A with
  | nil => rfl
  | cons a A ih => exact congrArg (fun t => a :: t) ih

/-! ## The fragment -/

def unary (A B out : Nat) : List Ins :=
  appI [.pop A 4 1 1, .push out true, .push B true, .jmp 0, .push out false] (mapI (shift 5) (move B A))

/-- The loop body: push 1 on out and on B. -/
def body (B out : Nat) (x : Nat -> List Bool) : Nat -> List Bool :=
  upd (upd x out (true :: x out)) B (true :: upd x out (true :: x out) B)

theorem steps_two (c : Nat) (f : (Nat -> List Bool) -> (Nat -> List Bool)) :
    forall (l : List Bool) (x : Nat -> List Bool), steps c (fun _ => 2) f l x = 4 * l.length + 1 := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons b l ih =>
    intro x
    show 4 + steps c (fun _ => 2) f l (f (upd x c l)) = 4 * Nat.succ l.length + 1
    rw [ih, Nat.mul_succ, Nat.add_comm 4, Nat.add_right_comm]

/-- What the loop leaves. -/
theorem iter_body (A B out : Nat) (hAB : Nat.beq A B = false) (hAo : Nat.beq A out = false) (hBo : Nat.beq B out = false) :
    forall (l : List Bool) (x : Nat -> List Bool), x A = l ->
      iter A (body B out) l x A = [] /\
      iter A (body B out) l x out = tr l.length ++ x out /\
      iter A (body B out) l x B = tr l.length ++ x B /\
      (forall i, Nat.beq i A = false -> Nat.beq i B = false -> Nat.beq i out = false ->
        iter A (body B out) l x i = x i) := by
  have hBA : Nat.beq B A = false := Found.Pnp2.beq_false_of_ne B A (fun e => by rw [e, beq_refl'] at hAB; exact Bool.noConfusion hAB)
  have hoA : Nat.beq out A = false := Found.Pnp2.beq_false_of_ne out A (fun e => by rw [e, beq_refl'] at hAo; exact Bool.noConfusion hAo)
  have hoB : Nat.beq out B = false := Found.Pnp2.beq_false_of_ne out B (fun e => by rw [e, beq_refl'] at hBo; exact Bool.noConfusion hBo)
  intro l
  induction l with
  | nil => intro x hx; exact And.intro hx (And.intro rfl (And.intro rfl (fun _ _ _ _ => rfl)))
  | cons b l ih =>
    intro x _
    have hy : body B out (upd x A l) A = l := by
      show upd (upd (upd x A l) out _) B _ A = l
      rw [upd_other _ B A _ hAB, upd_other _ out A _ hAo, upd_same]
    have r := ih (body B out (upd x A l)) hy
    have yo : body B out (upd x A l) out = true :: x out := by
      show upd (upd (upd x A l) out (true :: upd x A l out)) B _ out = _
      rw [upd_other _ B out _ hoB, upd_same, upd_other x A out l hoA]
    have yB : body B out (upd x A l) B = true :: x B := by
      show upd (upd (upd x A l) out _) B (true :: upd (upd x A l) out (true :: upd x A l out) B) B = _
      rw [upd_same, upd_other _ out B _ hBo, upd_other x A B l hBA]
    refine And.intro r.1 (And.intro ?_ (And.intro ?_ ?_))
    · show iter A (body B out) l (body B out (upd x A l)) out = tr (l.length + 1) ++ x out
      rw [r.2.1, yo]; exact tr_cons l.length (x out)
    · show iter A (body B out) l (body B out (upd x A l)) B = tr (l.length + 1) ++ x B
      rw [r.2.2.1, yB]; exact tr_cons l.length (x B)
    · intro i hiA hiB hio
      show iter A (body B out) l (body B out (upd x A l)) i = x i
      rw [r.2.2.2 i hiA hiB hio]
      show upd (upd (upd x A l) out _) B _ i = x i
      rw [upd_other _ B i _ hiB, upd_other _ out i _ hio, upd_other x A i l hiA]

theorem ne_symm' (a b : Nat) (h : Nat.beq a b = false) : Nat.beq b a = false :=
  Found.Pnp2.beq_false_of_ne b a (fun e => by rw [e, beq_refl'] at h; exact Bool.noConfusion h)

/-- UNARY A B out: with A holding n ones and B empty, it pushes the bits of un n onto out,
in 4n + 1 + 1 + (3n + 1) steps, from o to o + 10, and changes no other register. -/
theorem unary_run (prog : List Ins) (o A B out : Nat) (hf : Frag prog o (unary A B out))
    (hAB : Nat.beq A B = false) (hAo : Nat.beq A out = false) (hBo : Nat.beq B out = false)
    (n : Nat) (x : Nat -> List Bool) (hA : x A = tr n) (hB : x B = []) :
    Runs prog (4 * n + 1 + 1 + (3 * n + 1)) o x (o + 10) (upd x out (false :: (tr n ++ x out))) := by
  have hBA := ne_symm' A B hAB
  have hoA := ne_symm' A out hAo
  have hoB := ne_symm' B out hBo
  have hfirst := frag_app_l prog o [.pop A 4 1 1, .push out true, .push B true, .jmp 0, .push out false] _ hf
  have hmv : Frag prog (o + 5) (move B A) := frag_app prog o [.pop A 4 1 1, .push out true, .push B true, .jmp 0, .push out false] _ hf
  have i0 : nthI prog o = some (.pop A (o + 4) (o + 1) (o + 1)) := hfirst 0 _ rfl
  have i1 : nthI prog (o + 1) = some (.push out true) := hfirst 1 _ rfl
  have i2 : nthI prog (o + 2) = some (.push B true) := hfirst 2 _ rfl
  have i3 : nthI prog (o + 1 + 2) = some (.jmp o) := hfirst 3 _ rfl
  have i4 : nthI prog (o + 4) = some (.push out false) := hfirst 4 _ rfl
  have hbody : forall y, Runs prog 2 (o + 1) y (o + 1 + 2) (body B out y) := by
    intro y
    show (run prog 1 (exec (Cfg.mk (o + 1) y) (nthI prog (o + 1)))).pc = o + 1 + 2 /\
      forall i, (run prog 1 (exec (Cfg.mk (o + 1) y) (nthI prog (o + 1)))).regs i = body B out y i
    rw [i1]
    show (run prog 0 (exec (Cfg.mk (o + 2) (upd y out (true :: y out))) (nthI prog (o + 2)))).pc = o + 1 + 2 /\
      forall i, (run prog 0 (exec (Cfg.mk (o + 2) (upd y out (true :: y out))) (nthI prog (o + 2)))).regs i = body B out y i
    rw [i2]
    exact And.intro rfl (fun _ => rfl)
  have hkeep : forall y, body B out y A = y A := fun y => by
    show upd (upd y out _) B _ A = y A
    rw [upd_other _ B A _ hAB, upd_other _ out A _ hAo]
  have L := loop_run A (fun _ => 2) (body B out) prog o 2 (o + 4) i0 i3 hbody hkeep (tr n) x hA
  rw [steps_two, tr_len] at L
  have it := iter_body A B out hAB hAo hBo (tr n) x hA
  rw [tr_len, hB, app_nil''] at it
  -- push 0 on out
  have P : Runs prog 1 (o + 4) (iter A (body B out) (tr n) x) (o + 5)
      (upd (iter A (body B out) (tr n) x) out (false :: iter A (body B out) (tr n) x out)) := by
    show (run prog 0 (exec (Cfg.mk (o + 4) _) (nthI prog (o + 4)))).pc = o + 5 /\
      forall i, (run prog 0 (exec (Cfg.mk (o + 4) (iter A (body B out) (tr n) x)) (nthI prog (o + 4)))).regs i = _
    rw [i4]
    exact And.intro rfl (fun _ => rfl)
  -- MOVE B A
  let y2 := upd (iter A (body B out) (tr n) x) out (false :: iter A (body B out) (tr n) x out)
  have y2B : y2 B = tr n := by
    show upd _ out _ B = tr n
    rw [upd_other _ out B _ hBo]; exact it.2.2.1
  have y2A : y2 A = [] := by
    show upd _ out _ A = []
    rw [upd_other _ out A _ hAo]; exact it.1
  have mv := frag_move_run prog (o + 5) B A hmv hBA (tr n) [] y2 y2B y2A
  rw [tr_len] at mv
  have M : Runs prog (3 * n + 1) (o + 5) y2 (o + 10) (upd x out (false :: (tr n ++ x out))) := by
    refine And.intro mv.1 (fun i => ?_)
    cases hiB : Nat.beq i B with
    | true =>
      rw [Found.Pnp2.beq_eq i B hiB, mv.2.1, upd_other x out B _ hBo, hB]
    | false =>
      cases hiA : Nat.beq i A with
      | true =>
        rw [Found.Pnp2.beq_eq i A hiA, mv.2.2.1, revApp_tr, app_nil'', upd_other x out A _ hAo, hA]
      | false =>
        rw [mv.2.2.2 i hiB hiA]
        show upd _ out _ i = upd x out _ i
        cases hio : Nat.beq i out with
        | true =>
          rw [Found.Pnp2.beq_eq i out hio, upd_same, upd_same, it.2.1]
        | false =>
          rw [upd_other _ out i _ hio, upd_other x out i _ hio]
          exact it.2.2.2 i hiA hiB hio
  exact runs_seq prog _ _ o (o + 5) (o + 10) x _ _ (runs_seq prog _ _ o (o + 4) (o + 5) x _ _ L P) M

end Found.Pnp23

#print axioms Found.Pnp23.nthI_app_r
#print axioms Found.Pnp23.nthI_app_l
#print axioms Found.Pnp23.nthI_mapI
#print axioms Found.Pnp23.shift_shift
#print axioms Found.Pnp23.frag_app
#print axioms Found.Pnp23.frag_app_l
#print axioms Found.Pnp23.tr_len
#print axioms Found.Pnp23.tr_cons
#print axioms Found.Pnp23.revApp_tr
#print axioms Found.Pnp23.revApp_app
#print axioms Found.Pnp23.un_tr
#print axioms Found.Pnp23.revApp_un
#print axioms Found.Pnp23.app_nil''
#print axioms Found.Pnp23.steps_two
#print axioms Found.Pnp23.iter_body
#print axioms Found.Pnp23.ne_symm'
#print axioms Found.Pnp23.unary_run
