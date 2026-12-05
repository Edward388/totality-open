/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 62. found/Pnp62 -- the resolution proof system on the CNFs of RootComp, with its
  soundness (the first system of the proof complexity candidate; PNP_MAP.md).

  A resolution proof of a clause from a CNF F is a tree: leaves are clauses of F, and an
  inner node resolves two clauses on a variable v (one has the literal (true, v), the other
  (false, v)); the resolvent contains all other literals of both (weakening allowed). The
  size is the number of nodes. Proved:
    * beqLit_eq, beqCl_eq: literal and clause comparison decide equality;
    * mem_true, of_mem: a clause is true iff one of its literals is;
    * res_sound: an assignment satisfying both premises satisfies the resolvent;
    * sound: every clause with a resolution proof from F is true under every assignment
      satisfying F;
    * refute_unsat: a resolution refutation (a proof of the empty clause) shows F
      unsatisfiable.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.RootComp
import found.Pnp2

namespace Found.Pnp62

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF Sat)

def beqB (a b : Bool) : Bool :=
  match a, b with
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

def beqLit (l m : Lit) : Bool := beqB l.1 m.1 && Nat.beq l.2 m.2

def memL (l : Lit) : Clause -> Bool
  | [] => false
  | m :: c => beqLit m l || memL l c

def beqCl : Clause -> Clause -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | l :: c, m :: d => beqLit l m && beqCl c d

def memC (C : Clause) : CNF -> Bool
  | [] => false
  | D :: F => beqCl D C || memC C F

theorem beqB_eq (a b : Bool) (h : beqB a b = true) : a = b := by
  cases a with
  | false => cases b with
    | false => rfl
    | true => exact Bool.noConfusion h
  | true => cases b with
    | false => exact Bool.noConfusion h
    | true => rfl

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

theorem or_l {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl

theorem or_r {a b : Bool} (h : b = true) : (a || b) = true := by
  cases a with
  | false => exact h
  | true => rfl

theorem beqLit_eq (l m : Lit) (h : beqLit l m = true) : l = m := by
  cases l with
  | mk a i =>
    cases m with
    | mk b j =>
      have h1 : a = b := beqB_eq a b (and_l h)
      have h2 : i = j := Found.Pnp2.beq_eq i j (and_r h)
      rw [h1, h2]

theorem beqB_refl (a : Bool) : beqB a a = true := by
  cases a with
  | false => rfl
  | true => rfl

theorem beq_refl (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem beqLit_refl (l : Lit) : beqLit l l = true := by
  show (beqB l.1 l.1 && Nat.beq l.2 l.2) = true
  rw [beqB_refl, beq_refl]
  rfl

theorem beqCl_eq : forall C D : Clause, beqCl C D = true -> C = D := by
  intro C
  induction C with
  | nil =>
    intro D h
    cases D with
    | nil => rfl
    | cons m D => exact Bool.noConfusion h
  | cons l C ih =>
    intro D h
    cases D with
    | nil => exact Bool.noConfusion h
    | cons m D =>
      have h' : (beqLit l m && beqCl C D) = true := h
      rw [beqLit_eq l m (and_l h'), ih D (and_r h')]

/-! ## Truth of clauses through literals -/

theorem mem_true (a : Nat -> Bool) : forall C : Clause, evalClause a C = true ->
    Exists fun l => memL l C = true /\ evalLit a l = true := by
  intro C
  induction C with
  | nil => intro h; exact Bool.noConfusion h
  | cons m C ih =>
    intro h
    have h' : (evalLit a m || evalClause a C) = true := h
    cases e : evalLit a m with
    | true => exact Exists.intro m (And.intro (or_l (beqLit_refl m)) e)
    | false =>
      rw [e] at h'
      cases ih h' with
      | intro l hl => exact Exists.intro l (And.intro (or_r hl.1) hl.2)

theorem of_mem (a : Nat -> Bool) (l : Lit) (hl : evalLit a l = true) :
    forall R : Clause, memL l R = true -> evalClause a R = true := by
  intro R
  induction R with
  | nil => intro h; exact Bool.noConfusion h
  | cons m R ih =>
    intro h
    show (evalLit a m || evalClause a R) = true
    have h' : (beqLit m l || memL l R) = true := h
    cases e : beqLit m l with
    | true =>
      rw [beqLit_eq m l e]
      exact or_l hl
    | false =>
      rw [e] at h'
      exact or_r (ih h')

theorem cnf_mem (a : Nat -> Bool) (C : Clause) : forall F : CNF, evalCNF a F = true -> memC C F = true ->
    evalClause a C = true := by
  intro F
  induction F with
  | nil => intro _ h; exact Bool.noConfusion h
  | cons D F ih =>
    intro hF h
    have hF' : (evalClause a D && evalCNF a F) = true := hF
    have h' : (beqCl D C || memC C F) = true := h
    cases e : beqCl D C with
    | true =>
      rw [(beqCl_eq D C e).symm]
      exact and_l hF'
    | false =>
      rw [e] at h'
      exact ih (and_r hF') h'

/-! ## Resolution -/

/-- R is a resolvent of C1 (holding (true, v)) and C2 (holding (false, v)), with weakening. -/
structure ResOK (C1 C2 : Clause) (v : Nat) (R : Clause) : Prop where
  pos : memL (true, v) C1 = true
  neg : memL (false, v) C2 = true
  keep1 : forall l, memL l C1 = true -> beqLit l (true, v) = false -> memL l R = true
  keep2 : forall l, memL l C2 = true -> beqLit l (false, v) = false -> memL l R = true

theorem res_sound (a : Nat -> Bool) (C1 C2 R : Clause) (v : Nat) (h : ResOK C1 C2 v R)
    (h1 : evalClause a C1 = true) (h2 : evalClause a C2 = true) : evalClause a R = true := by
  cases mem_true a C1 h1 with
  | intro l1 hl1 =>
    cases e1 : beqLit l1 (true, v) with
    | false => exact of_mem a l1 hl1.2 R (h.keep1 l1 hl1.1 e1)
    | true =>
      have hv : a v = true := by
        have t := hl1.2
        rw [beqLit_eq l1 (true, v) e1] at t
        exact t
      cases mem_true a C2 h2 with
      | intro l2 hl2 =>
        cases e2 : beqLit l2 (false, v) with
        | false => exact of_mem a l2 hl2.2 R (h.keep2 l2 hl2.1 e2)
        | true =>
          have t := hl2.2
          rw [beqLit_eq l2 (false, v) e2] at t
          have t' : (!(a v)) = true := t
          rw [hv] at t'
          exact Bool.noConfusion t'

/-- Resolution proofs (trees) of a clause from F. -/
inductive RProof (F : CNF) : Clause -> Type where
  | ax (C : Clause) (h : memC C F = true) : RProof F C
  | res (C1 C2 R : Clause) (v : Nat) (p1 : RProof F C1) (p2 : RProof F C2) (h : ResOK C1 C2 v R) : RProof F R

def RProof.size {F : CNF} : {C : Clause} -> RProof F C -> Nat
  | _, .ax _ _ => 1
  | _, .res _ _ _ _ p1 p2 _ => p1.size + p2.size + 1

theorem sound (F : CNF) (a : Nat -> Bool) (hF : evalCNF a F = true) :
    forall (C : Clause), RProof F C -> evalClause a C = true := by
  intro C p
  induction p with
  | ax C h => exact cnf_mem a C F hF h
  | res C1 C2 R v _ _ h ih1 ih2 => exact res_sound a C1 C2 R v h ih1 ih2

theorem refute_unsat (F : CNF) (p : RProof F []) : Sat F -> False := by
  intro hs
  cases hs with
  | intro a ha =>
    have t := sound F a ha [] p
    exact Bool.noConfusion t

end Found.Pnp62

#print axioms Found.Pnp62.beqB_eq
#print axioms Found.Pnp62.beqLit_eq
#print axioms Found.Pnp62.beqLit_refl
#print axioms Found.Pnp62.beqCl_eq
#print axioms Found.Pnp62.mem_true
#print axioms Found.Pnp62.of_mem
#print axioms Found.Pnp62.cnf_mem
#print axioms Found.Pnp62.res_sound
#print axioms Found.Pnp62.sound
#print axioms Found.Pnp62.refute_unsat
