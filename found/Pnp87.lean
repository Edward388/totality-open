/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 87. found/Pnp87 -- assignments from pigeon maps, and the pigeonhole formula
  under them (proof complexity ladder, step 1: general resolution; PNP_MAP.md).

  A pigeon map g sends a pigeon i to some hole or to none; asgP n g gives x(i, j) = true
  exactly when g i = some j (Pnp66 findIJ decodes a variable; other variables are false).
  These are the assignments of the Haken / Beame--Pitassi argument (critical assignments are
  the maps that are injective and send all pigeons but one). Proved:
    * asg_var: asgP n g (var n i j) = optEq (g i) j for i < n + 1, j < n;
    * evalCNF_app: evaluation of an appended CNF;
    * pcl_true, pcl_false: the clause of pigeon i holds iff g i is some hole below n;
    * holes_true: an injective map satisfies every hole clause of PHP(n + 1, n).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp66

namespace Found.Pnp87

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF)
open Found.Pnp65 (var var_inj)
open Found.Pnp66 (pcl pigeons hcl holesJ holes PHP findIJ findIJ_some findIJ_none)

def optEq : Option Nat -> Nat -> Bool
  | none, _ => false
  | some a, j => Nat.beq a j

def decA (g : Nat -> Option Nat) : Option (Nat × Nat) -> Bool
  | none => false
  | some p => optEq (g p.1) p.2

def asgP (n : Nat) (g : Nat -> Option Nat) (v : Nat) : Bool := decA g (findIJ n v (n + 1))

theorem asg_var (n : Nat) (g : Nat -> Option Nat) (i j : Nat) (hi : i < n + 1) (hj : j < n) :
    asgP n g (var n i j) = optEq (g i) j := by
  show decA g (findIJ n (var n i j) (n + 1)) = optEq (g i) j
  cases e : findIJ n (var n i j) (n + 1) with
  | none =>
    have t := findIJ_none n _ (n + 1) e i j hi hj
    rw [Found.Pnp62.beq_refl] at t
    exact Bool.noConfusion t
  | some p =>
    cases p with
    | mk i' j' =>
      have t := findIJ_some n _ (n + 1) i' j' e
      have u := var_inj n i' i j' j t.2.1 hj t.2.2
      show optEq (g i') j' = optEq (g i) j
      rw [u.1, u.2]

theorem optEq_some (a j : Nat) (h : optEq (some a) j = true) : a = j := Found.Pnp2.beq_eq a j h

theorem optEq_of (o : Option Nat) (j : Nat) (h : o = some j) : optEq o j = true := by
  rw [h]; exact Found.Pnp62.beq_refl j

theorem evalCNF_app (a : Nat -> Bool) : forall F G : CNF, evalCNF a (F ++ G) = (evalCNF a F && evalCNF a G)
  | [], _ => rfl
  | C :: F, G => by
    show (evalClause a C && evalCNF a (F ++ G)) = ((evalClause a C && evalCNF a F) && evalCNF a G)
    rw [evalCNF_app a F G]
    cases evalClause a C with
    | false => rfl
    | true => rfl

theorem and_true' {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl

theorem pcl_true (n : Nat) (g : Nat -> Option Nat) (i : Nat) (hi : i < n + 1) (j : Nat) (hgi : g i = some j) :
    forall k, j < k -> k <= n -> evalClause (asgP n g) (pcl n i k) = true := by
  intro k
  induction k with
  | zero => intro h; exact absurd h (Nat.not_lt_zero j)
  | succ k ih =>
    intro hjk hkn
    show (evalLit (asgP n g) (true, var n i k) || evalClause (asgP n g) (pcl n i k)) = true
    cases Nat.lt_or_ge j k with
    | inl h => exact Found.Pnp62.or_r (ih h (Nat.le_of_succ_le hkn))
    | inr h =>
      have ejk : j = k := Nat.le_antisymm (Nat.le_of_lt_succ hjk) h
      apply Found.Pnp62.or_l
      show asgP n g (var n i k) = true
      rw [asg_var n g i k hi hkn, ← ejk]
      exact optEq_of _ j hgi

theorem pcl_false (n : Nat) (g : Nat -> Option Nat) (i : Nat) (hi : i < n + 1) (hgi : g i = none) :
    forall k, k <= n -> evalClause (asgP n g) (pcl n i k) = false := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hkn
    show (evalLit (asgP n g) (true, var n i k) || evalClause (asgP n g) (pcl n i k)) = false
    have e : evalLit (asgP n g) (true, var n i k) = false := by
      show asgP n g (var n i k) = false
      rw [asg_var n g i k hi hkn, hgi]
      rfl
    rw [e, ih (Nat.le_of_succ_le hkn)]
    rfl

/-- g is injective on pigeons below n + 1. -/
def Inj (n : Nat) (g : Nat -> Option Nat) : Prop :=
  forall i i' j, i < n + 1 -> i' < n + 1 -> g i = some j -> g i' = some j -> i = i'

theorem not_both (n : Nat) (g : Nat -> Option Nat) (hg : Inj n g) (i' i j : Nat) (hi' : i' < i) (hi : i < n + 1)
    (hj : j < n) : ((!asgP n g (var n i' j)) || (!asgP n g (var n i j))) = true := by
  rw [asg_var n g i' j (Nat.lt_trans hi' hi) hj, asg_var n g i j hi hj]
  cases e1 : optEq (g i') j with
  | false => rfl
  | true =>
    cases e2 : optEq (g i) j with
    | false => rfl
    | true =>
      have s1 : g i' = some j := by
        cases h : g i' with
        | none => rw [h] at e1; exact Bool.noConfusion e1
        | some a => rw [h] at e1; rw [optEq_some a j e1]
      have s2 : g i = some j := by
        cases h : g i with
        | none => rw [h] at e2; exact Bool.noConfusion e2
        | some a => rw [h] at e2; rw [optEq_some a j e2]
      have ee := hg i' i j (Nat.lt_trans hi' hi) hi s1 s2
      rw [ee] at hi'
      exact absurd hi' (Nat.lt_irrefl i)

theorem hcl_true (n : Nat) (g : Nat -> Option Nat) (hg : Inj n g) (j i : Nat) (hi : i < n + 1) (hj : j < n) :
    forall i', i' <= i -> evalCNF (asgP n g) (hcl n j i i') = true := by
  intro i'
  induction i' with
  | zero => intro _; rfl
  | succ i' ih =>
    intro h
    show (evalClause (asgP n g) [(false, var n i' j), (false, var n i j)] && evalCNF (asgP n g) (hcl n j i i')) = true
    refine and_true' ?_ (ih (Nat.le_of_succ_le h))
    show ((!asgP n g (var n i' j)) || ((!asgP n g (var n i j)) || false)) = true
    have t := not_both n g hg i' i j h hi hj
    cases e : (!asgP n g (var n i j)) with
    | true => rw [e] at t; cases (!asgP n g (var n i' j)) <;> rfl
    | false =>
      rw [e] at t
      revert t
      cases (!asgP n g (var n i' j)) <;> intro t <;> first | rfl | exact t

theorem holesJ_true (n : Nat) (g : Nat -> Option Nat) (hg : Inj n g) (j : Nat) (hj : j < n) :
    forall i, i <= n + 1 -> evalCNF (asgP n g) (holesJ n j i) = true := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    show evalCNF (asgP n g) (hcl n j i i ++ holesJ n j i) = true
    rw [evalCNF_app]
    exact and_true' (hcl_true n g hg j i h hj i (Nat.le_refl i)) (ih (Nat.le_of_succ_le h))

theorem holes_true (n : Nat) (g : Nat -> Option Nat) (hg : Inj n g) :
    forall k, k <= n -> evalCNF (asgP n g) (holes n k) = true := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    show evalCNF (asgP n g) (holesJ n k (n + 1) ++ holes n k) = true
    rw [evalCNF_app]
    exact and_true' (holesJ_true n g hg k h (n + 1) (Nat.le_refl _)) (ih (Nat.le_of_succ_le h))

end Found.Pnp87

#print axioms Found.Pnp87.asg_var
#print axioms Found.Pnp87.optEq_some
#print axioms Found.Pnp87.optEq_of
#print axioms Found.Pnp87.evalCNF_app
#print axioms Found.Pnp87.and_true'
#print axioms Found.Pnp87.pcl_true
#print axioms Found.Pnp87.pcl_false
#print axioms Found.Pnp87.not_both
#print axioms Found.Pnp87.hcl_true
#print axioms Found.Pnp87.holesJ_true
#print axioms Found.Pnp87.holes_true
