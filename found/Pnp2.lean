/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 2. found/Pnp2 -- leaves of a formula versus the variables it depends on.

  Tool result (exact-size side; not used for the main conclusion):
    * the variable list of a formula; mentions i F = memb i (vars F);
    * pigeonhole: a list that contains every i < n has length at least n
      (by erasing one occurrence of n, structural recursion only);
    * leaves = gates + 1, and the variable list is not longer than the leaves;
    * hence a formula for a function that depends on every variable i < n has at least
      n - 1 binary gates: n <= gates F + 1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1

namespace Found.Pnp2

open Found.Pnp1

/-! ## Nat.beq -/

theorem beq_eq : forall a b : Nat, Nat.beq a b = true -> a = b := by
  intro a
  induction a with
  | zero => intro b h; cases b with
    | zero => rfl
    | succ b => exact Bool.noConfusion h
  | succ a ih => intro b h; cases b with
    | zero => exact Bool.noConfusion h
    | succ b => exact congrArg Nat.succ (ih b h)

theorem beq_false_of_ne (a b : Nat) (hne : a = b -> False) : Nat.beq a b = false := by
  cases h : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (hne (beq_eq a b h))

/-! ## Membership and erasure -/

def memb (i : Nat) : List Nat -> Bool
  | [] => false
  | j :: l => Nat.beq i j || memb i l

def pick : Bool -> List Nat -> List Nat -> List Nat
  | true, a, _ => a
  | false, _, b => b

def erase (n : Nat) : List Nat -> List Nat
  | [] => []
  | j :: l => pick (Nat.beq n j) l (j :: erase n l)

theorem erase_length (n : Nat) : forall L : List Nat, memb n L = true ->
    (erase n L).length + 1 = L.length := by
  intro L
  induction L with
  | nil => intro h; exact Bool.noConfusion h
  | cons j l ih =>
    intro h
    have h' : (Nat.beq n j || memb n l) = true := h
    show (pick (Nat.beq n j) l (j :: erase n l)).length + 1 = l.length + 1
    cases hb : Nat.beq n j with
    | true => rfl
    | false =>
      rw [hb] at h'
      exact congrArg (fun t => t + 1) (ih h')

theorem memb_erase (n i : Nat) (hni : Nat.beq n i = false) :
    forall L : List Nat, memb i L = true -> memb i (erase n L) = true := by
  intro L
  induction L with
  | nil => intro h; exact h
  | cons j l ih =>
    intro h
    have h' : (Nat.beq i j || memb i l) = true := h
    show memb i (pick (Nat.beq n j) l (j :: erase n l)) = true
    cases hb : Nat.beq n j with
    | true =>
      cases hij : Nat.beq i j with
      | true =>
        have e1 : i = j := beq_eq i j hij
        have e3 : Nat.beq n i = true := by rw [e1]; exact hb
        exact Bool.noConfusion (hni.symm.trans e3)
      | false =>
        rw [hij] at h'
        exact h'
    | false =>
      show (Nat.beq i j || memb i (erase n l)) = true
      cases hij : Nat.beq i j with
      | true => rfl
      | false =>
        rw [hij] at h'
        exact ih h'

/-- Pigeonhole: a list containing every i < n has length at least n. -/
theorem length_ge : forall (n : Nat) (L : List Nat),
    (forall i, i < n -> memb i L = true) -> n <= L.length := by
  intro n
  induction n with
  | zero => intro L _; exact Nat.zero_le _
  | succ n ih =>
    intro L h
    have hn : memb n L = true := h n (Nat.lt_succ_self n)
    have h2 : forall i, i < n -> memb i (erase n L) = true := fun i hi =>
      memb_erase n i (beq_false_of_ne n i (fun e => Nat.ne_of_lt hi e.symm)) L
        (h i (Nat.lt_succ_of_lt hi))
    have h3 : n + 1 <= (erase n L).length + 1 := Nat.succ_le_succ (ih (erase n L) h2)
    rw [erase_length n L hn] at h3
    exact h3

/-! ## Variables and leaves of a formula -/

def vars : Fm -> List Nat
  | .var i => [i]
  | .cst _ => []
  | .neg f => vars f
  | .and f g => vars f ++ vars g
  | .or f g => vars f ++ vars g

def leaves : Fm -> Nat
  | .var _ => 1
  | .cst _ => 1
  | .neg f => leaves f
  | .and f g => leaves f + leaves g
  | .or f g => leaves f + leaves g

theorem or_assoc' (x y z : Bool) : ((x || y) || z) = (x || (y || z)) := by
  cases x <;> rfl

theorem memb_append (i : Nat) (l2 : List Nat) : forall l1 : List Nat,
    memb i (l1 ++ l2) = (memb i l1 || memb i l2) := by
  intro l1
  induction l1 with
  | nil => rfl
  | cons j l ih =>
    show (Nat.beq i j || memb i (l ++ l2)) = ((Nat.beq i j || memb i l) || memb i l2)
    rw [ih, or_assoc']

theorem or_false_r' (x : Bool) : (x || false) = x := by cases x <;> rfl

theorem mentions_memb (i : Nat) : forall F : Fm, mentions i F = memb i (vars F) := by
  intro F
  induction F with
  | var j => exact (or_false_r' (Nat.beq i j)).symm
  | cst _ => rfl
  | neg f ih => exact ih
  | and f g ihf ihg =>
    show (mentions i f || mentions i g) = memb i (vars f ++ vars g)
    rw [memb_append, ihf, ihg]
  | or f g ihf ihg =>
    show (mentions i f || mentions i g) = memb i (vars f ++ vars g)
    rw [memb_append, ihf, ihg]

theorem length_append' (l2 : List Nat) : forall l1 : List Nat,
    (l1 ++ l2).length = l1.length + l2.length := by
  intro l1
  induction l1 with
  | nil => exact (Nat.zero_add _).symm
  | cons j l ih =>
    show (l ++ l2).length + 1 = (l.length + 1) + l2.length
    rw [ih]
    exact (Nat.succ_add _ _).symm

theorem vars_le_leaves : forall F : Fm, (vars F).length <= leaves F := by
  intro F
  induction F with
  | var _ => exact Nat.le_refl 1
  | cst _ => exact Nat.zero_le 1
  | neg f ih => exact ih
  | and f g ihf ihg =>
    show (vars f ++ vars g).length <= leaves f + leaves g
    rw [length_append']
    exact Nat.add_le_add ihf ihg
  | or f g ihf ihg =>
    show (vars f ++ vars g).length <= leaves f + leaves g
    rw [length_append']
    exact Nat.add_le_add ihf ihg

theorem leaf_step (x y : Nat) : (x + 1) + (y + 1) = (x + y + 1) + 1 :=
  congrArg Nat.succ (Nat.succ_add x y)

theorem leaves_gates : forall F : Fm, leaves F = gates F + 1 := by
  intro F
  induction F with
  | var _ => rfl
  | cst _ => rfl
  | neg f ih => exact ih
  | and f g ihf ihg =>
    show leaves f + leaves g = (gates f + gates g + 1) + 1
    rw [ihf, ihg]
    exact leaf_step _ _
  | or f g ihf ihg =>
    show leaves f + leaves g = (gates f + gates g + 1) + 1
    rw [ihf, ihg]
    exact leaf_step _ _

/-- A formula for a function that depends on every variable i < n has at least n - 1
binary gates. -/
theorem gates_lower (n : Nat) (g : (Nat -> Bool) -> Bool) (F : Fm)
    (hF : forall a, ev a F = g a) (hd : forall i, i < n -> Depends i g) :
    n <= gates F + 1 := by
  have h1 : forall i, i < n -> memb i (vars F) = true := fun i hi =>
    (mentions_memb i F).symm.trans (mentions_of_depends i g F hF (hd i hi))
  have h2 : n <= (vars F).length := length_ge n (vars F) h1
  have h3 : n <= leaves F := Nat.le_trans h2 (vars_le_leaves F)
  rw [leaves_gates] at h3
  exact h3

end Found.Pnp2

#print axioms Found.Pnp2.beq_eq
#print axioms Found.Pnp2.beq_false_of_ne
#print axioms Found.Pnp2.erase_length
#print axioms Found.Pnp2.memb_erase
#print axioms Found.Pnp2.length_ge
#print axioms Found.Pnp2.or_assoc'
#print axioms Found.Pnp2.memb_append
#print axioms Found.Pnp2.or_false_r'
#print axioms Found.Pnp2.mentions_memb
#print axioms Found.Pnp2.length_append'
#print axioms Found.Pnp2.vars_le_leaves
#print axioms Found.Pnp2.leaf_step
#print axioms Found.Pnp2.leaves_gates
#print axioms Found.Pnp2.gates_lower
