/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 189. found/Pnp189 -- parities of edge assignments on a graph (first tools for the
  Tseitin width lower bound of Ben-Sasson--Wigderson).

    * bx: exclusive or, with its laws (bx_comm, bx_assoc, bx_and, bx_self);
    * a graph is a list of edges; edge j carries variable j; parL a u 0 E: the parity at the
      vertex u of the edges set by a; par_lin: parity is linear in a;
    * par_one: the parity of the single edge j at u is "u is an end of edge j";
    * Walk E v js t: js is a walk from v to t; par_walk: on a loop-free graph, flipping the
      edges of a walk changes the parity exactly at its two ends.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp188

namespace Found.Pnp189

def bx : Bool -> Bool -> Bool
  | true, b => !b
  | false, b => b

theorem bx_comm (a b : Bool) : bx a b = bx b a := by
  cases a <;> cases b <;> rfl

theorem bx_assoc (a b c : Bool) : bx (bx a b) c = bx a (bx b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bx_and (a b c : Bool) : (bx a b && c) = bx (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bx_self (a : Bool) : bx a a = false := by
  cases a <;> rfl

theorem bx_false (a : Bool) : bx a false = a := by
  cases a <;> rfl

theorem bx_swap4 (a b c d : Bool) : bx (bx a b) (bx c d) = bx (bx a c) (bx b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

abbrev Edges := List (Nat × Nat)

def incB (u : Nat) (e : Nat × Nat) : Bool := Nat.beq e.1 u || Nat.beq e.2 u

def parL (a : Nat -> Bool) (u : Nat) : Nat -> Edges -> Bool
  | _, [] => false
  | k, e :: E => bx (a k && incB u e) (parL a u (k + 1) E)

theorem par_lin (a b : Nat -> Bool) (u : Nat) : forall (E : Edges) (k : Nat),
    parL (fun i => bx (a i) (b i)) u k E = bx (parL a u k E) (parL b u k E)
  | [], _ => rfl
  | e :: E, k => by
    show bx (bx (a k) (b k) && incB u e) (parL (fun i => bx (a i) (b i)) u (k + 1) E) =
      bx (bx (a k && incB u e) (parL a u (k + 1) E)) (bx (b k && incB u e) (parL b u (k + 1) E))
    rw [par_lin a b u E (k + 1), bx_and, bx_swap4]

def ind (j : Nat) : Nat -> Bool := fun i => Nat.beq i j

def edgeAt : Edges -> Nat -> Option (Nat × Nat)
  | [], _ => none
  | e :: _, 0 => some e
  | _ :: E, j + 1 => edgeAt E j

theorem beq_ne (a b : Nat) (h : Not (a = b)) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Found.Pnp2.beq_eq a b e) h

theorem par_ind_lt (j u : Nat) : forall (E : Edges) (k : Nat), j < k -> parL (ind j) u k E = false
  | [], _, _ => rfl
  | e :: E, k, h => by
    show bx (Nat.beq k j && incB u e) (parL (ind j) u (k + 1) E) = false
    rw [beq_ne k j (fun t => Nat.lt_irrefl j (t ▸ h)), par_ind_lt j u E (k + 1) (Nat.lt_succ_of_lt h)]
    rfl

theorem par_one (u : Nat) : forall (E : Edges) (j k : Nat) (e : Nat × Nat), edgeAt E j = some e ->
    parL (ind (k + j)) u k E = incB u e
  | [], _, _, _, h => by cases h
  | x :: E, 0, k, e, h => by
    have hx : x = e := Option.some.inj h
    show bx (Nat.beq k (k + 0) && incB u x) (parL (ind (k + 0)) u (k + 1) E) = incB u e
    rw [Nat.add_zero, Found.Pnp62.beq_refl, par_ind_lt k u E (k + 1) (Nat.lt_succ_self k), hx]
    cases incB u e <;> rfl
  | x :: E, j + 1, k, e, h => by
    show bx (Nat.beq k (k + (j + 1)) && incB u x) (parL (ind (k + (j + 1))) u (k + 1) E) = incB u e
    have ne : Not (k = k + (j + 1)) := fun t =>
      Nat.lt_irrefl k (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right k j)) (Nat.le_of_eq t.symm))
    have e2 : k + (j + 1) = (k + 1) + j := by rw [Nat.add_succ, Nat.succ_add]
    rw [beq_ne _ _ ne, e2, par_one u E j (k + 1) e h]
    rfl

/-- Walks along the edges. -/
inductive Walk (E : Edges) : Nat -> List Nat -> Nat -> Prop where
  | nil (v : Nat) : Walk E v [] v
  | cons (v v' t j : Nat) (js : List Nat) (he : edgeAt E j = some (v, v') \/ edgeAt E j = some (v', v))
      (w : Walk E v' js t) : Walk E v (j :: js) t

def indW : List Nat -> Nat -> Bool
  | [] => fun _ => false
  | j :: js => fun i => bx (ind j i) (indW js i)

def NoLoop (E : Edges) : Prop := forall j x y, edgeAt E j = some (x, y) -> Not (x = y)

theorem par_zero (u : Nat) : forall (E : Edges) (k : Nat), parL (fun _ => false) u k E = false
  | [], _ => rfl
  | _ :: E, k => by
    show bx (false && _) (parL (fun _ => false) u (k + 1) E) = false
    rw [par_zero u E (k + 1)]
    rfl

theorem inc_pair (u x y : Nat) (h : Not (x = y)) : incB u (x, y) = bx (Nat.beq x u) (Nat.beq y u) := by
  show (Nat.beq x u || Nat.beq y u) = bx (Nat.beq x u) (Nat.beq y u)
  cases ex : Nat.beq x u with
  | false => rfl
  | true =>
    cases ey : Nat.beq y u with
    | false => rfl
    | true =>
      rw [Found.Pnp2.beq_eq x u ex, Found.Pnp2.beq_eq y u ey] at h
      exact absurd rfl h

theorem inc_swap (u x y : Nat) : incB u (y, x) = incB u (x, y) := by
  show (Nat.beq y u || Nat.beq x u) = (Nat.beq x u || Nat.beq y u)
  cases Nat.beq y u <;> cases Nat.beq x u <;> rfl

/-- Flipping the edges of a walk changes the parity exactly at its ends. -/
theorem par_walk (E : Edges) (hE : NoLoop E) (u : Nat) : forall (v : Nat) (js : List Nat) (t : Nat),
    Walk E v js t -> parL (indW js) u 0 E = bx (Nat.beq v u) (Nat.beq t u) := by
  intro v js t w
  induction w with
  | nil v =>
    show parL (fun _ => false) u 0 E = bx (Nat.beq v u) (Nat.beq v u)
    rw [par_zero, bx_self]
  | cons v v' t j js he _ ih =>
    show parL (fun i => bx (ind j i) (indW js i)) u 0 E = _
    rw [par_lin, ih]
    have h1 : parL (ind j) u 0 E = bx (Nat.beq v u) (Nat.beq v' u) := by
      have t0 : parL (ind (0 + j)) u 0 E = parL (ind j) u 0 E := by rw [Nat.zero_add]
      cases he with
      | inl h =>
        rw [← t0, par_one u E j 0 _ h, inc_pair u v v' (hE j v v' h)]
      | inr h =>
        rw [← t0, par_one u E j 0 _ h, inc_swap, inc_pair u v v' (fun e => hE j v' v h e.symm)]
    rw [h1, bx_assoc, ← bx_assoc (Nat.beq v' u), bx_self]
    cases Nat.beq t u <;> rfl

end Found.Pnp189

#print axioms Found.Pnp189.bx_comm
#print axioms Found.Pnp189.bx_assoc
#print axioms Found.Pnp189.bx_and
#print axioms Found.Pnp189.bx_self
#print axioms Found.Pnp189.bx_false
#print axioms Found.Pnp189.bx_swap4
#print axioms Found.Pnp189.par_lin
#print axioms Found.Pnp189.beq_ne
#print axioms Found.Pnp189.par_ind_lt
#print axioms Found.Pnp189.par_one
#print axioms Found.Pnp189.par_zero
#print axioms Found.Pnp189.inc_pair
#print axioms Found.Pnp189.inc_swap
#print axioms Found.Pnp189.par_walk
