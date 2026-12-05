/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 163. found/Owf163 -- bookkeeping of empty registers (T332L, the prediction law, 1).

  ZeroB x l: every register not named in the list l is empty.  For concrete l and j the side
  condition allNe j l = true is closed by rfl.
    * an_cons, allNe_mem, allNe_sub: the list facts;
    * zb_sub: a larger list keeps ZeroB;
    * zb_frame1, zb_frame2: a step that changes at most r (and s) keeps ZeroB of r (:: s) :: l;
    * zb_clear: an empty register can be dropped from the list;
    * zb_at: read off one empty register.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf162

namespace Found.Owf163

def allNe (i : Nat) : List Nat -> Bool
  | [] => true
  | a :: l => cond (Nat.beq i a) false (allNe i l)

def memB (a : Nat) : List Nat -> Bool
  | [] => false
  | b :: l => cond (Nat.beq a b) true (memB a l)

def subB (l l' : List Nat) : Bool :=
  match l with
  | [] => true
  | a :: l => cond (memB a l') (subB l l') false

def ZeroB (x : Nat -> List Bool) (l : List Nat) : Prop := forall i, allNe i l = true -> x i = []

theorem an_cons (i a : Nat) (l : List Nat) (h : allNe i (a :: l) = true) : Nat.beq i a = false /\ allNe i l = true := by
  cases e : Nat.beq i a with
  | true =>
    have h' : cond (Nat.beq i a) false (allNe i l) = true := h
    rw [e] at h'
    cases h'
  | false =>
    have h' : cond (Nat.beq i a) false (allNe i l) = true := h
    rw [e] at h'
    exact And.intro rfl h'

theorem allNe_mem (i a : Nat) : forall l : List Nat, memB a l = true -> allNe i l = true -> Nat.beq i a = false
  | [], h, _ => by cases h
  | b :: l, hm, ha => by
    have c := an_cons i b l ha
    cases e : Nat.beq a b with
    | true =>
      rw [Found.Pnp2.beq_eq a b e]
      exact c.1
    | false =>
      have hm' : cond (Nat.beq a b) true (memB a l) = true := hm
      rw [e] at hm'
      exact allNe_mem i a l hm' c.2

theorem allNe_sub (i : Nat) (l' : List Nat) (hi : allNe i l' = true) : forall l : List Nat, subB l l' = true -> allNe i l = true
  | [], _ => rfl
  | a :: l, h => by
    cases e : memB a l' with
    | false =>
      have h' : cond (memB a l') (subB l l') false = true := h
      rw [e] at h'
      cases h'
    | true =>
      have h' : cond (memB a l') (subB l l') false = true := h
      rw [e] at h'
      show cond (Nat.beq i a) false (allNe i l) = true
      rw [allNe_mem i a l' e hi]
      exact allNe_sub i l' hi l h'

theorem zb_sub (x : Nat -> List Bool) (l l' : List Nat) (hz : ZeroB x l) (h : subB l l' = true) : ZeroB x l' :=
  fun i hi => hz i (allNe_sub i l' hi l h)

theorem zb_frame1 (x y : Nat -> List Bool) (r : Nat) (l : List Nat) (hz : ZeroB x l)
    (hf : forall i, Nat.beq i r = false -> y i = x i) : ZeroB y (r :: l) := fun i hi =>
  have c := an_cons i r l hi
  (hf i c.1).trans (hz i c.2)

theorem zb_frame2 (x y : Nat -> List Bool) (r s : Nat) (l : List Nat) (hz : ZeroB x l)
    (hf : forall i, Nat.beq i r = false -> Nat.beq i s = false -> y i = x i) : ZeroB y (r :: s :: l) := fun i hi =>
  have c := an_cons i r _ hi
  have d := an_cons i s l c.2
  (hf i c.1 d.1).trans (hz i d.2)

theorem zb_frame3 (x y : Nat -> List Bool) (r s t : Nat) (l : List Nat) (hz : ZeroB x l)
    (hf : forall i, Nat.beq i r = false -> Nat.beq i s = false -> Nat.beq i t = false -> y i = x i) :
    ZeroB y (r :: s :: t :: l) := fun i hi =>
  have c := an_cons i r _ hi
  have d := an_cons i s _ c.2
  have e := an_cons i t l d.2
  (hf i c.1 d.1 e.1).trans (hz i e.2)

theorem zb_clear (x : Nat -> List Bool) (r : Nat) (l : List Nat) (hz : ZeroB x (r :: l)) (hr : x r = []) : ZeroB x l := by
  intro i hi
  cases e : Nat.beq i r with
  | true => rw [Found.Pnp2.beq_eq i r e]; exact hr
  | false =>
    apply hz i
    show cond (Nat.beq i r) false (allNe i l) = true
    rw [e]
    exact hi

theorem zb_at (x : Nat -> List Bool) (l : List Nat) (hz : ZeroB x l) (j : Nat) (h : allNe j l = true) : x j = [] := hz j h

end Found.Owf163

#print axioms Found.Owf163.an_cons
#print axioms Found.Owf163.allNe_mem
#print axioms Found.Owf163.allNe_sub
#print axioms Found.Owf163.zb_sub
#print axioms Found.Owf163.zb_frame1
#print axioms Found.Owf163.zb_frame2
#print axioms Found.Owf163.zb_frame3
#print axioms Found.Owf163.zb_clear
#print axioms Found.Owf163.zb_at
