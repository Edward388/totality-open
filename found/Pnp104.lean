/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 104. found/Pnp104 -- the clique-colouring formula (proof complexity ladder, step
  2: cutting planes; the formula of Pudlak 1997).

  For n vertices, clique size k and c colours the variables are
    p(i, j) = i n + j                  (edge from i to j),           i, j < n,
    q(l, i) = n n + (l n + i)          (position l of the clique is i), l < k, i < n,
    r(i, a) = n n + k n + (i c + a)    (vertex i has colour a),      i < n, a < c,
  all below m = n n + k n + n c. Clauses:
    every position has a vertex; no vertex fills two positions l < l'; two positions l < l'
    with vertices i, j force the edge p(i, j); every vertex has a colour; an edge p(i, j)
    forbids colour a at both i and j.
  The edge variables occur positively in the clique part and negatively in the colouring part.
  Proved:
    * mem_app_or, mem_upto, mem_bindUp: membership in the generated lists (by hand);
    * lin_lt: a < A, b < B -> a B + b < A B;
    * pv_lt, qv_lt, rv_lt: every variable is below m;
    * cc_vars: every clause of the formula has its variables below m.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp103

namespace Found.Pnp104

open Found.RootComp (Lit Clause CNF)
open Found.Pnp103 (VarsBelow)
open Found.Pnp98 (add_mul' mul_le_r)

def upto {α : Type} (f : Nat -> α) : Nat -> List α
  | 0 => []
  | k + 1 => f k :: upto f k

def bindUp {α : Type} (g : Nat -> List α) : Nat -> List α
  | 0 => []
  | k + 1 => g k ++ bindUp g k

def pv (n i j : Nat) : Nat := i * n + j
def qv (n l i : Nat) : Nat := n * n + (l * n + i)
def rv (n k c i a : Nat) : Nat := n * n + k * n + (i * c + a)
def mCC (n k c : Nat) : Nat := n * n + k * n + n * c

/-- Position l has some vertex. -/
def qAll (n l : Nat) : Clause := upto (fun i => (true, qv n l i)) n
/-- Vertex i does not fill both l and l'. -/
def qTwo (n l l' i : Nat) : Clause := [(false, qv n l i), (false, qv n l' i)]
/-- Positions l, l' with vertices i, j force the edge (i, j). -/
def qEdge (n l l' i j : Nat) : Clause := [(false, qv n l i), (false, qv n l' j), (true, pv n i j)]
/-- Vertex i has some colour. -/
def rAll (n k c i : Nat) : Clause := upto (fun a => (true, rv n k c i a)) c
/-- An edge (i, j) forbids colour a at both ends. -/
def rEdge (n k c i j a : Nat) : Clause := [(false, pv n i j), (false, rv n k c i a), (false, rv n k c j a)]

/-- Pairs l < l' below k. -/
def pairsK {α : Type} (k : Nat) (g : Nat -> Nat -> List α) : List α :=
  bindUp (fun l' => bindUp (fun l => g l l') l') k

def cliquePart (n k : Nat) : CNF :=
  upto (fun l => qAll n l) k ++
  pairsK k (fun l l' => upto (fun i => qTwo n l l' i) n) ++
  pairsK k (fun l l' => bindUp (fun i => upto (fun j => qEdge n l l' i j) n) n)

def colourPart (n k c : Nat) : CNF :=
  upto (fun i => rAll n k c i) n ++
  bindUp (fun i => bindUp (fun j => upto (fun a => rEdge n k c i j a) c) n) n

def CC (n k c : Nat) : CNF := cliquePart n k ++ colourPart n k c

theorem mem_app_or {α : Type} (x : α) : forall (A B : List α), x ∈ A ++ B -> x ∈ A \/ x ∈ B
  | [], _, h => Or.inr h
  | _ :: A, B, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_or x A B h' with
      | inl a => exact Or.inl (List.Mem.tail _ a)
      | inr b => exact Or.inr b

theorem mem_upto {α : Type} (f : Nat -> α) (x : α) : forall k, x ∈ upto f k -> Exists fun i => i < k /\ x = f i
  | 0, h => by cases h
  | k + 1, h => by
    cases h with
    | head => exact Exists.intro k (And.intro (Nat.lt_succ_self k) rfl)
    | tail _ h' =>
      cases mem_upto f x k h' with
      | intro i hi => exact Exists.intro i (And.intro (Nat.lt_succ_of_lt hi.1) hi.2)

theorem mem_bindUp {α : Type} (g : Nat -> List α) (x : α) : forall k, x ∈ bindUp g k -> Exists fun i => i < k /\ x ∈ g i
  | 0, h => by cases h
  | k + 1, h => by
    cases mem_app_or x (g k) (bindUp g k) h with
    | inl a => exact Exists.intro k (And.intro (Nat.lt_succ_self k) a)
    | inr b =>
      cases mem_bindUp g x k b with
      | intro i hi => exact Exists.intro i (And.intro (Nat.lt_succ_of_lt hi.1) hi.2)

theorem mem_pairsK {α : Type} (k : Nat) (g : Nat -> Nat -> List α) (x : α) (h : x ∈ pairsK k g) :
    Exists fun l => Exists fun l' => l < l' /\ l' < k /\ x ∈ g l l' :=
  match mem_bindUp _ x k h with
  | Exists.intro l' hl' =>
    match mem_bindUp _ x l' hl'.2 with
    | Exists.intro l hl => Exists.intro l (Exists.intro l' (And.intro hl.1 (And.intro hl'.1 hl.2)))

theorem lin_lt (a b A B : Nat) (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have t : a * B + b < a * B + B := Nat.add_lt_add_left hb _
  have e : (a + 1) * B = a * B + B := by rw [add_mul', Nat.one_mul]
  rw [<- e] at t
  exact Nat.lt_of_lt_of_le t (mul_le_r ha B)

theorem pv_lt (n k c i j : Nat) (hi : i < n) (hj : j < n) : pv n i j < mCC n k c :=
  Nat.lt_of_lt_of_le (lin_lt i j n n hi hj) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem qv_lt (n k c l i : Nat) (hl : l < k) (hi : i < n) : qv n l i < mCC n k c := by
  show n * n + (l * n + i) < n * n + k * n + n * c
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (lin_lt l i k n hl hi) _) (Nat.le_add_right _ _)

theorem rv_lt (n k c i a : Nat) (hi : i < n) (ha : a < c) : rv n k c i a < mCC n k c := by
  show n * n + k * n + (i * c + a) < n * n + k * n + n * c
  exact Nat.add_lt_add_left (lin_lt i a n c hi ha) _

theorem vars_upto (m : Nat) (f : Nat -> Lit) : forall k, (forall i, i < k -> (f i).2 < m) -> VarsBelow m (upto f k)
  | 0, _ => True.intro
  | k + 1, h => And.intro (h k (Nat.lt_succ_self k)) (vars_upto m f k (fun i hi => h i (Nat.lt_succ_of_lt hi)))

theorem cc_vars (n k c : Nat) (C : Clause) (hC : C ∈ CC n k c) : VarsBelow (mCC n k c) C := by
  cases mem_app_or C _ _ hC with
  | inl h1 =>
    cases mem_app_or C _ _ h1 with
    | inl h2 =>
      cases mem_app_or C _ _ h2 with
      | inl h3 =>
        cases mem_upto _ C k h3 with
        | intro l hl =>
          rw [hl.2]
          exact vars_upto _ _ n (fun i hi => qv_lt n k c l i hl.1 hi)
      | inr h3 =>
        cases mem_pairsK k _ C h3 with
        | intro l hl =>
          cases hl with
          | intro l' hl' =>
            cases mem_upto _ C n hl'.2.2 with
            | intro i hi =>
              rw [hi.2]
              exact And.intro (qv_lt n k c l i (Nat.lt_trans hl'.1 hl'.2.1) hi.1)
                (And.intro (qv_lt n k c l' i hl'.2.1 hi.1) True.intro)
    | inr h2 =>
      cases mem_pairsK k _ C h2 with
      | intro l hl =>
        cases hl with
        | intro l' hl' =>
          cases mem_bindUp _ C n hl'.2.2 with
          | intro i hi =>
            cases mem_upto _ C n hi.2 with
            | intro j hj =>
              rw [hj.2]
              exact And.intro (qv_lt n k c l i (Nat.lt_trans hl'.1 hl'.2.1) hi.1)
                (And.intro (qv_lt n k c l' j hl'.2.1 hj.1) (And.intro (pv_lt n k c i j hi.1 hj.1) True.intro))
  | inr h1 =>
    cases mem_app_or C _ _ h1 with
    | inl h2 =>
      cases mem_upto _ C n h2 with
      | intro i hi =>
        rw [hi.2]
        exact vars_upto _ _ c (fun a ha => rv_lt n k c i a hi.1 ha)
    | inr h2 =>
      cases mem_bindUp _ C n h2 with
      | intro i hi =>
        cases mem_bindUp _ C n hi.2 with
        | intro j hj =>
          cases mem_upto _ C c hj.2 with
          | intro a ha =>
            rw [ha.2]
            exact And.intro (pv_lt n k c i j hi.1 hj.1)
              (And.intro (rv_lt n k c i a hi.1 ha.1) (And.intro (rv_lt n k c j a hj.1 ha.1) True.intro))

end Found.Pnp104

#print axioms Found.Pnp104.mem_app_or
#print axioms Found.Pnp104.mem_upto
#print axioms Found.Pnp104.mem_bindUp
#print axioms Found.Pnp104.mem_pairsK
#print axioms Found.Pnp104.lin_lt
#print axioms Found.Pnp104.pv_lt
#print axioms Found.Pnp104.qv_lt
#print axioms Found.Pnp104.rv_lt
#print axioms Found.Pnp104.vars_upto
#print axioms Found.Pnp104.cc_vars
