/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 9. found/Pnp9 -- the whole tableau CNF of a width-W, k-bit local machine,
  with its exact clause count.

  Variables (t, j, b): bit b of cell j at time t. Cell W is the boundary cell: it is the
  left neighbour of cell 0 and the right neighbour of cell W-1, and unit clauses force it
  false at every time. The CNF is the window CNF (Pnp8) of every (t < T, j < W, b < k)
  plus the boundary units. Proved:
    * an assignment satisfies it iff every step obeys the rule and the boundary is false;
    * it has exactly T * (W * (k * 2^(3k))) + (T + 1) * k clauses (each window clause has
      3k + 1 literals) -- polynomial in T and W for a fixed machine.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only.
  CIC dependence: none.
-/
import found.Pnp8

namespace Found.Pnp9

open Found.Pnp8

abbrev V := Nat × (Nat × Nat)

/-! ## Generic facts -/

theorem cnfv_append {α : Type} (s : α -> Bool) (B : List (List (Bool × α))) :
    forall A, cnfv s (A ++ B) = (cnfv s A && cnfv s B) := by
  intro A
  induction A with
  | nil => rfl
  | cons c A ih =>
    show (clv s c && cnfv s (A ++ B)) = ((clv s c && cnfv s A) && cnfv s B)
    rw [ih]
    cases clv s c <;> rfl

theorem and_tt {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx; subst hy; rfl

theorem length_app {β : Type} (B : List β) : forall A : List β, (A ++ B).length = A.length + B.length := by
  intro A
  induction A with
  | nil => exact (Nat.zero_add _).symm
  | cons x A ih =>
    show (A ++ B).length + 1 = (A.length + 1) + B.length
    rw [ih]
    exact (Nat.succ_add _ _).symm

theorem lt_succ_cases (i n : Nat) (h : i < n + 1) : i < n \/ i = n := by
  cases Nat.le_of_lt_succ h with
  | refl => exact Or.inr rfl
  | step h' => exact Or.inl (Nat.lt_succ_of_le h')

/-- Concatenation over i < n. -/
def forR {β : Type} : Nat -> (Nat -> List β) -> List β
  | 0, _ => []
  | n + 1, g => forR n g ++ g n

theorem forR_all {α : Type} (s : α -> Bool) (g : Nat -> List (List (Bool × α))) :
    forall n, (cnfv s (forR n g) = true -> forall i, i < n -> cnfv s (g i) = true) /\
      ((forall i, i < n -> cnfv s (g i) = true) -> cnfv s (forR n g) = true) := by
  intro n
  induction n with
  | zero => exact And.intro (fun _ i hi => False.elim (Nat.not_lt_zero i hi)) (fun _ => rfl)
  | succ n ih =>
    apply And.intro
    · intro h i hi
      have h' : (cnfv s (forR n g) && cnfv s (g n)) = true :=
        (cnfv_append s (g n) (forR n g)).symm.trans h
      exact Or.elim (lt_succ_cases i n hi) (fun hl => ih.1 (and_l h') i hl)
        (fun e => by rw [e]; exact and_r h')
    · intro h
      show cnfv s (forR n g ++ g n) = true
      rw [cnfv_append]
      exact and_tt (ih.2 (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem forR_length {β : Type} (g : Nat -> List β) (m : Nat) (hg : forall i, (g i).length = m) :
    forall n, (forR n g).length = n * m := by
  intro n
  induction n with
  | zero => exact (Nat.zero_mul m).symm
  | succ n ih =>
    show (forR n g ++ g n).length = (n + 1) * m
    rw [length_app, ih, hg n, Nat.succ_mul]

/-! ## Pattern count -/

def pow2 : Nat -> Nat
  | 0 => 1
  | n + 1 => pow2 n + pow2 n

theorem length_mapC (b : Bool) : forall A : List (List Bool), (mapC b A).length = A.length := by
  intro A
  induction A with
  | nil => rfl
  | cons p A ih => exact congrArg (fun t => t + 1) ih

theorem length_allBits : forall n, (allBits n).length = pow2 n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show (mapC false (allBits n) ++ mapC true (allBits n)).length = pow2 n + pow2 n
    rw [length_app, length_mapC, length_mapC, ih]

theorem length_mapCl {α : Type} (ys : List α) (x : α) (d : List Bool -> Bool) :
    forall ps : List (List Bool), (mapCl ys x d ps).length = ps.length := by
  intro ps
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (fun t => t + 1) ih

theorem length_window {α : Type} (ys : List α) (x : α) (d : List Bool -> Bool) (n : Nat) :
    (window ys x d n).length = pow2 n :=
  (length_mapCl ys x d (allBits n)).trans (length_allBits n)

/-! ## The tableau CNF -/

/-- Bits b0, ..., b0+k-1 of cell c at time t. -/
def readV (t c : Nat) : Nat -> Nat -> List V
  | _, 0 => []
  | b, k + 1 => (t, (c, b)) :: readV t c (b + 1) k

def leftIdx (W : Nat) : Nat -> Nat
  | 0 => W
  | j + 1 => j

def nbV (k W t j : Nat) : List V :=
  readV t (leftIdx W j) 0 k ++ (readV t j 0 k ++ readV t (j + 1) 0 k)

theorem length_readV (t c : Nat) : forall k b, (readV t c b k).length = k := by
  intro k
  induction k with
  | zero => intro b; rfl
  | succ k ih => intro b; exact congrArg (fun x => x + 1) (ih (b + 1))

theorem length_nbV (k W t j : Nat) : (nbV k W t j).length = k + (k + k) := by
  show (readV t (leftIdx W j) 0 k ++ (readV t j 0 k ++ readV t (j + 1) 0 k)).length = k + (k + k)
  rw [length_app, length_app, length_readV, length_readV, length_readV]

def windows (delta : List Bool -> Nat -> Bool) (k W T : Nat) : List (List (Bool × V)) :=
  forR T fun t => forR W fun j => forR k fun b =>
    window (nbV k W t j) (t + 1, (j, b)) (fun p => delta p b) (k + (k + k))

def bounds (k W T : Nat) : List (List (Bool × V)) :=
  forR (T + 1) fun t => forR k fun b => [[(false, (t, (W, b)))]]

def tab (delta : List Bool -> Nat -> Bool) (k W T : Nat) : List (List (Bool × V)) :=
  windows delta k W T ++ bounds k W T

/-- The step condition. -/
def Steps (s : V -> Bool) (delta : List Bool -> Nat -> Bool) (k W T : Nat) : Prop :=
  forall t, t < T -> forall j, j < W -> forall b, b < k ->
    s (t + 1, (j, b)) = delta (mapv s (nbV k W t j)) b

/-- The boundary condition. -/
def Bound (s : V -> Bool) (k W T : Nat) : Prop :=
  forall t, t < T + 1 -> forall b, b < k -> s (t, (W, b)) = false

theorem unit_iff (s : V -> Bool) (v : V) : (cnfv s [[(false, v)]] = true -> s v = false) /\
    (s v = false -> cnfv s [[(false, v)]] = true) := by
  apply And.intro
  · intro h
    have h' : ((!(s v) || false) && true) = true := h
    cases hv : s v with
    | false => rfl
    | true => rw [hv] at h'; exact Bool.noConfusion h'
  · intro h
    show ((!(s v) || false) && true) = true
    rw [h]; rfl

theorem windows_iff (s : V -> Bool) (delta : List Bool -> Nat -> Bool) (k W T : Nat) :
    (cnfv s (windows delta k W T) = true -> Steps s delta k W T) /\
    (Steps s delta k W T -> cnfv s (windows delta k W T) = true) := by
  apply And.intro
  · intro h t ht j hj b hb
    have h1 := (forR_all s _ T).1 h t ht
    have h2 := (forR_all s _ W).1 h1 j hj
    have h3 := (forR_all s _ k).1 h2 b hb
    exact (window_iff s (nbV k W t j) (t + 1, (j, b)) (fun p => delta p b) _ (length_nbV k W t j)).1 h3
  · intro h
    exact (forR_all s _ T).2 fun t ht => (forR_all s _ W).2 fun j hj => (forR_all s _ k).2 fun b hb =>
      (window_iff s (nbV k W t j) (t + 1, (j, b)) (fun p => delta p b) _ (length_nbV k W t j)).2
        (h t ht j hj b hb)

theorem bounds_iff (s : V -> Bool) (k W T : Nat) :
    (cnfv s (bounds k W T) = true -> Bound s k W T) /\
    (Bound s k W T -> cnfv s (bounds k W T) = true) := by
  apply And.intro
  · intro h t ht b hb
    exact (unit_iff s _).1 ((forR_all s _ k).1 ((forR_all s _ (T + 1)).1 h t ht) b hb)
  · intro h
    exact (forR_all s _ (T + 1)).2 fun t ht => (forR_all s _ k).2 fun b hb =>
      (unit_iff s _).2 (h t ht b hb)

/-- The tableau CNF holds iff every step obeys the rule and the boundary cell is false. -/
theorem tab_iff (s : V -> Bool) (delta : List Bool -> Nat -> Bool) (k W T : Nat) :
    (cnfv s (tab delta k W T) = true -> Steps s delta k W T /\ Bound s k W T) /\
    (Steps s delta k W T /\ Bound s k W T -> cnfv s (tab delta k W T) = true) := by
  apply And.intro
  · intro h
    have h' : (cnfv s (windows delta k W T) && cnfv s (bounds k W T)) = true :=
      (cnfv_append s _ _).symm.trans h
    exact And.intro ((windows_iff s delta k W T).1 (and_l h')) ((bounds_iff s k W T).1 (and_r h'))
  · intro h
    show cnfv s (windows delta k W T ++ bounds k W T) = true
    rw [cnfv_append]
    exact and_tt ((windows_iff s delta k W T).2 h.1) ((bounds_iff s k W T).2 h.2)

/-- The exact clause count. -/
theorem tab_count (delta : List Bool -> Nat -> Bool) (k W T : Nat) :
    (tab delta k W T).length = T * (W * (k * pow2 (k + (k + k)))) + (T + 1) * k := by
  show (windows delta k W T ++ bounds k W T).length = _
  rw [length_app]
  have hw : (windows delta k W T).length = T * (W * (k * pow2 (k + (k + k)))) :=
    forR_length _ _ (fun t => forR_length _ _ (fun j => forR_length _ _
      (fun b => length_window _ _ _ _) k) W) T
  have hb : (bounds k W T).length = (T + 1) * k :=
    forR_length _ _ (fun t => (forR_length _ 1 (fun b => rfl) k).trans (Nat.mul_one k)) (T + 1)
  rw [hw, hb]

end Found.Pnp9

#print axioms Found.Pnp9.cnfv_append
#print axioms Found.Pnp9.and_tt
#print axioms Found.Pnp9.length_app
#print axioms Found.Pnp9.lt_succ_cases
#print axioms Found.Pnp9.forR_all
#print axioms Found.Pnp9.forR_length
#print axioms Found.Pnp9.length_mapC
#print axioms Found.Pnp9.length_allBits
#print axioms Found.Pnp9.length_mapCl
#print axioms Found.Pnp9.length_window
#print axioms Found.Pnp9.length_readV
#print axioms Found.Pnp9.length_nbV
#print axioms Found.Pnp9.unit_iff
#print axioms Found.Pnp9.windows_iff
#print axioms Found.Pnp9.bounds_iff
#print axioms Found.Pnp9.tab_iff
#print axioms Found.Pnp9.tab_count
