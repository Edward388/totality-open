/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 6. found/Pnp6 -- the tableau step of Cook-Levin for a local machine.

  A one-bit cellular automaton on the cells 0, 1, 2, ... (the cell left of 0 reads false)
  with a local rule given as a formula over the variables 0 (left), 1 (self), 2 (right).
    * substitution of formulas for variables, and its evaluation law;
    * the tableau formula of cell j at time t: evaluating it on the initial cells gives the
      cell after t steps;
    * pinning input cells to constants: acceptance with some certificate in the free cells
      is satisfiability of the pinned tableau formula (with Pnp5: of a CNF).
  Open (PNP_MAP.md): multi-bit cells (Turing machines as automata), and the size count
  with shared subformulas. It relativizes (a tool). Written with ASCII forms only.
  CIC dependence: none.
-/
import found.Pnp1

namespace Found.Pnp6

open Found.Pnp1

/-! ## Substitution -/

def subst (s : Nat -> Fm) : Fm -> Fm
  | .var i => s i
  | .cst b => .cst b
  | .neg f => .neg (subst s f)
  | .and f g => .and (subst s f) (subst s g)
  | .or f g => .or (subst s f) (subst s g)

theorem ev_subst (a : Nat -> Bool) (s : Nat -> Fm) :
    forall F : Fm, ev a (subst s F) = ev (fun i => ev a (s i)) F := by
  intro F
  induction F with
  | var i => rfl
  | cst b => rfl
  | neg f ih => exact congrArg (fun t => !t) ih
  | and f g ihf ihg =>
    show (ev a (subst s f) && ev a (subst s g)) = _
    rw [ihf, ihg]; rfl
  | or f g ihf ihg =>
    show (ev a (subst s f) || ev a (subst s g)) = _
    rw [ihf, ihg]; rfl

/-! ## The automaton -/

def left (c : Nat -> Bool) : Nat -> Bool
  | 0 => false
  | j + 1 => c j

/-- The neighbourhood of cell j as an assignment of the variables 0, 1, 2. -/
def nbr (c : Nat -> Bool) (j : Nat) : Nat -> Bool
  | 0 => left c j
  | 1 => c j
  | 2 => c (j + 1)
  | _ + 3 => false

def step (r : Fm) (c : Nat -> Bool) : Nat -> Bool := fun j => ev (nbr c j) r

def run (r : Fm) : Nat -> (Nat -> Bool) -> Nat -> Bool
  | 0, c => c
  | t + 1, c => step r (run r t c)

/-! ## The tableau -/

def leftF (prev : Nat -> Fm) : Nat -> Fm
  | 0 => .cst false
  | j + 1 => prev j

def nbrF (prev : Nat -> Fm) (j : Nat) : Nat -> Fm
  | 0 => leftF prev j
  | 1 => prev j
  | 2 => prev (j + 1)
  | _ + 3 => .cst false

/-- The formula of cell j at time t, over the initial cells. -/
def cellF (r : Fm) : Nat -> Nat -> Fm
  | 0, j => .var j
  | t + 1, j => subst (nbrF (cellF r t) j) r

/-- Evaluation depends only on the values of the variables (pointwise; no funext). -/
theorem ev_ext (a b : Nat -> Bool) (h : forall i, a i = b i) : forall F : Fm, ev a F = ev b F := by
  intro F
  induction F with
  | var i => exact h i
  | cst _ => rfl
  | neg f ih => exact congrArg (fun t => !t) ih
  | and f g ihf ihg =>
    show (ev a f && ev a g) = (ev b f && ev b g)
    rw [ihf, ihg]
  | or f g ihf ihg =>
    show (ev a f || ev a g) = (ev b f || ev b g)
    rw [ihf, ihg]

theorem ev_nbrF (a : Nat -> Bool) (prev : Nat -> Fm) (c : Nat -> Bool)
    (h : forall j, ev a (prev j) = c j) (j : Nat) :
    forall i, ev a (nbrF prev j i) = nbr c j i := by
  intro i
  match i with
  | 0 =>
    match j with
    | 0 => rfl
    | j + 1 => exact h j
  | 1 => exact h j
  | 2 => exact h (j + 1)
  | _ + 3 => rfl

/-- The tableau is correct: its formula of cell j at time t gives the cell after t steps. -/
theorem tableau (r : Fm) (a : Nat -> Bool) : forall (t j : Nat), ev a (cellF r t j) = run r t a j := by
  intro t
  induction t with
  | zero => intro j; rfl
  | succ t ih =>
    intro j
    show ev a (subst (nbrF (cellF r t) j) r) = ev (nbr (run r t a) j) r
    rw [ev_subst]
    exact ev_ext _ _ (ev_nbrF a (cellF r t) (run r t a) ih j) r

/-! ## Pinning input cells -/

def pinO : Option Bool -> Nat -> Fm
  | some b, _ => .cst b
  | none, i => .var i

def mergeO : Option Bool -> Bool -> Bool
  | some b, _ => b
  | none, x => x

theorem ev_pinO (a : Nat -> Bool) (i : Nat) : forall o : Option Bool, ev a (pinO o i) = mergeO o (a i)
  | some _ => rfl
  | none => rfl

def pinS (pin : Nat -> Option Bool) (i : Nat) : Fm := pinO (pin i) i
def merge (pin : Nat -> Option Bool) (a : Nat -> Bool) (i : Nat) : Bool := mergeO (pin i) (a i)

theorem ev_pin (pin : Nat -> Option Bool) (a : Nat -> Bool) (F : Fm) :
    ev a (subst (pinS pin) F) = ev (merge pin a) F :=
  (ev_subst a (pinS pin) F).trans (ev_ext _ _ (fun i => ev_pinO a i (pin i)) F)

/-- Acceptance with some certificate in the free cells is satisfiability of the pinned
tableau formula. -/
theorem accept_iff_sat (r : Fm) (pin : Nat -> Option Bool) (T j : Nat) :
    ((Exists fun a : Nat -> Bool => run r T (merge pin a) j = true) ->
      Exists fun a : Nat -> Bool => ev a (subst (pinS pin) (cellF r T j)) = true) /\
    ((Exists fun a : Nat -> Bool => ev a (subst (pinS pin) (cellF r T j)) = true) ->
      Exists fun a : Nat -> Bool => run r T (merge pin a) j = true) :=
  And.intro
    (fun h => Exists.elim h fun a ha => Exists.intro a
      (((ev_pin pin a _).trans (tableau r (merge pin a) T j)).trans ha))
    (fun h => Exists.elim h fun a ha => Exists.intro a
      (((ev_pin pin a _).trans (tableau r (merge pin a) T j)).symm.trans ha))

end Found.Pnp6

#print axioms Found.Pnp6.ev_subst
#print axioms Found.Pnp6.ev_ext
#print axioms Found.Pnp6.ev_nbrF
#print axioms Found.Pnp6.tableau
#print axioms Found.Pnp6.ev_pinO
#print axioms Found.Pnp6.ev_pin
#print axioms Found.Pnp6.accept_iff_sat
