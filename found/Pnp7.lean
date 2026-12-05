/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 7. found/Pnp7 -- the Cook-Levin tableau for multi-bit cells and an arbitrary
  local rule.

  Cells hold k bits; the local rule is any function delta of the 3k neighbourhood bits
  (left, self, right; the cell left of 0 reads all false) giving each new bit. Each output
  bit of delta becomes a formula by Shannon expansion (Pnp1.build), so any finite local
  rule -- in particular the transition table of a Turing machine written on cells holding
  (symbol, head, state) bits -- has a tableau. Proved: the tableau formula of bit b of
  cell j at time t evaluates, on the initial bits a (enc j b), to that bit after t steps.
  The initial layout enc is any map (no injectivity is needed for correctness).
  Open (PNP_MAP.md): the Turing machine encoding itself, and the size count with shared
  subformulas. It relativizes (a tool). Written with ASCII forms only.
  CIC dependence: none.
-/
import found.Pnp6

namespace Found.Pnp7

open Found.Pnp1
open Found.Pnp6 (subst ev_subst)

/-! ## Lists -/

def nthd : List Bool -> Nat -> Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: L, i + 1 => nthd L i

def nthF : List Fm -> Nat -> Fm
  | [], _ => .cst false
  | f :: _, 0 => f
  | _ :: L, i + 1 => nthF L i

def mapEv (a : Nat -> Bool) : List Fm -> List Bool
  | [] => []
  | f :: L => ev a f :: mapEv a L

def readF (g : Nat -> Fm) : Nat -> Nat -> List Fm
  | _, 0 => []
  | k, n + 1 => g k :: readF g (k + 1) n

theorem read_ext (f g : Nat -> Bool) (h : forall i, f i = g i) :
    forall n k, read f k n = read g k n := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    show f k :: read f (k + 1) n = g k :: read g (k + 1) n
    rw [h k, ih (k + 1)]

theorem read_shift (f : Nat -> Bool) : forall n k, read (fun i => f (i + 1)) k n = read f (k + 1) n := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    show f (k + 1) :: read (fun i => f (i + 1)) (k + 1) n = f (k + 1) :: read f (k + 1 + 1) n
    rw [ih (k + 1)]

theorem read_nthd : forall L : List Bool, read (nthd L) 0 L.length = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih =>
    show x :: read (nthd (x :: L)) (0 + 1) L.length = x :: L
    rw [← read_shift (nthd (x :: L)) L.length 0]
    exact congrArg (fun t => x :: t) ih

theorem ev_nthF (a : Nat -> Bool) : forall (Ls : List Fm) (i : Nat),
    ev a (nthF Ls i) = nthd (mapEv a Ls) i := by
  intro Ls
  induction Ls with
  | nil => intro i; cases i <;> rfl
  | cons f L ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem mapEv_append (a : Nat -> Bool) (B : List Fm) : forall A : List Fm,
    mapEv a (A ++ B) = mapEv a A ++ mapEv a B := by
  intro A
  induction A with
  | nil => rfl
  | cons f A ih =>
    show ev a f :: mapEv a (A ++ B) = ev a f :: (mapEv a A ++ mapEv a B)
    rw [ih]

theorem mapEv_readF (a : Nat -> Bool) (g : Nat -> Fm) :
    forall n k, mapEv a (readF g k n) = read (fun i => ev a (g i)) k n := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    show ev a (g k) :: mapEv a (readF g (k + 1) n) = ev a (g k) :: read (fun i => ev a (g i)) (k + 1) n
    rw [ih (k + 1)]

theorem length_read (f : Nat -> Bool) : forall n k, (read f k n).length = n := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih => intro k; exact congrArg (fun t => t + 1) (ih (k + 1))

theorem length_appendB (B : List Bool) : forall A : List Bool,
    (A ++ B).length = A.length + B.length := by
  intro A
  induction A with
  | nil => exact (Nat.zero_add _).symm
  | cons x A ih =>
    show (A ++ B).length + 1 = (A.length + 1) + B.length
    rw [ih]
    exact (Nat.succ_add _ _).symm

/-! ## The automaton with k-bit cells -/

abbrev Conf := Nat -> Nat -> Bool

def leftC (c : Conf) : Nat -> Nat -> Bool
  | 0 => fun _ => false
  | j + 1 => c j

/-- The 3k neighbourhood bits of cell j. -/
def nlist (c : Conf) (k j : Nat) : List Bool :=
  read (leftC c j) 0 k ++ (read (c j) 0 k ++ read (c (j + 1)) 0 k)

def stepK (delta : List Bool -> Nat -> Bool) (k : Nat) (c : Conf) : Conf :=
  fun j b => delta (nlist c k j) b

def runK (delta : List Bool -> Nat -> Bool) (k : Nat) : Nat -> Conf -> Conf
  | 0, c => c
  | t + 1, c => stepK delta k (runK delta k t c)

theorem length_nlist (c : Conf) (k j : Nat) : (nlist c k j).length = k + (k + k) := by
  show (read (leftC c j) 0 k ++ (read (c j) 0 k ++ read (c (j + 1)) 0 k)).length = k + (k + k)
  rw [length_appendB, length_appendB, length_read, length_read, length_read]

/-! ## The tableau -/

def leftFF (cf : Nat -> Nat -> Fm) : Nat -> Nat -> Fm
  | 0 => fun _ => .cst false
  | j + 1 => cf j

def nlistF (cf : Nat -> Nat -> Fm) (k j : Nat) : List Fm :=
  readF (leftFF cf j) 0 k ++ (readF (cf j) 0 k ++ readF (cf (j + 1)) 0 k)

/-- The formula of output bit b of the rule, over the 3k neighbourhood variables. -/
def ruleF (delta : List Bool -> Nat -> Bool) (k b : Nat) : Fm :=
  build (k + (k + k)) (fun xs => delta xs b) 0

def cellK (delta : List Bool -> Nat -> Bool) (k : Nat) (enc : Nat -> Nat -> Nat) :
    Nat -> Nat -> Nat -> Fm
  | 0, j, b => .var (enc j b)
  | t + 1, j, b => subst (nthF (nlistF (cellK delta k enc t) k j)) (ruleF delta k b)

theorem mapEv_nlistF (a : Nat -> Bool) (cf : Nat -> Nat -> Fm) (c : Conf)
    (h : forall j b, ev a (cf j b) = c j b) (k j : Nat) :
    mapEv a (nlistF cf k j) = nlist c k j := by
  show mapEv a (readF (leftFF cf j) 0 k ++ (readF (cf j) 0 k ++ readF (cf (j + 1)) 0 k)) =
    read (leftC c j) 0 k ++ (read (c j) 0 k ++ read (c (j + 1)) 0 k)
  rw [mapEv_append, mapEv_append, mapEv_readF, mapEv_readF, mapEv_readF,
      read_ext _ _ (h j) k 0, read_ext _ _ (h (j + 1)) k 0]
  have hl : forall i, ev a (leftFF cf j i) = leftC c j i := by
    intro i
    cases j with
    | zero => rfl
    | succ j => exact h j i
  rw [read_ext _ _ hl k 0]

/-- The tableau is correct for k-bit cells and any local rule. -/
theorem tableauK (delta : List Bool -> Nat -> Bool) (k : Nat) (enc : Nat -> Nat -> Nat)
    (a : Nat -> Bool) : forall t j b,
    ev a (cellK delta k enc t j b) = runK delta k t (fun j b => a (enc j b)) j b := by
  intro t
  induction t with
  | zero => intro j b; rfl
  | succ t ih =>
    intro j b
    have hN := mapEv_nlistF a (cellK delta k enc t) _ ih k j
    show ev a (subst (nthF (nlistF (cellK delta k enc t) k j)) (ruleF delta k b)) =
      delta (nlist (runK delta k t (fun j b => a (enc j b))) k j) b
    rw [ev_subst]
    show ev (fun i => ev a (nthF (nlistF (cellK delta k enc t) k j) i))
        (build (k + (k + k)) (fun xs => delta xs b) 0) = _
    rw [ev_build, read_ext _ _ (ev_nthF a _) (k + (k + k)) 0, hN,
        ← length_nlist (runK delta k t (fun j b => a (enc j b))) k j, read_nthd]

end Found.Pnp7

#print axioms Found.Pnp7.read_ext
#print axioms Found.Pnp7.read_shift
#print axioms Found.Pnp7.read_nthd
#print axioms Found.Pnp7.ev_nthF
#print axioms Found.Pnp7.mapEv_append
#print axioms Found.Pnp7.mapEv_readF
#print axioms Found.Pnp7.length_read
#print axioms Found.Pnp7.length_appendB
#print axioms Found.Pnp7.length_nlist
#print axioms Found.Pnp7.mapEv_nlistF
#print axioms Found.Pnp7.tableauK
