/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 1. found/Pnp1 -- Boolean formulas: the size side of the P vs NP map.

  Tool results only (not used for the main conclusion; barrier status in PNP_MAP.md):
    * formulas over variables, constants, not, and, or; evaluation; gate count;
    * Shannon expansion: every function of n bits has a formula with exactly
      tw n = 3 (2^n - 1) binary gates (upper bound, constructive);
    * insensitivity: a formula that does not mention variable i does not depend on it
      (the base step of gate elimination);
    * hence a formula for a function that depends on variable i mentions i.
  Written with ASCII forms only. CIC dependence: none.
-/

namespace Found.Pnp1

inductive Fm where
  | var : Nat -> Fm
  | cst : Bool -> Fm
  | neg : Fm -> Fm
  | and : Fm -> Fm -> Fm
  | or : Fm -> Fm -> Fm

def ev (a : Nat -> Bool) : Fm -> Bool
  | .var i => a i
  | .cst b => b
  | .neg f => !(ev a f)
  | .and f g => ev a f && ev a g
  | .or f g => ev a f || ev a g

/-- Number of binary gates. -/
def gates : Fm -> Nat
  | .var _ => 0
  | .cst _ => 0
  | .neg f => gates f
  | .and f g => gates f + gates g + 1
  | .or f g => gates f + gates g + 1

/-- Whether the formula mentions variable i. -/
def mentions (i : Nat) : Fm -> Bool
  | .var j => Nat.beq i j
  | .cst _ => false
  | .neg f => mentions i f
  | .and f g => mentions i f || mentions i g
  | .or f g => mentions i f || mentions i g

/-! ## Shannon expansion -/

/-- The values of the variables k, k+1, ..., k+n-1. -/
def read (a : Nat -> Bool) : Nat -> Nat -> List Bool
  | _, 0 => []
  | k, n + 1 => a k :: read a (k + 1) n

/-- The Shannon formula of f (a function of the next n bits), starting at variable k. -/
def build : Nat -> (List Bool -> Bool) -> Nat -> Fm
  | 0, f, _ => .cst (f [])
  | n + 1, f, k =>
      .or (.and (.var k) (build n (fun xs => f (true :: xs)) (k + 1)))
          (.and (.neg (.var k)) (build n (fun xs => f (false :: xs)) (k + 1)))

theorem or_false' (x : Bool) : (x || false) = x := by cases x <;> rfl

/-- The Shannon formula computes f. -/
theorem ev_build (a : Nat -> Bool) : forall (n : Nat) (f : List Bool -> Bool) (k : Nat),
    ev a (build n f k) = f (read a k n) := by
  intro n
  induction n with
  | zero => intro f k; rfl
  | succ n ih =>
    intro f k
    show ((a k && ev a (build n (fun xs => f (true :: xs)) (k + 1))) ||
         (!(a k) && ev a (build n (fun xs => f (false :: xs)) (k + 1))))
         = f (a k :: read a (k + 1) n)
    rw [ih, ih]
    cases a k with
    | true => exact or_false' _
    | false => rfl

/-- tw n = 3 (2^n - 1). -/
def tw : Nat -> Nat
  | 0 => 0
  | n + 1 => tw n + tw n + 3

def pow2 : Nat -> Nat
  | 0 => 1
  | n + 1 => pow2 n + pow2 n

theorem gate_step (t : Nat) : (0 + t + 1) + (0 + t + 1) + 1 = t + t + 3 := by
  rw [Nat.zero_add]
  exact congrArg (fun x => Nat.succ (Nat.succ x)) (Nat.succ_add t t)

theorem gates_build : forall (n : Nat) (f : List Bool -> Bool) (k : Nat),
    gates (build n f k) = tw n := by
  intro n
  induction n with
  | zero => intro f k; rfl
  | succ n ih =>
    intro f k
    show (0 + gates (build n (fun xs => f (true :: xs)) (k + 1)) + 1) +
         (0 + gates (build n (fun xs => f (false :: xs)) (k + 1)) + 1) + 1 = tw n + tw n + 3
    rw [ih, ih]
    exact gate_step (tw n)

theorem add3 (x : Nat) : (x + x + 3) + 3 = (x + 3) + (x + 3) := by
  rw [Nat.add_assoc x x 3, Nat.add_assoc x (x + 3) 3, Nat.add_assoc x 3 (x + 3),
      Nat.add_comm 3 (x + 3), Nat.add_assoc x 3 3]

/-- The gate count of the Shannon formula: tw n + 3 = 3 * 2^n. -/
theorem tw_closed : forall n : Nat, tw n + 3 = 3 * pow2 n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show (tw n + tw n + 3) + 3 = 3 * (pow2 n + pow2 n)
    rw [add3, ih, Nat.left_distrib]

/-- Every function of n bits has a formula with tw n gates. -/
theorem shannon_upper (n : Nat) (f : List Bool -> Bool) :
    Exists fun F : Fm => gates F = tw n /\ forall a, ev a F = f (read a 0 n) :=
  Exists.intro (build n f 0) (And.intro (gates_build n f 0) (fun a => ev_build a n f 0))

/-! ## Insensitivity -/

theorem or_false_l {x y : Bool} (h : (x || y) = false) : x = false := by
  cases x with
  | false => rfl
  | true => exact Bool.noConfusion h

theorem or_false_r {x y : Bool} (h : (x || y) = false) : y = false := by
  cases x with
  | false => exact h
  | true => exact Bool.noConfusion h

/-- A formula that does not mention i gives the same value on assignments that differ
only at i. -/
theorem insensitive (i : Nat) (a b : Nat -> Bool)
    (hab : forall j, Nat.beq i j = false -> a j = b j) :
    forall F : Fm, mentions i F = false -> ev a F = ev b F := by
  intro F
  induction F with
  | var j => intro h; exact hab j h
  | cst c => intro _; rfl
  | neg f ih => intro h; exact congrArg (fun x => !x) (ih h)
  | and f g ihf ihg =>
    intro h
    show (ev a f && ev a g) = (ev b f && ev b g)
    rw [ihf (or_false_l h), ihg (or_false_r h)]
  | or f g ihf ihg =>
    intro h
    show (ev a f || ev a g) = (ev b f || ev b g)
    rw [ihf (or_false_l h), ihg (or_false_r h)]

/-- g depends on variable i. -/
def Depends (i : Nat) (g : (Nat -> Bool) -> Bool) : Prop :=
  Exists fun a : Nat -> Bool => Exists fun b : Nat -> Bool =>
    (forall j, Nat.beq i j = false -> a j = b j) /\ (g a = g b -> False)

/-- A formula computing a function that depends on i mentions i. -/
theorem mentions_of_depends (i : Nat) (g : (Nat -> Bool) -> Bool) (F : Fm)
    (hF : forall a, ev a F = g a) (hd : Depends i g) : mentions i F = true := by
  cases hm : mentions i F with
  | true => rfl
  | false =>
    exact Exists.elim hd fun a h1 => Exists.elim h1 fun b h2 =>
      False.elim (h2.2 (((hF a).symm.trans (insensitive i a b h2.1 F hm)).trans (hF b)))

/-- Example: x0 xor x1 depends on variable 0. -/
def xor01 (a : Nat -> Bool) : Bool := xor (a 0) (a 1)

theorem xor01_depends : Depends 0 xor01 :=
  Exists.intro (fun _ => false) (Exists.intro (fun j => Nat.beq 0 j)
    (And.intro (fun _ h => h.symm) (fun h => Bool.noConfusion h)))

end Found.Pnp1

#print axioms Found.Pnp1.or_false'
#print axioms Found.Pnp1.ev_build
#print axioms Found.Pnp1.gate_step
#print axioms Found.Pnp1.gates_build
#print axioms Found.Pnp1.add3
#print axioms Found.Pnp1.tw_closed
#print axioms Found.Pnp1.shannon_upper
#print axioms Found.Pnp1.or_false_l
#print axioms Found.Pnp1.or_false_r
#print axioms Found.Pnp1.insensitive
#print axioms Found.Pnp1.mentions_of_depends
#print axioms Found.Pnp1.xor01_depends
