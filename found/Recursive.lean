/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T81. found/Recursive — recursive functions as a point: primitive
  recursion is the core's induction (T59 fold on ℕ), μ is unbounded search.
  * PR terms on argument lists; evaluation by structural recursion
    (so every primitive recursive function is total).
  * Example: addition is primitive recursive and evaluates to +.
  * μ-recursion as a graph relation: the least zero; the graph is
    deterministic.
  Turing / register machines and the equivalences (T82, T145) are lines.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Rec

inductive PR where
  | zero : PR
  | succ : PR
  | proj : Nat → PR
  | comp : PR → List PR → PR
  | prec : PR → PR → PR

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => nth l n

def precIter (F G : List Nat → Nat) : Nat → List Nat → Nat
  | 0, rest => F rest
  | n + 1, rest => G (n :: precIter F G n rest :: rest)

mutual
def eval : PR → List Nat → Nat
  | .zero, _ => 0
  | .succ, args => nth args 0 + 1
  | .proj i, args => nth args i
  | .comp f gs, args => eval f (evalList gs args)
  | .prec f g, args => match args with
    | [] => eval f []
    | n :: rest => precIter (eval f) (eval g) n rest
def evalList : List PR → List Nat → List Nat
  | [], _ => []
  | g :: gs, args => eval g args :: evalList gs args
end

/-- addition: add(0, y) = y, add(n+1, y) = succ(add(n, y)) -/
def addPR : PR := .prec (.proj 0) (.comp .succ [.proj 1])

theorem add_correct (y : Nat) : ∀ n, eval addPR [n, y] = n + y
  | 0 => (Nat.zero_add y).symm
  | n + 1 => by
    show precIter (eval (.proj 0)) (eval (.comp .succ [.proj 1])) (n + 1) [y] = n + 1 + y
    show precIter (eval (.proj 0)) (eval (.comp .succ [.proj 1])) n [y] + 1 = _
    have ih : precIter (eval (.proj 0)) (eval (.comp .succ [.proj 1])) n [y] = n + y := add_correct y n
    rw [ih, Nat.succ_add]

/-- μ: the least n with f(n :: args) = 0 -/
def MuGraph (f : PR) (args : List Nat) (n : Nat) : Prop :=
  eval f (n :: args) = 0 ∧ ∀ m, m < n → eval f (m :: args) ≠ 0

theorem lt_or_ge' : (a b : Nat) → a < b ∨ b ≤ a
  | 0, 0 => Or.inr (Nat.le_refl 0)
  | 0, _ + 1 => Or.inl (Nat.succ_pos _)
  | _ + 1, 0 => Or.inr (Nat.zero_le _)
  | a + 1, b + 1 => (lt_or_ge' a b).elim (fun h => Or.inl (Nat.succ_lt_succ h)) (fun h => Or.inr (Nat.succ_le_succ h))

theorem le_antisymm' {a b : Nat} (h : a ≤ b) (k : b ≤ a) : a = b := Nat.le_antisymm h k

/-- the μ-graph is deterministic -/
theorem mu_det (f : PR) (args : List Nat) (n n' : Nat) (h : MuGraph f args n) (h' : MuGraph f args n') : n = n' :=
  (lt_or_ge' n n').elim (fun lt => (h'.2 n lt h.1).elim)
    (fun ge => (lt_or_ge' n' n).elim (fun lt => (h.2 n' lt h'.1).elim) (fun ge' => le_antisymm' ge' ge))

end Rec

end Found

#print axioms Found.Rec.eval
#print axioms Found.Rec.add_correct
#print axioms Found.Rec.lt_or_ge'
#print axioms Found.Rec.mu_det
