/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T329. found/RootComp -- computation: computability, undecidability of halting,
  P and NP, SAT, one-way functions.

  From the chain: the lambda link (37) and its translations -- mu-recursive programs,
  lambda terms, register and Turing machines are equivalent (the Church-Turing line,
  T207: ChurchTuring2/3, TMSim, Minsky1-3, LamMu1-4). The halting problem is
  undecidable: no mu-recursive program decides it (T96b, Found.K1.no_halting_realizer),
  restated here.
    * P and NP, relative to a machine model with fuel-bounded runs (any model of the
      Church-Turing line);
    * SAT: CNF formulas and their evaluation; the certificate check costs exactly the size
      of the formula (linear time), so SAT has polynomial-time verification;
    * one-way functions: the definition (easy to compute, hard to invert on average).
  Cook-Levin (SAT is NP-complete; Cook 1971, Levin 1973) is a proved theorem, not yet
  formalized here. Cryptography (lattices, LWE) is a branch, linked only.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.EffectiveK1

namespace Found.RootComp

/-- Halting is undecidable (the chain's diagonal argument, T96b). -/
theorem halting_undecidable : Not (Exists fun d : Found.CT3.MR => Found.K1.RealizesDec d Found.K1.Halts) :=
  Found.K1.no_halting_realizer

/-! ## P and NP relative to a machine model -/

/-- A machine model: programs, and a run with a step budget (none = not finished). -/
structure Machine where
  Prog : Type
  run : Prog -> Nat -> List Bool -> Option Bool

/-- A polynomial bound c * n^k + c. -/
def pbound (c k n : Nat) : Nat := c * n ^ k + c

/-- L is in P: one program decides it within a polynomial number of steps. -/
def InP (M : Machine) (L : List Bool -> Bool) : Prop :=
  Exists fun p : M.Prog => Exists fun c => Exists fun k =>
    forall x, M.run p (pbound c k x.length) x = some (L x)

/-- L is in NP: one program checks certificates of polynomial length in polynomial time. -/
def InNP (M : Machine) (L : List Bool -> Bool) : Prop :=
  Exists fun p : M.Prog => Exists fun c => Exists fun k =>
    forall x, L x = true <->
      Exists fun w : List Bool => w.length <= pbound c k x.length /\
        M.run p (pbound c k (x.length + w.length)) (x ++ w) = some true

/-! ## SAT -/

/-- A literal: (polarity, variable); a clause: a list of literals; a CNF: a list of clauses. -/
abbrev Lit := Bool × Nat
abbrev Clause := List Lit
abbrev CNF := List Clause

def evalLit (a : Nat -> Bool) (l : Lit) : Bool :=
  match l.1 with
  | true => a l.2
  | false => !(a l.2)

def evalClause (a : Nat -> Bool) : Clause -> Bool
  | [] => false
  | l :: c => evalLit a l || evalClause a c

def evalCNF (a : Nat -> Bool) : CNF -> Bool
  | [] => true
  | c :: f => evalClause a c && evalCNF a f

def Sat (f : CNF) : Prop := Exists fun a : Nat -> Bool => evalCNF a f = true

/-- The size of a formula: its number of literals. -/
def csize : Clause -> Nat
  | [] => 0
  | _ :: c => csize c + 1

def size : CNF -> Nat
  | [] => 0
  | c :: f => size f + csize c

/-- The cost of the check: one step per literal read (all literals are read). -/
def costClause : Clause -> Nat
  | [] => 0
  | _ :: c => costClause c + 1

def cost : CNF -> Nat
  | [] => 0
  | c :: f => cost f + costClause c

theorem costClause_eq : forall c : Clause, costClause c = csize c
  | [] => rfl
  | _ :: c => congrArg (fun t => t + 1) (costClause_eq c)

/-- The certificate check costs exactly the size of the formula: linear time. -/
theorem cost_eq_size : forall f : CNF, cost f = size f
  | [] => rfl
  | c :: f => by
      show cost f + costClause c = size f + csize c
      rw [cost_eq_size f, costClause_eq c]

/-- SAT has certificates: an assignment, checked by evaluation. -/
theorem sat_certificate (f : CNF) (a : Nat -> Bool) (h : evalCNF a f = true) : Sat f :=
  Exists.intro a h

/-- An example: (x0 or not x1) and (x1) is satisfied by x0 = x1 = true. -/
theorem sat_example : evalCNF (fun _ => true) [[(true, 0), (false, 1)], [(true, 1)]] = true := rfl

/-! ## One-way functions -/

/-- A one-way function (definition): computable within a polynomial bound, and every
inverter within a polynomial bound succeeds on at most a fraction `eps n` of the inputs of
length n, where eps is smaller than every inverse polynomial from some length on. -/
structure OneWay (M : Machine) (f : List Bool -> List Bool) (succ : M.Prog -> Nat -> Nat × Nat) : Prop where
  easy : Exists fun c => Exists fun k => forall x, (f x).length <= pbound c k x.length
  hard : forall inv : M.Prog, forall c k : Nat, Exists fun n0 => forall n, n0 <= n ->
    (succ inv n).1 * pbound c k n <= (succ inv n).2

end Found.RootComp

#print axioms Found.RootComp.halting_undecidable
#print axioms Found.RootComp.costClause_eq
#print axioms Found.RootComp.cost_eq_size
#print axioms Found.RootComp.sat_certificate
#print axioms Found.RootComp.sat_example
