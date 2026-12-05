/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 132. found/Pnp132 -- bounded-depth Frege as a Tait sequent calculus, and its
  soundness (proof complexity ladder, step 3: bounded-depth Frege).

  Formulas are literals and unbounded fan-in disjunctions and conjunctions of lists; negation
  is the dual (de Morgan). A sequent is a list of formulas read as their disjunction. The rules:
  initial sequents from a hypothesis list H, excluded middle on a variable, or-introduction,
  and-introduction along the list, cut, and weakening. The depth of a proof is the largest
  depth of a cut formula or introduced formula (kept as a bound in later pieces). Proved:
    * ev_dual: the dual evaluates to the negation;
    * sound: every derived sequent has a true formula under any assignment satisfying H;
    * refute_unsat: a derivation of the empty sequent shows that H has no satisfying assignment.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp131

namespace Found.Pnp132

open Found.Pnp115 (mem_cons_cases)

inductive Fm : Type where
  | lit : Nat -> Bool -> Fm
  | orL : List Fm -> Fm
  | andL : List Fm -> Fm

mutual
def dual : Fm -> Fm
  | .lit v b => .lit v (!b)
  | .orL l => .andL (dualL l)
  | .andL l => .orL (dualL l)
def dualL : List Fm -> List Fm
  | [] => []
  | f :: l => dual f :: dualL l
end

def litv (a : Nat -> Bool) (v : Nat) : Bool -> Bool
  | true => a v
  | false => !(a v)

mutual
def ev (a : Nat -> Bool) : Fm -> Bool
  | .lit v b => litv a v b
  | .orL l => evOr a l
  | .andL l => evAnd a l
def evOr (a : Nat -> Bool) : List Fm -> Bool
  | [] => false
  | f :: l => ev a f || evOr a l
def evAnd (a : Nat -> Bool) : List Fm -> Bool
  | [] => true
  | f :: l => ev a f && evAnd a l
end

mutual
def depth : Fm -> Nat
  | .lit _ _ => 0
  | .orL l => depthL l + 1
  | .andL l => depthL l + 1
def depthL : List Fm -> Nat
  | [] => 0
  | f :: l => Nat.max (depth f) (depthL l)
end

theorem not_not (x : Bool) : (!(!x)) = x := by cases x <;> rfl

theorem and_not (x y : Bool) : ((!x) && (!y)) = !(x || y) := by cases x <;> cases y <;> rfl

theorem or_not (x y : Bool) : ((!x) || (!y)) = !(x && y) := by cases x <;> cases y <;> rfl

mutual
theorem ev_dual (a : Nat -> Bool) : forall f : Fm, ev a (dual f) = !(ev a f)
  | .lit _ true => rfl
  | .lit v false => (not_not (a v)).symm
  | .orL l => evOr_dual a l
  | .andL l => evAnd_dual a l
theorem evOr_dual (a : Nat -> Bool) : forall l : List Fm, evAnd a (dualL l) = !(evOr a l)
  | [] => rfl
  | f :: l => by
    show (ev a (dual f) && evAnd a (dualL l)) = !(ev a f || evOr a l)
    rw [ev_dual a f, evOr_dual a l]
    exact and_not _ _
theorem evAnd_dual (a : Nat -> Bool) : forall l : List Fm, evOr a (dualL l) = !(evAnd a l)
  | [] => rfl
  | f :: l => by
    show (ev a (dual f) || evOr a (dualL l)) = !(ev a f && evAnd a l)
    rw [ev_dual a f, evAnd_dual a l]
    exact or_not _ _
end

/-- Tait derivations from the hypothesis sequents H. -/
inductive TD (H : List (List Fm)) : List Fm -> Type where
  | hyp (G : List Fm) : G ∈ H -> TD H G
  | em (G : List Fm) (v : Nat) : Fm.lit v true ∈ G -> Fm.lit v false ∈ G -> TD H G
  | orI (G : List Fm) (l : List Fm) (f : Fm) : f ∈ l -> TD H (f :: G) -> TD H (Fm.orL l :: G)
  | andNil (G : List Fm) : TD H (Fm.andL [] :: G)
  | andCons (G : List Fm) (f : Fm) (l : List Fm) : TD H (f :: G) -> TD H (Fm.andL l :: G) ->
      TD H (Fm.andL (f :: l) :: G)
  | cut (G : List Fm) (f : Fm) : TD H (f :: G) -> TD H (dual f :: G) -> TD H G
  | weak (G G' : List Fm) : (forall x, x ∈ G -> x ∈ G') -> TD H G -> TD H G'

/-- The number of rule applications. -/
def TD.size {H : List (List Fm)} : {G : List Fm} -> TD H G -> Nat
  | _, .hyp _ _ => 1
  | _, .em _ _ _ _ => 1
  | _, .orI _ _ _ _ p => p.size + 1
  | _, .andNil _ => 1
  | _, .andCons _ _ _ p q => p.size + q.size + 1
  | _, .cut _ _ p q => p.size + q.size + 1
  | _, .weak _ _ _ p => p.size + 1

def Sat (a : Nat -> Bool) (G : List Fm) : Prop := Exists fun f => f ∈ G /\ ev a f = true

theorem evOr_mem (a : Nat -> Bool) (f : Fm) (hf : ev a f = true) : forall l : List Fm, f ∈ l -> evOr a l = true
  | [], h => nomatch h
  | g :: l, h => by
    show (ev a g || evOr a l) = true
    cases mem_cons_cases h with
    | inl e => rw [<- e, hf]; try rfl
    | inr h2 => rw [evOr_mem a f hf l h2]; cases ev a g <;> rfl

theorem sat_tail (a : Nat -> Bool) (f : Fm) (G : List Fm) (h : Sat a G) : Sat a (f :: G) := by
  cases h with
  | intro x hx => exact Exists.intro x (And.intro (List.Mem.tail f hx.1) hx.2)

theorem sat_head (a : Nat -> Bool) (f : Fm) (G : List Fm) (h : ev a f = true) : Sat a (f :: G) :=
  Exists.intro f (And.intro (List.Mem.head G) h)

/-- Split a satisfied sequent f :: G into "f true" or "G satisfied". -/
theorem sat_cons (a : Nat -> Bool) (f : Fm) (G : List Fm) (h : Sat a (f :: G)) : ev a f = true \/ Sat a G := by
  cases h with
  | intro x hx =>
    cases mem_cons_cases hx.1 with
    | inl e => rw [<- e]; exact Or.inl hx.2
    | inr h2 => exact Or.inr (Exists.intro x (And.intro h2 hx.2))

/-- Soundness. -/
theorem sound (H : List (List Fm)) (a : Nat -> Bool) (hH : forall G, G ∈ H -> Sat a G) :
    forall (G : List Fm), TD H G -> Sat a G := by
  intro G d
  induction d with
  | hyp G h => exact hH G h
  | em G v h1 h2 =>
    cases e : a v with
    | true => exact Exists.intro _ (And.intro h1 (e : litv a v true = true))
    | false =>
      have t : litv a v false = true := by
        show (!(a v)) = true
        rw [e]; try rfl
      exact Exists.intro _ (And.intro h2 t)
  | orI G l f hf _ ih =>
    cases sat_cons a f G ih with
    | inl t => exact sat_head a _ G (evOr_mem a f t l hf)
    | inr t => exact sat_tail a _ G t
  | andNil G => exact sat_head a _ G rfl
  | andCons G f l _ _ ih1 ih2 =>
    cases sat_cons a f G ih1 with
    | inr t => exact sat_tail a _ G t
    | inl t1 =>
      cases sat_cons a (Fm.andL l) G ih2 with
      | inr t => exact sat_tail a _ G t
      | inl t2 =>
        refine sat_head a _ G ?_
        show (ev a f && evAnd a l) = true
        rw [t1]
        exact t2
  | cut G f _ _ ih1 ih2 =>
    cases sat_cons a f G ih1 with
    | inr t => exact t
    | inl t1 =>
      cases sat_cons a (dual f) G ih2 with
      | inr t => exact t
      | inl t2 =>
        rw [ev_dual, t1] at t2
        exact Bool.noConfusion t2
  | weak G G' hs _ ih =>
    cases ih with
    | intro x hx => exact Exists.intro x (And.intro (hs x hx.1) hx.2)

/-- A refutation (derivation of the empty sequent) shows that H is unsatisfiable. -/
theorem refute_unsat (H : List (List Fm)) (p : TD H []) (a : Nat -> Bool) :
    Not (forall G, G ∈ H -> Sat a G) := fun hH => by
  cases sound H a hH [] p with
  | intro x hx => exact nomatch hx.1

end Found.Pnp132

#print axioms Found.Pnp132.not_not
#print axioms Found.Pnp132.and_not
#print axioms Found.Pnp132.or_not
#print axioms Found.Pnp132.ev_dual
#print axioms Found.Pnp132.evOr_mem
#print axioms Found.Pnp132.sat_tail
#print axioms Found.Pnp132.sat_head
#print axioms Found.Pnp132.sat_cons
#print axioms Found.Pnp132.sound
#print axioms Found.Pnp132.refute_unsat
