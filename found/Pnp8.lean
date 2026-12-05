/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 8. found/Pnp8 -- the Cook-Levin window clauses, directly in CNF.

  For a cell bit x and its neighbourhood bits ys (n of them), and a local rule d giving
  the new bit from the neighbourhood pattern, the window CNF has one clause per pattern
  p of n bits: "ys differs from p, or x = d p". With n fixed by the machine, this is
  2^n clauses of n + 1 literals -- a constant per cell, so the whole tableau CNF has
  size linear in (time x width), with no formula blow-up and no Tseitin step.
  Proved: an assignment satisfies the window CNF iff it gives x the value d (ys).
  Variables are of any type (time, cell, bit). It relativizes (a tool; PNP_MAP.md).
  Written with ASCII forms only. CIC dependence: none.
-/

namespace Found.Pnp8

universe u
variable {α : Type u}

/-! ## CNF over any variable type -/

def pol : Bool -> Bool -> Bool
  | true, v => v
  | false, v => !v

def litv (s : α -> Bool) (l : Bool × α) : Bool := pol l.1 (s l.2)

def clv (s : α -> Bool) : List (Bool × α) -> Bool
  | [] => false
  | l :: c => litv s l || clv s c

def cnfv (s : α -> Bool) : List (List (Bool × α)) -> Bool
  | [] => true
  | c :: f => clv s c && cnfv s f

def beqB : Bool -> Bool -> Bool
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

/-- Equality on the common prefix. -/
def eqP : List Bool -> List Bool -> Bool
  | [], _ => true
  | _ :: _, [] => true
  | a :: as, b :: bs => beqB a b && eqP as bs

def mapv (s : α -> Bool) : List α -> List Bool
  | [] => []
  | y :: ys => s y :: mapv s ys

/-- The literals "ys differs from p", then the tail. -/
def wc : List α -> List Bool -> List (Bool × α) -> List (Bool × α)
  | [], _, tl => tl
  | _ :: _, [], tl => tl
  | y :: ys, q :: p, tl => (!q, y) :: wc ys p tl

/-! ## Bool facts -/

theorem pol_neq (q v : Bool) : pol (!q) v = !(beqB v q) := by
  cases q <;> cases v <;> rfl

theorem not_and_or (a b c : Bool) : (!a || (!b || c)) = (!(a && b) || c) := by
  cases a <;> rfl

theorem beqB_refl (a : Bool) : beqB a a = true := by cases a <;> rfl

theorem beqB_eq (a b : Bool) (h : beqB a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

theorem pol_self (c : Bool) : pol c c = true := by cases c <;> rfl

theorem pol_eq (c v : Bool) (h : pol c v = true) : v = c := by
  cases c <;> cases v <;> first | rfl | exact Bool.noConfusion h

theorem and_l {x y : Bool} (h : (x && y) = true) : x = true := by
  cases x with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem and_r {x y : Bool} (h : (x && y) = true) : y = true := by
  cases x with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem or_false_eq (x : Bool) : (x || false) = x := by cases x <;> rfl

/-! ## The clause value -/

theorem clv_wc (s : α -> Bool) (tl : List (Bool × α)) : forall (ys : List α) (p : List Bool),
    clv s (wc ys p tl) = (!(eqP (mapv s ys) p) || clv s tl) := by
  intro ys
  induction ys with
  | nil => intro p; rfl
  | cons y ys ih =>
    intro p
    cases p with
    | nil => rfl
    | cons q p =>
      show (pol (!q) (s y) || clv s (wc ys p tl)) = (!(beqB (s y) q && eqP (mapv s ys) p) || clv s tl)
      rw [ih p, pol_neq]
      exact not_and_or _ _ _

theorem eqP_refl : forall L : List Bool, eqP L L = true := by
  intro L
  induction L with
  | nil => rfl
  | cons a L ih =>
    show (beqB a a && eqP L L) = true
    rw [beqB_refl, ih]; rfl

theorem eqP_eq : forall (L p : List Bool), eqP L p = true -> L.length = p.length -> L = p := by
  intro L
  induction L with
  | nil => intro p _ hl; cases p with
    | nil => rfl
    | cons _ _ => exact Nat.noConfusion hl
  | cons a L ih => intro p h hl; cases p with
    | nil => exact Nat.noConfusion hl
    | cons q p =>
      have h' : (beqB a q && eqP L p) = true := h
      have e1 : a = q := beqB_eq a q (and_l h')
      have e2 : L = p := ih p (and_r h') (Nat.succ.inj hl)
      rw [e1, e2]

theorem length_mapv (s : α -> Bool) : forall ys : List α, (mapv s ys).length = ys.length := by
  intro ys
  induction ys with
  | nil => rfl
  | cons y ys ih => exact congrArg (fun t => t + 1) ih

/-! ## All patterns -/

def mapC (b : Bool) : List (List Bool) -> List (List Bool)
  | [] => []
  | p :: ps => (b :: p) :: mapC b ps

def allBits : Nat -> List (List Bool)
  | 0 => [[]]
  | n + 1 => mapC false (allBits n) ++ mapC true (allBits n)

def InL (p : List Bool) : List (List Bool) -> Prop
  | [] => False
  | q :: qs => p = q \/ InL p qs

theorem InL_app_l (p : List Bool) (B : List (List Bool)) : forall A, InL p A -> InL p (A ++ B) := by
  intro A
  induction A with
  | nil => intro h; exact False.elim h
  | cons q A ih => intro h; exact Or.elim h (fun e => Or.inl e) (fun h' => Or.inr (ih h'))

theorem InL_app_r (p : List Bool) (B : List (List Bool)) : forall A, InL p B -> InL p (A ++ B) := by
  intro A
  induction A with
  | nil => intro h; exact h
  | cons q A ih => intro h; exact Or.inr (ih h)

theorem InL_app_inv (p : List Bool) (B : List (List Bool)) : forall A, InL p (A ++ B) -> InL p A \/ InL p B := by
  intro A
  induction A with
  | nil => intro h; exact Or.inr h
  | cons q A ih =>
    intro h
    exact Or.elim h (fun e => Or.inl (Or.inl e))
      (fun h' => Or.elim (ih h') (fun a => Or.inl (Or.inr a)) (fun b => Or.inr b))

theorem InL_mapC (b : Bool) (p : List Bool) : forall A, InL p A -> InL (b :: p) (mapC b A) := by
  intro A
  induction A with
  | nil => intro h; exact False.elim h
  | cons q A ih =>
    intro h
    exact Or.elim h (fun e => Or.inl (congrArg (fun t => b :: t) e)) (fun h' => Or.inr (ih h'))

theorem InL_mapC_inv (b : Bool) (p : List Bool) : forall A, InL p (mapC b A) ->
    Exists fun q => p = b :: q /\ InL q A := by
  intro A
  induction A with
  | nil => intro h; exact False.elim h
  | cons q A ih =>
    intro h
    exact Or.elim h (fun e => Exists.intro q (And.intro e (Or.inl rfl)))
      (fun h' => Exists.elim (ih h') fun r hr => Exists.intro r (And.intro hr.1 (Or.inr hr.2)))

theorem allBits_complete : forall L : List Bool, InL L (allBits L.length) := by
  intro L
  induction L with
  | nil => exact Or.inl rfl
  | cons a L ih =>
    cases a with
    | false => exact InL_app_l _ _ _ (InL_mapC false L _ ih)
    | true => exact InL_app_r _ _ _ (InL_mapC true L _ ih)

theorem allBits_len : forall (n : Nat) (p : List Bool), InL p (allBits n) -> p.length = n := by
  intro n
  induction n with
  | zero => intro p h; exact Or.elim h (fun e => by rw [e]; rfl) (fun f => False.elim f)
  | succ n ih =>
    intro p h
    have hm : forall b, InL p (mapC b (allBits n)) -> p.length = n + 1 := fun b hb =>
      Exists.elim (InL_mapC_inv b p _ hb) fun q hq => by
        rw [hq.1]; exact congrArg (fun t => t + 1) (ih q hq.2)
    exact Or.elim (InL_app_inv p _ _ h) (hm false) (hm true)

/-! ## The window CNF of one cell bit -/

def mapCl (ys : List α) (x : α) (d : List Bool -> Bool) : List (List Bool) -> List (List (Bool × α))
  | [] => []
  | p :: ps => wc ys p [(d p, x)] :: mapCl ys x d ps

def window (ys : List α) (x : α) (d : List Bool -> Bool) (n : Nat) : List (List (Bool × α)) :=
  mapCl ys x d (allBits n)

theorem clv_one (s : α -> Bool) (ys : List α) (x : α) (d : List Bool -> Bool) (p : List Bool) :
    clv s (wc ys p [(d p, x)]) = (!(eqP (mapv s ys) p) || (pol (d p) (s x) || false)) :=
  clv_wc s _ ys p

theorem mapCl_mem (s : α -> Bool) (ys : List α) (x : α) (d : List Bool -> Bool) :
    forall ps, cnfv s (mapCl ys x d ps) = true -> forall p, InL p ps -> clv s (wc ys p [(d p, x)]) = true := by
  intro ps
  induction ps with
  | nil => intro _ p hp; exact False.elim hp
  | cons q ps ih =>
    intro h p hp
    have h' : (clv s (wc ys q [(d q, x)]) && cnfv s (mapCl ys x d ps)) = true := h
    exact Or.elim hp (fun e => by rw [e]; exact and_l h') (fun hp' => ih (and_r h') p hp')

theorem mapCl_all (s : α -> Bool) (ys : List α) (x : α) (d : List Bool -> Bool) :
    forall ps, (forall p, InL p ps -> clv s (wc ys p [(d p, x)]) = true) -> cnfv s (mapCl ys x d ps) = true := by
  intro ps
  induction ps with
  | nil => intro _; rfl
  | cons q ps ih =>
    intro h
    show (clv s (wc ys q [(d q, x)]) && cnfv s (mapCl ys x d ps)) = true
    rw [h q (Or.inl rfl), ih (fun p hp => h p (Or.inr hp))]
    rfl

/-- The window CNF holds iff the cell bit is the rule applied to its neighbourhood. -/
theorem window_iff (s : α -> Bool) (ys : List α) (x : α) (d : List Bool -> Bool) (n : Nat)
    (hn : ys.length = n) :
    (cnfv s (window ys x d n) = true -> s x = d (mapv s ys)) /\
    (s x = d (mapv s ys) -> cnfv s (window ys x d n) = true) := by
  have hL : (mapv s ys).length = n := (length_mapv s ys).trans hn
  apply And.intro
  · intro h
    have hin : InL (mapv s ys) (allBits n) := by
      rw [← hL]; exact allBits_complete _
    have hc := mapCl_mem s ys x d (allBits n) h (mapv s ys) hin
    rw [clv_one, eqP_refl] at hc
    have hc' : (pol (d (mapv s ys)) (s x) || false) = true := hc
    rw [or_false_eq] at hc'
    exact pol_eq _ _ hc'
  · intro hx
    apply mapCl_all
    intro p hp
    rw [clv_one]
    cases he : eqP (mapv s ys) p with
    | false => rfl
    | true =>
      have e : mapv s ys = p := eqP_eq _ _ he (hL.trans (allBits_len n p hp).symm)
      rw [← e, hx, pol_self]
      rfl

end Found.Pnp8

#print axioms Found.Pnp8.pol_neq
#print axioms Found.Pnp8.not_and_or
#print axioms Found.Pnp8.beqB_refl
#print axioms Found.Pnp8.beqB_eq
#print axioms Found.Pnp8.pol_self
#print axioms Found.Pnp8.pol_eq
#print axioms Found.Pnp8.and_l
#print axioms Found.Pnp8.and_r
#print axioms Found.Pnp8.or_false_eq
#print axioms Found.Pnp8.clv_wc
#print axioms Found.Pnp8.eqP_refl
#print axioms Found.Pnp8.eqP_eq
#print axioms Found.Pnp8.length_mapv
#print axioms Found.Pnp8.InL_app_l
#print axioms Found.Pnp8.InL_app_r
#print axioms Found.Pnp8.InL_app_inv
#print axioms Found.Pnp8.InL_mapC
#print axioms Found.Pnp8.InL_mapC_inv
#print axioms Found.Pnp8.allBits_complete
#print axioms Found.Pnp8.allBits_len
#print axioms Found.Pnp8.clv_one
#print axioms Found.Pnp8.mapCl_mem
#print axioms Found.Pnp8.mapCl_all
#print axioms Found.Pnp8.window_iff
