/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 17. found/Pnp17 -- a missing truth table (the counting step of the
  Shannon-Riordan lower bound; exact-size side, a tool only).

  Truth tables are bit lists. Proved:
    * the 2^m bit lists of length m (Pnp8.allBits) are pairwise different;
    * pigeonhole for lists of bit lists: a list of pairwise different tables that all occur
      in A is not longer than A (by erasing one occurrence at a time);
    * hence any list A of fewer than 2^m tables misses some table of length m, and the
      missing table is found by a search (no classical logic).
  With an enumeration of the functions computed by small formulas this gives functions
  that need large formulas (O2). The property "needs many gates" is large, so by the
  natural-proofs barrier this is not used for the main conclusion (PNP_MAP.md).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp9

namespace Found.Pnp17

open Found.Pnp8 (beqB beqB_refl beqB_eq and_l and_r allBits mapC InL allBits_len InL_mapC_inv InL_app_inv)
open Found.Pnp9 (pow2 length_allBits)

def eqL : List Bool -> List Bool -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => beqB a b && eqL as bs

theorem eqL_refl : forall p : List Bool, eqL p p = true := by
  intro p
  induction p with
  | nil => rfl
  | cons a p ih =>
    show (beqB a a && eqL p p) = true
    rw [beqB_refl, ih]; rfl

theorem eqL_eq : forall p q : List Bool, eqL p q = true -> p = q := by
  intro p
  induction p with
  | nil => intro q h; cases q with
    | nil => rfl
    | cons _ _ => exact Bool.noConfusion h
  | cons a p ih => intro q h; cases q with
    | nil => exact Bool.noConfusion h
    | cons b q =>
      have h' : (beqB a b && eqL p q) = true := h
      rw [beqB_eq a b (and_l h'), ih q (and_r h')]

def memL (p : List Bool) : List (List Bool) -> Bool
  | [] => false
  | q :: A => eqL p q || memL p A

def pickE : Bool -> List (List Bool) -> List (List Bool) -> List (List Bool)
  | true, a, _ => a
  | false, _, b => b

def eraseL (x : List Bool) : List (List Bool) -> List (List Bool)
  | [] => []
  | q :: A => pickE (eqL x q) A (q :: eraseL x A)

theorem or_l {x y : Bool} (h : (x || y) = false) : x = false := by
  cases x with
  | false => rfl
  | true => exact Bool.noConfusion h

theorem erase_len (x : List Bool) : forall A, memL x A = true -> (eraseL x A).length + 1 = A.length := by
  intro A
  induction A with
  | nil => intro h; exact Bool.noConfusion h
  | cons q A ih =>
    intro h
    have h' : (eqL x q || memL x A) = true := h
    show (pickE (eqL x q) A (q :: eraseL x A)).length + 1 = A.length + 1
    cases hq : eqL x q with
    | true => rfl
    | false => rw [hq] at h'; exact congrArg (fun t => t + 1) (ih h')

theorem mem_erase (x y : List Bool) (hxy : eqL x y = false) : forall A, memL y A = true -> memL y (eraseL x A) = true := by
  intro A
  induction A with
  | nil => intro h; exact h
  | cons q A ih =>
    intro h
    have h' : (eqL y q || memL y A) = true := h
    show memL y (pickE (eqL x q) A (q :: eraseL x A)) = true
    cases hq : eqL x q with
    | true =>
      cases hy : eqL y q with
      | true =>
        have e : x = y := (eqL_eq x q hq).trans (eqL_eq y q hy).symm
        rw [e, eqL_refl] at hxy
        exact Bool.noConfusion hxy
      | false => rw [hy] at h'; exact h'
    | false =>
      show (eqL y q || memL y (eraseL x A)) = true
      cases hy : eqL y q with
      | true => rfl
      | false => rw [hy] at h'; exact ih h'

theorem mem_of_InL (p : List Bool) : forall A, InL p A -> memL p A = true := by
  intro A
  induction A with
  | nil => intro h; exact False.elim h
  | cons q A ih =>
    intro h
    exact Or.elim h (fun e => by show (eqL p q || memL p A) = true; rw [e, eqL_refl]; rfl)
      (fun h' => by
        show (eqL p q || memL p A) = true
        rw [ih h']
        cases eqL p q <;> rfl)

/-! ## Pairwise different lists and the pigeonhole -/

def Nodup : List (List Bool) -> Prop
  | [] => True
  | x :: L => (forall y, InL y L -> eqL x y = false) /\ Nodup L

theorem pigeon : forall (L A : List (List Bool)), Nodup L ->
    (forall y, InL y L -> memL y A = true) -> L.length <= A.length := by
  intro L
  induction L with
  | nil => intro A _ _; exact Nat.zero_le _
  | cons x L ih =>
    intro A hn h
    have hx : memL x A = true := h x (Or.inl rfl)
    have hL : L.length <= (eraseL x A).length :=
      ih (eraseL x A) hn.2 (fun y hy => mem_erase x y (hn.1 y hy) A (h y (Or.inr hy)))
    have h2 : L.length + 1 <= (eraseL x A).length + 1 := Nat.succ_le_succ hL
    rw [erase_len x A hx] at h2
    exact h2

theorem nodup_mapC (b : Bool) : forall A, Nodup A -> Nodup (mapC b A) := by
  intro A
  induction A with
  | nil => intro _; exact True.intro
  | cons x A ih =>
    intro h
    apply And.intro
    · intro y hy
      exact Exists.elim (InL_mapC_inv b y A hy) fun z hz => by
        rw [hz.1]
        show (beqB b b && eqL x z) = false
        rw [beqB_refl]
        exact h.1 z hz.2
    · exact ih h.2

theorem InL_app_l' (p : List Bool) (B : List (List Bool)) : forall A, InL p A -> InL p (A ++ B) :=
  Found.Pnp8.InL_app_l p B

theorem nodup_app (B : List (List Bool)) (hB : Nodup B) : forall A, Nodup A ->
    (forall x, InL x A -> forall y, InL y B -> eqL x y = false) -> Nodup (A ++ B) := by
  intro A
  induction A with
  | nil => intro _ _; exact hB
  | cons x A ih =>
    intro hA hd
    apply And.intro
    · intro y hy
      exact Or.elim (InL_app_inv y B A hy) (hA.1 y) (hd x (Or.inl rfl) y)
    · exact ih hA.2 (fun x' hx' y hy => hd x' (Or.inr hx') y hy)

theorem nodup_allBits : forall m, Nodup (allBits m) := by
  intro m
  induction m with
  | zero => exact And.intro (fun _ h => False.elim h) True.intro
  | succ m ih =>
    show Nodup (mapC false (allBits m) ++ mapC true (allBits m))
    apply nodup_app _ (nodup_mapC true _ ih) _ (nodup_mapC false _ ih)
    intro x hx y hy
    exact Exists.elim (InL_mapC_inv false x _ hx) fun u hu =>
      Exists.elim (InL_mapC_inv true y _ hy) fun v hv => by
        rw [hu.1, hv.1]; rfl

/-! ## A missing table -/

def pickO : Bool -> Option (List Bool) -> Option (List Bool) -> Option (List Bool)
  | true, a, _ => a
  | false, _, b => b

def findMiss (A : List (List Bool)) : List (List Bool) -> Option (List Bool)
  | [] => none
  | p :: ps => pickO (memL p A) (findMiss A ps) (some p)

theorem findMiss_none (A : List (List Bool)) : forall L, findMiss A L = none ->
    forall y, InL y L -> memL y A = true := by
  intro L
  induction L with
  | nil => intro _ y hy; exact False.elim hy
  | cons p L ih =>
    intro h y hy
    have h' : pickO (memL p A) (findMiss A L) (some p) = none := h
    cases hp : memL p A with
    | false => rw [hp] at h'; cases h'
    | true =>
      rw [hp] at h'
      exact Or.elim hy (fun e => by rw [e]; exact hp) (fun hy' => ih h' y hy')

theorem findMiss_some (A : List (List Bool)) (q : List Bool) : forall L, findMiss A L = some q ->
    InL q L /\ memL q A = false := by
  intro L
  induction L with
  | nil => intro h; cases h
  | cons p L ih =>
    intro h
    have h' : pickO (memL p A) (findMiss A L) (some p) = some q := h
    cases hp : memL p A with
    | true =>
      rw [hp] at h'
      have r := ih h'
      exact And.intro (Or.inr r.1) r.2
    | false =>
      rw [hp] at h'
      have e : p = q := Option.some.inj h'
      rw [← e]
      exact And.intro (Or.inl rfl) hp

/-- Fewer than 2^m tables miss some table of length m. -/
theorem missing (m : Nat) (A : List (List Bool)) (h : A.length < pow2 m) :
    Exists fun p : List Bool => p.length = m /\ memL p A = false := by
  cases hf : findMiss A (allBits m) with
  | none =>
    have hle := pigeon (allBits m) A (nodup_allBits m) (findMiss_none A (allBits m) hf)
    rw [length_allBits] at hle
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hle))
  | some p =>
    have r := findMiss_some A p (allBits m) hf
    exact Exists.intro p (And.intro (allBits_len m p r.1) r.2)

end Found.Pnp17

#print axioms Found.Pnp17.eqL_refl
#print axioms Found.Pnp17.eqL_eq
#print axioms Found.Pnp17.or_l
#print axioms Found.Pnp17.erase_len
#print axioms Found.Pnp17.mem_erase
#print axioms Found.Pnp17.mem_of_InL
#print axioms Found.Pnp17.pigeon
#print axioms Found.Pnp17.nodup_mapC
#print axioms Found.Pnp17.InL_app_l'
#print axioms Found.Pnp17.nodup_app
#print axioms Found.Pnp17.nodup_allBits
#print axioms Found.Pnp17.findMiss_none
#print axioms Found.Pnp17.findMiss_some
#print axioms Found.Pnp17.missing
