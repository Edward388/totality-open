/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 90. found/Pnp90 -- critical pigeon maps as a Bool check (proof complexity
  ladder, step 1: general resolution).

  A restriction rho fixes some pigeons in holes (rho a = some j) and leaves the others
  (rho a = none). A critical map for a remaining pigeon i: i has no hole, every other
  remaining pigeon has one, the fixed pigeons keep theirs, holes are below n and no two
  pigeons share a hole. Crit is the Prop form on functions, critB the Bool form on lists.
  Proved:
    * allI_true, allI_of: bounded Bool conjunction;
    * listOf, nthO_listOf: the list of a function;
    * critB_sound: critB n rho i l = true -> Crit n rho i (nthO l);
    * critB_complete: Crit n rho i g -> critB n rho i (listOf g (n + 1)) = true;
    * listOf_ok, listOf_len: the list of a critical map is in allMaps.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp89

namespace Found.Pnp90

open Found.Pnp87 (Inj optEq optEq_some optEq_of)
open Found.Pnp89 (nthO allOk okE)
open Found.Pnp76 (or_true_cases or_true_l or_true_r)

def allI (g : Nat -> Bool) : Nat -> Bool
  | 0 => true
  | k + 1 => allI g k && g k

theorem allI_true (g : Nat -> Bool) : forall k, allI g k = true -> forall x, x < k -> g x = true
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | k + 1, h, x, hx => by
    have h' : (allI g k && g k) = true := h
    cases Nat.lt_or_ge x k with
    | inl l => exact allI_true g k (Found.Pnp62.and_l h') x l
    | inr r =>
      have e : x = k := Nat.le_antisymm (Nat.le_of_lt_succ hx) r
      rw [e]; exact Found.Pnp62.and_r h'

theorem allI_of (g : Nat -> Bool) : forall k, (forall x, x < k -> g x = true) -> allI g k = true
  | 0, _ => rfl
  | k + 1, h => Found.Pnp87.and_true' (allI_of g k (fun x hx => h x (Nat.lt_succ_of_lt hx))) (h k (Nat.lt_succ_self k))

def isNone : Option Nat -> Bool
  | none => true
  | some _ => false

def isSomeLt (n : Nat) : Option Nat -> Bool
  | none => false
  | some j => Nat.blt j n

/-- Entry a of a critical map for i, given rho a. -/
def entryB (n : Nat) (r : Option Nat) (o : Option Nat) : Bool :=
  match r with
  | none => isSomeLt n o
  | some j => optEq o j && Nat.blt j n

def sameSome : Option Nat -> Option Nat -> Bool
  | some a, some b => Nat.beq a b
  | none, _ => false
  | some _, none => false

def injB (n : Nat) (g : Nat -> Option Nat) : Bool :=
  allI (fun a => allI (fun b => Nat.beq a b || !sameSome (g a) (g b)) (n + 1)) (n + 1)

def critF (n : Nat) (rho : Nat -> Option Nat) (i : Nat) (g : Nat -> Option Nat) : Bool :=
  isNone (g i) && isNone (rho i) && Nat.blt i (n + 1) &&
    allI (fun a => Nat.beq a i || entryB n (rho a) (g a)) (n + 1) && injB n g

def critB (n : Nat) (rho : Nat -> Option Nat) (i : Nat) (l : List (Option Nat)) : Bool := critF n rho i (nthO l)

/-- The Prop form. -/
structure Crit (n : Nat) (rho : Nat -> Option Nat) (i : Nat) (g : Nat -> Option Nat) : Prop where
  gi : g i = none
  ri : rho i = none
  il : i < n + 1
  free : forall a, a < n + 1 -> Nat.beq a i = false -> rho a = none -> Exists fun j => g a = some j /\ j < n
  fixed : forall a j, a < n + 1 -> Nat.beq a i = false -> rho a = some j -> g a = some j
  inj : Inj n g
  rng : forall a j, a < n + 1 -> g a = some j -> j < n

theorem blt_lt (a b : Nat) (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem lt_blt (a b : Nat) (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

theorem isNone_eq (o : Option Nat) (h : isNone o = true) : o = none := by
  cases o with
  | none => rfl
  | some _ => exact Bool.noConfusion h

theorem sameSome_of (a b : Option Nat) (j : Nat) (ha : a = some j) (hb : b = some j) : sameSome a b = true := by
  rw [ha, hb]; exact Found.Pnp62.beq_refl j

theorem critF_sound (n : Nat) (rho : Nat -> Option Nat) (i : Nat) (g : Nat -> Option Nat)
    (h : critF n rho i g = true) : Crit n rho i g := by
  have h5 := Found.Pnp62.and_r h
  have h4 := Found.Pnp62.and_r (Found.Pnp62.and_l h)
  have h3 := Found.Pnp62.and_r (Found.Pnp62.and_l (Found.Pnp62.and_l h))
  have h2 := Found.Pnp62.and_r (Found.Pnp62.and_l (Found.Pnp62.and_l (Found.Pnp62.and_l h)))
  have h1 := Found.Pnp62.and_l (Found.Pnp62.and_l (Found.Pnp62.and_l (Found.Pnp62.and_l h)))
  have ent : forall a, a < n + 1 -> Nat.beq a i = false -> entryB n (rho a) (g a) = true := by
    intro a ha hai
    have t := allI_true _ (n + 1) h4 a ha
    rw [hai] at t
    exact t
  have injP : forall a b, a < n + 1 -> b < n + 1 -> (Nat.beq a b || !sameSome (g a) (g b)) = true :=
    fun a b ha hb => allI_true _ (n + 1) (allI_true _ (n + 1) h5 a ha) b hb
  refine Crit.mk (isNone_eq _ h1) (isNone_eq _ h2) (blt_lt _ _ h3) ?_ ?_ ?_ ?_
  · intro a ha hai hr
    have t := ent a ha hai
    rw [hr] at t
    have t' : isSomeLt n (g a) = true := t
    cases e : g a with
    | none => rw [e] at t'; exact Bool.noConfusion t'
    | some j => rw [e] at t'; exact Exists.intro j (And.intro rfl (blt_lt j n t'))
  · intro a j ha hai hr
    have t := ent a ha hai
    rw [hr] at t
    have t' : (optEq (g a) j && Nat.blt j n) = true := t
    have t1 := Found.Pnp62.and_l t'
    cases e : g a with
    | none => rw [e] at t1; exact Bool.noConfusion t1
    | some c => rw [e] at t1; rw [optEq_some c j t1]
  · intro a b j ha hb hga hgb
    have t := injP a b ha hb
    rw [sameSome_of _ _ j hga hgb] at t
    cases e : Nat.beq a b with
    | true => exact Found.Pnp2.beq_eq a b e
    | false => rw [e] at t; exact Bool.noConfusion t
  · intro a j ha hga
    cases eai : Nat.beq a i with
    | true =>
      rw [Found.Pnp2.beq_eq a i eai, isNone_eq _ h1] at hga
      cases hga
    | false =>
      have t := ent a ha eai
      cases er : rho a with
      | none =>
        rw [er] at t
        have t' : isSomeLt n (g a) = true := t
        rw [hga] at t'
        exact blt_lt j n t'
      | some c =>
        rw [er] at t
        have t' : (optEq (g a) c && Nat.blt c n) = true := t
        rw [hga] at t'
        rw [optEq_some j c (Found.Pnp62.and_l t')]
        exact blt_lt c n (Found.Pnp62.and_r t')

theorem critF_complete (n : Nat) (rho : Nat -> Option Nat) (i : Nat) (g : Nat -> Option Nat)
    (h : Crit n rho i g) : critF n rho i g = true := by
  have e1 : isNone (g i) = true := by rw [h.gi]; rfl
  have e2 : isNone (rho i) = true := by rw [h.ri]; rfl
  have e4 : allI (fun a => Nat.beq a i || entryB n (rho a) (g a)) (n + 1) = true := by
    refine allI_of _ (n + 1) (fun a ha => ?_)
    cases eai : Nat.beq a i with
    | true => rfl
    | false =>
      show entryB n (rho a) (g a) = true
      cases er : rho a with
      | none =>
        cases h.free a ha eai er with
        | intro j hj =>
          show isSomeLt n (g a) = true
          rw [hj.1]; exact lt_blt j n hj.2
      | some c =>
        have hg := h.fixed a c ha eai er
        show (optEq (g a) c && Nat.blt c n) = true
        rw [hg]
        exact Found.Pnp87.and_true' (Found.Pnp62.beq_refl c) (lt_blt c n (h.rng a c ha hg))
  have e5 : injB n g = true := by
    refine allI_of _ (n + 1) (fun a ha => allI_of _ (n + 1) (fun b hb => ?_))
    cases eab : Nat.beq a b with
    | true => rfl
    | false =>
      show (!sameSome (g a) (g b)) = true
      cases ga : g a with
      | none => rfl
      | some x =>
        cases gb : g b with
        | none => rfl
        | some y =>
          cases exy : Nat.beq x y with
          | false => show (!Nat.beq x y) = true; rw [exy]; rfl
          | true =>
            have ey := Found.Pnp2.beq_eq x y exy
            rw [ey] at ga
            have eq := h.inj a b y ha hb ga gb
            rw [eq, Found.Pnp62.beq_refl] at eab
            exact Bool.noConfusion eab
  show (isNone (g i) && isNone (rho i) && Nat.blt i (n + 1) &&
    allI (fun a => Nat.beq a i || entryB n (rho a) (g a)) (n + 1) && injB n g) = true
  rw [e1, e2, lt_blt i (n + 1) h.il, e4, e5]
  rfl

/-! ## lists of functions -/

def listFrom (g : Nat -> Option Nat) (s : Nat) : Nat -> List (Option Nat)
  | 0 => []
  | k + 1 => g s :: listFrom g (s + 1) k

theorem nthO_listFrom (g : Nat -> Option Nat) : forall k s a, a < k -> nthO (listFrom g s k) a = g (s + a)
  | 0, _, a, h => absurd h (Nat.not_lt_zero a)
  | k + 1, s, 0, _ => rfl
  | k + 1, s, a + 1, h => by
    show nthO (listFrom g (s + 1) k) a = g (s + (a + 1))
    rw [nthO_listFrom g k (s + 1) a (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm s 1 a, Nat.add_assoc]

theorem listFrom_len (g : Nat -> Option Nat) : forall k s, (listFrom g s k).length = k
  | 0, _ => rfl
  | k + 1, s => congrArg Nat.succ (listFrom_len g k (s + 1))

theorem listFrom_ok (n : Nat) (g : Nat -> Option Nat) : forall k s,
    (forall a, a < k -> okE n (g (s + a))) -> allOk n (listFrom g s k)
  | 0, _, _ => True.intro
  | k + 1, s, h => And.intro (h 0 (Nat.zero_lt_succ k))
      (listFrom_ok n g k (s + 1) (fun a ha => by
        have t := h (a + 1) (Nat.succ_lt_succ ha)
        rw [Nat.add_assoc, Nat.add_comm 1 a]
        exact t))

/-- Crit depends on g only below n + 1. -/
theorem crit_congr (n : Nat) (rho : Nat -> Option Nat) (i : Nat) (g g' : Nat -> Option Nat)
    (he : forall a, a < n + 1 -> g a = g' a) (h : Crit n rho i g) : Crit n rho i g' := by
  refine Crit.mk ((he i h.il).symm.trans h.gi) h.ri h.il ?_ ?_ ?_ ?_
  · intro a ha hai hr
    cases h.free a ha hai hr with
    | intro j hj => exact Exists.intro j (And.intro ((he a ha).symm.trans hj.1) hj.2)
  · intro a j ha hai hr; exact (he a ha).symm.trans (h.fixed a j ha hai hr)
  · intro a b j ha hb h1 h2; exact h.inj a b j ha hb ((he a ha).trans h1) ((he b hb).trans h2)
  · intro a j ha h1; exact h.rng a j ha ((he a ha).trans h1)

theorem crit_list (n : Nat) (rho : Nat -> Option Nat) (i : Nat) (g : Nat -> Option Nat) (h : Crit n rho i g) :
    critB n rho i (listFrom g 0 (n + 1)) = true /\ allOk n (listFrom g 0 (n + 1)) /\
    (listFrom g 0 (n + 1)).length = n + 1 /\ forall a, a < n + 1 -> nthO (listFrom g 0 (n + 1)) a = g a := by
  have hn : forall a, a < n + 1 -> nthO (listFrom g 0 (n + 1)) a = g a := fun a ha => by
    rw [nthO_listFrom g (n + 1) 0 a ha, Nat.zero_add]
  refine And.intro ?_ (And.intro ?_ (And.intro (listFrom_len g (n + 1) 0) hn))
  · exact critF_complete n rho i _ (crit_congr n rho i g _ (fun a ha => (hn a ha).symm) h)
  · refine listFrom_ok n g (n + 1) 0 (fun a ha => ?_)
    rw [Nat.zero_add]
    cases e : g a with
    | none => exact True.intro
    | some j => exact h.rng a j ha e

end Found.Pnp90

#print axioms Found.Pnp90.allI_true
#print axioms Found.Pnp90.allI_of
#print axioms Found.Pnp90.blt_lt
#print axioms Found.Pnp90.lt_blt
#print axioms Found.Pnp90.isNone_eq
#print axioms Found.Pnp90.sameSome_of
#print axioms Found.Pnp90.critF_sound
#print axioms Found.Pnp90.critF_complete
#print axioms Found.Pnp90.nthO_listFrom
#print axioms Found.Pnp90.listFrom_len
#print axioms Found.Pnp90.listFrom_ok
#print axioms Found.Pnp90.crit_congr
#print axioms Found.Pnp90.crit_list
