/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 323. found/Owf323 -- the search behind Yao's law as a plain function
  (T332L, weak to strong, 6; YaoLawB in RMN, Y1).

  The search program of Owf322.YaoLawB sees f x and its advice.  It goes through the advice list
  tl and, for each entry (p, adv) and each k in splits T, builds the input U of the direct-product
  inverter B (the images of the other blocks around f x), runs B with budget pe e n, reads the
  block p.1 of the answer and keeps it when its image is f x.  The first kept answer is returned.
    * firstSome, firstSome_ex, firstSome_out: the first defined value in a list;
    * U, chk, cand, ySearch: the search as a function of f x;
    * hit_search: Hit gives a defined search result whose image is f x.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf322

namespace Found.Owf323

open Found.Pnp3 (OM PE pe)
open Found.Owf1 (beqL invOut)
open Found.Owf2 (beqL_refl)
open Found.Owf13 (Fimg)
open Found.Owf14 (splits blk)
open Found.Owf18 (Hit)

def firstSome {a b : Type} (g : a -> Option b) : List a -> Option b
  | [] => none
  | x :: l =>
    match g x with
    | some y => some y
    | none => firstSome g l

theorem firstSome_cons_some {a b : Type} (g : a -> Option b) (x : a) (l : List a) (y : b)
    (h : g x = some y) : firstSome g (x :: l) = some y := by
  show (match g x with | some y => some y | none => firstSome g l) = some y
  rw [h]

theorem firstSome_cons_none {a b : Type} (g : a -> Option b) (x : a) (l : List a)
    (h : g x = none) : firstSome g (x :: l) = firstSome g l := by
  show (match g x with | some y => some y | none => firstSome g l) = firstSome g l
  rw [h]

theorem firstSome_ex {a b : Type} (g : a -> Option b) : forall (L : List a) (x0 : a) (y0 : b),
    x0 ∈ L -> g x0 = some y0 -> Exists fun y => firstSome g L = some y
  | [], _, _, h, _ => by cases h
  | x :: l, x0, y0, h, hg => by
    cases e : g x with
    | some y => exact Exists.intro y (firstSome_cons_some g x l y e)
    | none =>
      cases h with
      | head =>
        rw [hg] at e
        cases e
      | tail _ h' =>
        have ⟨y, hy⟩ := firstSome_ex g l x0 y0 h' hg
        exact Exists.intro y ((firstSome_cons_none g x l e).trans hy)

theorem firstSome_out {a b : Type} (g : a -> Option b) : forall (L : List a) (y : b),
    firstSome g L = some y -> Exists fun x => x ∈ L /\ g x = some y
  | [], _, h => by cases h
  | x :: l, y, h => by
    cases e : g x with
    | some y' =>
      rw [firstSome_cons_some g x l y' e] at h
      cases h
      exact Exists.intro x (And.intro (List.Mem.head _) e)
    | none =>
      rw [firstSome_cons_none g x l e] at h
      have ⟨x', hx', hg⟩ := firstSome_out g l y h
      exact Exists.intro x' (And.intro (List.Mem.tail _ hx') hg)

/-- The input of B for the entry (p, adv), the trial k and the image y. -/
def U (f : List Bool -> List Bool) (n : Nat) (p : Nat × Nat) (adv : List Bool) (k : Nat × Nat)
    (y : List Bool) : List Bool :=
  Fimg n f p.1 (List.take (n * p.1) (blk (n * p.1 + n * p.2) k.1 adv)) ++
    (y ++ Fimg n f p.2 (List.drop (n * p.1) (blk (n * p.1 + n * p.2) k.1 adv)))

/-- Keep the block p1 of an answer when its image is y. -/
def chk (f : List Bool -> List Bool) (n p1 : Nat) (y : List Bool) : Option (List Bool) -> Option (List Bool)
  | none => none
  | some z =>
    match beqL (f (blk n p1 z)) y with
    | true => some (blk n p1 z)
    | false => none

theorem chk_spec (f : List Bool -> List Bool) (n p1 : Nat) (y : List Bool) :
    forall (o : Option (List Bool)) (a : List Bool), chk f n p1 y o = some a -> beqL (f a) y = true
  | none, _, h => by cases h
  | some z, a, h => by
    cases e : beqL (f (blk n p1 z)) y with
    | true =>
      have h' : (match beqL (f (blk n p1 z)) y with
          | true => some (blk n p1 z)
          | false => none) = some a := h
      rw [e] at h'
      cases h'
      exact e
    | false =>
      have h' : (match beqL (f (blk n p1 z)) y with
          | true => some (blk n p1 z)
          | false => none) = some a := h
      rw [e] at h'
      cases h'

section
variable (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (B : M.Prog)
  (e : PE) (n : Nat) (advB : List Bool) (y : List Bool)

def cand (pa : (Nat × Nat) × List Bool) (k : Nat × Nat) : Option (List Bool) :=
  chk f n pa.1.1 y (M.run B (pe e n) (encA advB (U f n pa.1 pa.2 k y)))

def ySearch (T : Nat) (tl : List ((Nat × Nat) × List Bool)) : Option (List Bool) :=
  firstSome (fun pa => firstSome (cand M encA f B e n advB y pa) (splits T)) tl

end

theorem search_ok (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (B : M.Prog) (e : PE) (n T : Nat) (advB y : List Bool) (tl : List ((Nat × Nat) × List Bool))
    (a : List Bool) (h : ySearch M encA f B e n advB y T tl = some a) : beqL (f a) y = true := by
  have ⟨pa, _, h1⟩ := firstSome_out _ tl a h
  have ⟨k, _, h2⟩ := firstSome_out _ (splits T) a h1
  exact chk_spec f n pa.1.1 y _ a h2

theorem hit_search (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (B : M.Prog) (e : PE) (n m T : Nat) (advB : List Bool) (tl : List ((Nat × Nat) × List Bool))
    (x : List Bool) (h : Hit M encA f B e n m T advB tl x) :
    Exists fun a => ySearch M encA f B e n advB (f x) T tl = some a /\ invOut f x (some a) = true := by
  have ⟨p, adv, hmem, _, k, hk, z, hz, hfz⟩ := h
  have hc : cand M encA f B e n advB (f x) (p, adv) k = some (blk n p.1 z) := by
    have hz' : M.run B (pe e n) (encA advB (U f n p adv k (f x))) = some z := hz
    show chk f n p.1 (f x) (M.run B (pe e n) (encA advB (U f n p adv k (f x)))) = _
    rw [hz']
    show (match beqL (f (blk n p.1 z)) (f x) with
      | true => some (blk n p.1 z)
      | false => none) = _
    rw [hfz, beqL_refl]
  have ⟨b, hb⟩ := firstSome_ex _ (splits T) k _ hk hc
  have ⟨a, ha⟩ := firstSome_ex (fun pa => firstSome (cand M encA f B e n advB (f x) pa) (splits T)) tl
    (p, adv) b hmem hb
  exact Exists.intro a (And.intro ha (search_ok M encA f B e n T advB (f x) tl a ha))

end Found.Owf323

#print axioms Found.Owf323.firstSome_cons_some
#print axioms Found.Owf323.firstSome_cons_none
#print axioms Found.Owf323.firstSome_ex
#print axioms Found.Owf323.firstSome_out
#print axioms Found.Owf323.chk_spec
#print axioms Found.Owf323.search_ok
#print axioms Found.Owf323.hit_search
