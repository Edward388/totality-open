/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 133. found/Pnp133 -- partial matchings between pigeons and holes (proof complexity
  ladder, step 3: bounded-depth Frege and the pigeonhole principle).

  A pair (i, j) matches pigeon i with hole j. Two pairs are consistent when they share the
  pigeon exactly when they share the hole. A partial matching over pigeon list Pg and hole
  list Hl is a list of pairwise consistent pairs in Pg x Hl (repetitions allowed: it is read as
  a set); two matchings are compatible when all their pairs are consistent. Proved:
    * cons_symm, compat_symm, compat_mono, compat_app, mt_app: compatibility and unions;
    * rmv, len_rmv_le, len_rmv_lt, mem_rmv: removing a number from a list;
    * free_hole: a list of fewer than |Hl| numbers misses a hole of a duplicate-free Hl;
    * free_pair: a matching smaller than |Hl| that does not use pigeon i is compatible with
      (i, j) for some hole j in Hl.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp132

namespace Found.Pnp133

open Found.Pnp115 (Pw anyL mem_cons_cases beq_eq beq_self)
open Found.Pnp116 (mem_app mem_app_l mem_app_r len_app)
open Found.Pnp120 (mapL mem_mapL)
open Found.Pnp123 (Dist)
open Found.Pnp124 (len_mapL)
open Found.Pnp127 (mem_mapL_inv)

def Cons (p q : Nat × Nat) : Prop := (p.1 = q.1 -> p.2 = q.2) /\ (p.2 = q.2 -> p.1 = q.1)

def Compat (s t : List (Nat × Nat)) : Prop := forall p, p ∈ s -> forall q, q ∈ t -> Cons p q

structure Mt (Pg Hl : List Nat) (r : List (Nat × Nat)) : Prop where
  rng : forall p, p ∈ r -> p.1 ∈ Pg /\ p.2 ∈ Hl
  cons : Compat r r

theorem cons_symm (p q : Nat × Nat) (h : Cons p q) : Cons q p :=
  And.intro (fun e => (h.1 e.symm).symm) (fun e => (h.2 e.symm).symm)

theorem compat_symm (s t : List (Nat × Nat)) (h : Compat s t) : Compat t s :=
  fun p hp q hq => cons_symm q p (h q hq p hp)

theorem compat_mono (s t s' t' : List (Nat × Nat)) (h : Compat s t)
    (hs : forall p, p ∈ s' -> p ∈ s) (ht : forall q, q ∈ t' -> q ∈ t) : Compat s' t' :=
  fun p hp q hq => h p (hs p hp) q (ht q hq)

theorem compat_app (s t u : List (Nat × Nat)) (h1 : Compat s u) (h2 : Compat t u) : Compat (s ++ t) u :=
  fun p hp q hq => by
    cases mem_app p s t hp with
    | inl a => exact h1 p a q hq
    | inr b => exact h2 p b q hq

theorem compat_app_r (s t u : List (Nat × Nat)) (h1 : Compat s t) (h2 : Compat s u) : Compat s (t ++ u) :=
  compat_symm _ _ (compat_app t u s (compat_symm _ _ h1) (compat_symm _ _ h2))

theorem mt_app (Pg Hl : List Nat) (s t : List (Nat × Nat)) (hs : Mt Pg Hl s) (ht : Mt Pg Hl t)
    (h : Compat s t) : Mt Pg Hl (s ++ t) := by
  refine Mt.mk (fun p hp => ?_) ?_
  · cases mem_app p s t hp with
    | inl a => exact hs.rng p a
    | inr b => exact ht.rng p b
  · exact compat_app s t (s ++ t) (compat_app_r s s t hs.cons h)
      (compat_app_r t s t (compat_symm _ _ h) ht.cons)

/-! Removing a number from a list. -/

def rmv (h : Nat) : List Nat -> List Nat
  | [] => []
  | x :: L => match Nat.beq h x with
    | true => rmv h L
    | false => x :: rmv h L

theorem len_rmv_le (h : Nat) : forall L : List Nat, (rmv h L).length <= L.length
  | [] => Nat.le_refl 0
  | x :: L => by
    cases e : Nat.beq h x with
    | true =>
      show (match Nat.beq h x with | true => rmv h L | false => x :: rmv h L).length <= L.length + 1
      rw [e]
      exact Nat.le_trans (len_rmv_le h L) (Nat.le_succ _)
    | false =>
      show (match Nat.beq h x with | true => rmv h L | false => x :: rmv h L).length <= L.length + 1
      rw [e]
      exact Nat.succ_le_succ (len_rmv_le h L)

theorem len_rmv_lt (h : Nat) : forall L : List Nat, h ∈ L -> (rmv h L).length + 1 <= L.length
  | [], m => nomatch m
  | x :: L, m => by
    cases e : Nat.beq h x with
    | true =>
      show (match Nat.beq h x with | true => rmv h L | false => x :: rmv h L).length + 1 <= L.length + 1
      rw [e]
      exact Nat.succ_le_succ (len_rmv_le h L)
    | false =>
      show (match Nat.beq h x with | true => rmv h L | false => x :: rmv h L).length + 1 <= L.length + 1
      rw [e]
      cases mem_cons_cases m with
      | inl q =>
        rw [q, beq_self] at e
        exact Bool.noConfusion e
      | inr m2 => exact Nat.succ_le_succ (len_rmv_lt h L m2)

theorem mem_rmv (h y : Nat) (hy : Not (y = h)) : forall L : List Nat, y ∈ L -> y ∈ rmv h L
  | [], m => nomatch m
  | x :: L, m => by
    cases e : Nat.beq h x with
    | true =>
      show y ∈ (match Nat.beq h x with | true => rmv h L | false => x :: rmv h L)
      rw [e]
      cases mem_cons_cases m with
      | inl q => exact absurd (q.trans (beq_eq h x e).symm) hy
      | inr m2 => exact mem_rmv h y hy L m2
    | false =>
      show y ∈ (match Nat.beq h x with | true => rmv h L | false => x :: rmv h L)
      rw [e]
      cases mem_cons_cases m with
      | inl q => rw [q]; exact List.Mem.head _
      | inr m2 => exact List.Mem.tail x (mem_rmv h y hy L m2)

theorem ne_of_beq_false (a b : Nat) (h : Nat.beq a b = false) : Not (a = b) := fun e => by
  rw [e, beq_self] at h
  exact Bool.noConfusion h

theorem not_mem_of_anyL (h : Nat) : forall L : List Nat, anyL (Nat.beq h) L = false -> h ∈ L -> False
  | [], _, m => nomatch m
  | x :: L, e, m => by
    have e' : (Nat.beq h x || anyL (Nat.beq h) L) = false := e
    cases ex : Nat.beq h x with
    | true => rw [ex] at e'; exact Bool.noConfusion e'
    | false =>
      rw [ex] at e'
      cases mem_cons_cases m with
      | inl q => exact ne_of_beq_false h x ex q
      | inr m2 => exact not_mem_of_anyL h L e' m2

theorem mem_of_anyL (h : Nat) : forall L : List Nat, anyL (Nat.beq h) L = true -> h ∈ L
  | [], e => Bool.noConfusion e
  | x :: L, e => by
    have e' : (Nat.beq h x || anyL (Nat.beq h) L) = true := e
    cases ex : Nat.beq h x with
    | true => rw [beq_eq h x ex]; exact List.Mem.head _
    | false =>
      rw [ex] at e'
      exact List.Mem.tail x (mem_of_anyL h L e')

/-- A list of fewer than |Hl| numbers misses some element of a duplicate-free Hl. -/
theorem free_hole : forall (Hl L : List Nat), Dist Hl -> L.length < Hl.length -> Exists fun j => j ∈ Hl /\ Not (j ∈ L)
  | [], L, _, hl => absurd hl (Nat.not_lt_zero _)
  | h :: Hl, L, hd, hl => by
    cases e : anyL (Nat.beq h) L with
    | false => exact Exists.intro h (And.intro (List.Mem.head Hl) (not_mem_of_anyL h L e))
    | true =>
      have hm := mem_of_anyL h L e
      have lt : (rmv h L).length < Hl.length := by
        have a := len_rmv_lt h L hm
        exact Nat.lt_of_succ_le (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ a) hl))
      cases free_hole Hl (rmv h L) hd.2 lt with
      | intro j hj =>
        have jh : Not (j = h) := fun q => hd.1 j hj.1 q.symm
        exact Exists.intro j (And.intro (List.Mem.tail h hj.1) (fun m => hj.2 (mem_rmv h j jh L m)))

/-- A small matching avoiding pigeon i is compatible with (i, j) for some hole j of Hl. -/
theorem free_pair (Hl : List Nat) (hd : Dist Hl) (r : List (Nat × Nat)) (hr : r.length < Hl.length)
    (i : Nat) (hi : forall p, p ∈ r -> Not (p.1 = i)) :
    Exists fun j => j ∈ Hl /\ Compat r [(i, j)] := by
  have hl : (mapL Prod.snd r).length < Hl.length := by rw [len_mapL]; exact hr
  cases free_hole Hl (mapL Prod.snd r) hd hl with
  | intro j hj =>
    refine Exists.intro j (And.intro hj.1 (fun p hp q hq => ?_))
    cases mem_cons_cases hq with
    | inr h2 => exact nomatch h2
    | inl e =>
      rw [e]
      refine And.intro (fun a => absurd a (hi p hp)) (fun b => ?_)
      have t := mem_mapL Prod.snd p r hp
      rw [b] at t
      exact absurd t hj.2

end Found.Pnp133

#print axioms Found.Pnp133.cons_symm
#print axioms Found.Pnp133.compat_symm
#print axioms Found.Pnp133.compat_mono
#print axioms Found.Pnp133.compat_app
#print axioms Found.Pnp133.compat_app_r
#print axioms Found.Pnp133.mt_app
#print axioms Found.Pnp133.len_rmv_le
#print axioms Found.Pnp133.len_rmv_lt
#print axioms Found.Pnp133.mem_rmv
#print axioms Found.Pnp133.ne_of_beq_false
#print axioms Found.Pnp133.not_mem_of_anyL
#print axioms Found.Pnp133.mem_of_anyL
#print axioms Found.Pnp133.free_hole
#print axioms Found.Pnp133.free_pair
