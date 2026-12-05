/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 95. found/Pnp95 -- a clause that loses s pigeons and keeps u remaining pigeons
  covers at least s * u (pigeon, free hole) pairs (proof complexity ladder, step 1: general
  resolution; the width step of Beame--Pitassi).

  covB n C i j: C holds x(i, j), or holds not x(a, j) for some pigeon a other than i (the
  monotone form of C names the pair (i, j)). covCnt n rho C counts the pairs with i remaining
  and j a free hole. Proved:
    * inj_count: an injective map from a counted set into another counts at most the second;
    * cntI_split: a count splits along any Bool test;
    * sumI_ge: a sum of rows each at least m over a set of size c is at least m * c;
    * row_ge: a pigeon the clause loses has a row of at least u covered free holes;
    * width: cntP C * u <= covCnt C, where u counts the remaining pigeons C keeps;
    * split_rem: cntP C + u = the number of remaining pigeons.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp94

namespace Found.Pnp95

open Found.RootComp (Clause evalClause)
open Found.Pnp62 (memL)
open Found.Pnp65 (var cntI bv anyI anyI_true)
open Found.Pnp87 (optEq asgP)
open Found.Pnp90 (Crit isNone isNone_eq)
open Found.Pnp91 (pigsB pigs_sound)
open Found.Pnp92 (cov_of_pigs)
open Found.Pnp93 (cntP add4)
open Found.Pnp94 (freeH remP Good cntI_off cntI_agree)

def covB (n : Nat) (C : Clause) (i j : Nat) : Bool :=
  memL (true, var n i j) C || anyI (fun a => !(Nat.beq a i) && memL (false, var n a j) C) (n + 1)

def sumI (h : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => sumI h k + h k

def rowC (n : Nat) (rho : Nat -> Option Nat) (C : Clause) (i : Nat) : Nat :=
  cntI (fun j => remP rho i && freeH n rho j && covB n C i j) n

def covCnt (n : Nat) (rho : Nat -> Option Nat) (C : Clause) : Nat := sumI (rowC n rho C) (n + 1)

/-- Remaining pigeons the clause keeps. -/
def nonP (n : Nat) (rho : Nat -> Option Nat) (C : Clause) (a : Nat) : Bool := remP rho a && !(pigsB n rho C a)

def optGet : Option Nat -> Nat
  | none => 0
  | some j => j

theorem inj_count (A : Nat -> Bool) (f : Nat -> Nat) (M : Nat) :
    forall N (B : Nat -> Bool), (forall x, x < N -> A x = true -> f x < M /\ B (f x) = true) ->
      (forall x y, x < N -> y < N -> A x = true -> A y = true -> f x = f y -> x = y) ->
      cntI A N <= cntI B M
  | 0, _, _, _ => Nat.zero_le _
  | N + 1, B, hm, hi => by
    show cntI A N + bv (A N) <= cntI B M
    cases eN : A N with
    | false =>
      exact inj_count A f M N B (fun x hx => hm x (Nat.lt_succ_of_lt hx))
        (fun x y hx hy => hi x y (Nat.lt_succ_of_lt hx) (Nat.lt_succ_of_lt hy))
    | true =>
      have pN := hm N (Nat.lt_succ_self N) eN
      let B' : Nat -> Bool := fun y => B y && !(Nat.beq y (f N))
      have ih : cntI A N <= cntI B' M := by
        refine inj_count A f M N B' ?_ (fun x y hx hy => hi x y (Nat.lt_succ_of_lt hx) (Nat.lt_succ_of_lt hy))
        intro x hx hA
        have px := hm x (Nat.lt_succ_of_lt hx) hA
        refine And.intro px.1 ?_
        show (B (f x) && !(Nat.beq (f x) (f N))) = true
        have ne : Nat.beq (f x) (f N) = false := Found.Pnp2.beq_false_of_ne _ _ (fun e => by
          have t := hi x N (Nat.lt_succ_of_lt hx) (Nat.lt_succ_self N) hA eN e
          rw [t] at hx
          exact Nat.lt_irrefl N hx)
        rw [px.2, ne]; rfl
      have off : cntI B M = cntI B' M + 1 := by
        refine cntI_off B B' (f N) pN.2 ?_ ?_ M pN.1
        · show (B (f N) && !(Nat.beq (f N) (f N))) = false
          rw [Found.Pnp62.beq_refl]
          cases B (f N) <;> rfl
        · intro j hj
          show B j = (B j && !(Nat.beq j (f N)))
          rw [hj]
          cases B j <;> rfl
      rw [off]
      exact Nat.succ_le_succ ih

theorem cntI_split (g h : Nat -> Bool) : forall k,
    cntI g k = cntI (fun j => g j && h j) k + cntI (fun j => g j && !(h j)) k
  | 0 => rfl
  | k + 1 => by
    show cntI g k + bv (g k) = (cntI (fun j => g j && h j) k + bv (g k && h k)) + (cntI (fun j => g j && !(h j)) k + bv (g k && !(h k)))
    rw [cntI_split g h k, add4 (cntI _ k) (bv _) (cntI _ k) (bv _)]
    cases g k <;> cases h k <;> rfl

theorem sumI_ge (h : Nat -> Nat) (P : Nat -> Bool) (m : Nat) : forall k,
    (forall i, i < k -> P i = true -> m <= h i) -> m * cntI P k <= sumI h k
  | 0, _ => Nat.le_refl 0
  | k + 1, hh => by
    have ih := sumI_ge h P m k (fun i hi => hh i (Nat.lt_succ_of_lt hi))
    show m * (cntI P k + bv (P k)) <= sumI h k + h k
    cases e : P k with
    | false => exact Nat.le_trans ih (Nat.le_add_right _ _)
    | true => exact Nat.add_le_add ih (hh k (Nat.lt_succ_self k) e)

theorem free_of_crit (n : Nat) (rho : Nat -> Option Nat) (i a j : Nat) (g : Nat -> Option Nat) (hc : Crit n rho i g)
    (ha : a < n + 1) (hr : rho a = none) (hj : g a = some j) : freeH n rho j = true := by
  have hz : anyI (fun b => optEq (rho b) j) (n + 1) = false := by
    refine Found.Pnp66.anyI_none _ (n + 1) ?_
    intro b hb
    cases eb : rho b with
    | none => rfl
    | some c =>
      show Nat.beq c j = false
      cases ec : Nat.beq c j with
      | false => rfl
      | true =>
        have cj : c = j := Found.Pnp2.beq_eq c j ec
        rw [cj] at eb
        have bi : Nat.beq b i = false := Found.Pnp2.beq_false_of_ne b i (fun e => by
          rw [e, hc.ri] at eb; cases eb)
        have gb := hc.fixed b j hb bi eb
        have t := hc.inj b a j hb ha gb hj
        rw [t, hr] at eb
        cases eb
  show (!(anyI (fun b => optEq (rho b) j) (n + 1))) = true
  rw [hz]; rfl

theorem row_ge (n : Nat) (rho : Nat -> Option Nat) (C : Clause) (i : Nat) (hp : pigsB n rho C i = true) :
    cntI (nonP n rho C) (n + 1) <= rowC n rho C i := by
  cases pigs_sound n rho C i hp with
  | intro g hg =>
    have hc := hg.1
    have gsome : forall a, a < n + 1 -> nonP n rho C a = true ->
        rho a = none /\ pigsB n rho C a = false /\ Nat.beq a i = false /\ Exists fun j => g a = some j /\ j < n := by
      intro a ha hA
      have r : rho a = none := isNone_eq _ (Found.Pnp62.and_l hA)
      have np : pigsB n rho C a = false := Found.Pnp91.not_true (Found.Pnp62.and_r hA)
      have ai : Nat.beq a i = false := Found.Pnp2.beq_false_of_ne a i (fun e => by
        rw [e, hp] at np; cases np)
      exact And.intro r (And.intro np (And.intro ai (hc.free a ha ai r)))
    refine inj_count _ (fun a => optGet (g a)) n (n + 1) _ ?_ ?_
    · intro a ha hA
      have s := gsome a ha hA
      cases s.2.2.2 with
      | intro j hj =>
        show optGet (g a) < n /\ (remP rho i && freeH n rho (optGet (g a)) && covB n C i (optGet (g a))) = true
        rw [hj.1]
        refine And.intro hj.2 ?_
        have ri : remP rho i = true := by show isNone (rho i) = true; rw [hc.ri]; rfl
        have fr := free_of_crit n rho i a j g hc ha s.1 hj.1
        have cv : covB n C i j = true := by
          cases cov_of_pigs n rho C i a j g hc hg.2 ha s.2.2.1 s.1 hj.1 s.2.1 with
          | inl h1 => exact Found.Pnp62.or_l h1
          | inr h2 =>
            apply Found.Pnp62.or_r
            refine anyI_true _ a ?_ (n + 1) ha
            show (!(Nat.beq a i) && memL (false, var n a j) C) = true
            rw [s.2.2.1, h2]; rfl
        show (remP rho i && freeH n rho j && covB n C i j) = true
        rw [ri, fr, cv]; rfl
    · intro x y hx hy hAx hAy e
      cases (gsome x hx hAx).2.2.2 with
      | intro jx hjx =>
        cases (gsome y hy hAy).2.2.2 with
        | intro jy hjy =>
          have e' : optGet (g x) = optGet (g y) := e
          rw [hjx.1, hjy.1] at e'
          have e2 : jx = jy := e'
          rw [e2] at hjx
          exact hc.inj x y jy hx hy hjx.1 hjy.1

theorem width (n : Nat) (rho : Nat -> Option Nat) (C : Clause) :
    cntP n rho C * cntI (nonP n rho C) (n + 1) <= covCnt n rho C := by
  have t := sumI_ge (rowC n rho C) (pigsB n rho C) (cntI (nonP n rho C) (n + 1)) (n + 1)
    (fun i _ hp => row_ge n rho C i hp)
  rw [Nat.mul_comm]
  exact t

theorem split_rem (n : Nat) (rho : Nat -> Option Nat) (C : Clause) :
    cntP n rho C + cntI (nonP n rho C) (n + 1) = cntI (remP rho) (n + 1) := by
  rw [cntI_split (remP rho) (pigsB n rho C) (n + 1)]
  have e : cntI (fun j => remP rho j && pigsB n rho C j) (n + 1) = cntP n rho C := by
    refine cntI_agree _ _ (n + 1) ?_
    intro j _
    cases ep : pigsB n rho C j with
    | false => show (remP rho j && false) = false; cases remP rho j <;> rfl
    | true =>
      cases pigs_sound n rho C j ep with
      | intro g hg =>
        show (isNone (rho j) && true) = true
        rw [hg.1.ri]; rfl
  rw [e]
  rfl

end Found.Pnp95

#print axioms Found.Pnp95.inj_count
#print axioms Found.Pnp95.cntI_split
#print axioms Found.Pnp95.sumI_ge
#print axioms Found.Pnp95.free_of_crit
#print axioms Found.Pnp95.row_ge
#print axioms Found.Pnp95.width
#print axioms Found.Pnp95.split_rem
