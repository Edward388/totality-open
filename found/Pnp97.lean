/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 97. found/Pnp97 -- averaging: some free pair is covered by many clauses of a
  list (proof complexity ladder, step 1: general resolution; the averaging step of
  Beame--Pitassi).

  For a list Ws of clauses with total covered pair count T = sum of covCnt over Ws, if T > 0
  there is a remaining pigeon i and a free hole j such that
      T <= (number of clauses of Ws covering (i, j)) * (free holes) * (remaining pigeons).
  The pair is found by a computed arg-max (no choice). Proved:
    * sumI_zero, sumI_add, sumI_ext, cntI_sumI: sum tools;
    * swap: a list sum of bounded sums is the bounded sum of list sums;
    * amax_ge, amax_succ_lt: the computed arg-max;
    * sum_le: a sum is at most its maximum times the size of its support;
    * avg: the averaging step.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp96

namespace Found.Pnp97

open Found.RootComp (Clause)
open Found.Pnp65 (cntI bv selN)
open Found.Pnp93 (add4)
open Found.Pnp94 (freeH remP)
open Found.Pnp95 (covB sumI rowC covCnt)
open Found.Pnp96 (sumI_le)

def lsum (h : Clause -> Nat) : List Clause -> Nat
  | [] => 0
  | D :: L => h D + lsum h L

def lcnt (p : Clause -> Bool) (L : List Clause) : Nat := lsum (fun D => bv (p D)) L

theorem sumI_zero : forall k, sumI (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => sumI_zero k

theorem sumI_add (a b : Nat -> Nat) : forall k, sumI (fun x => a x + b x) k = sumI a k + sumI b k
  | 0 => rfl
  | k + 1 => by
    show sumI (fun x => a x + b x) k + (a k + b k) = (sumI a k + a k) + (sumI b k + b k)
    rw [sumI_add a b k]
    exact add4 _ _ _ _

theorem sumI_ext (h h' : Nat -> Nat) (he : forall x, h x = h' x) : forall k, sumI h k = sumI h' k
  | 0 => rfl
  | k + 1 => by
    show sumI h k + h k = sumI h' k + h' k
    rw [sumI_ext h h' he k, he k]

theorem lsum_ext (h h' : Clause -> Nat) (he : forall D, h D = h' D) : forall L, lsum h L = lsum h' L
  | [] => rfl
  | D :: L => by
    show h D + lsum h L = h' D + lsum h' L
    rw [he D, lsum_ext h h' he L]

theorem lsum_zero (h : Clause -> Nat) (hz : forall D, h D = 0) : forall L, lsum h L = 0
  | [] => rfl
  | D :: L => by
    show h D + lsum h L = 0
    rw [hz D, lsum_zero h hz L]

theorem cntI_sumI (g : Nat -> Bool) : forall k, cntI g k = sumI (fun j => bv (g j)) k
  | 0 => rfl
  | k + 1 => by
    show cntI g k + bv (g k) = sumI (fun j => bv (g j)) k + bv (g k)
    rw [cntI_sumI g k]

theorem swap (f : Clause -> Nat -> Nat) (k : Nat) : forall L,
    lsum (fun D => sumI (f D) k) L = sumI (fun i => lsum (fun D => f D i) L) k
  | [] => (sumI_zero k).symm
  | D :: L => by
    show sumI (f D) k + lsum (fun D => sumI (f D) k) L = sumI (fun i => f D i + lsum (fun D => f D i) L) k
    rw [swap f k L]
    exact (sumI_add _ _ k).symm

theorem zero_mul' : forall m : Nat, 0 * m = 0
  | 0 => rfl
  | m + 1 => zero_mul' m

def amax (h : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => selN (Nat.blt (h (amax h k)) (h k)) k (amax h k)

theorem amax_le (h : Nat -> Nat) : forall k, amax h k <= k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    show selN (Nat.blt (h (amax h k)) (h k)) k (amax h k) <= k + 1
    cases Nat.blt (h (amax h k)) (h k) with
    | true => exact Nat.le_succ k
    | false => exact Nat.le_trans (amax_le h k) (Nat.le_succ k)

theorem amax_succ_lt (h : Nat -> Nat) (k : Nat) : amax h (k + 1) < k + 1 := by
  show selN (Nat.blt (h (amax h k)) (h k)) k (amax h k) < k + 1
  cases Nat.blt (h (amax h k)) (h k) with
  | true => exact Nat.lt_succ_self k
  | false => exact Nat.lt_succ_of_le (amax_le h k)

theorem amax_ge (h : Nat -> Nat) : forall k x, x < k -> h x <= h (amax h k)
  | 0, x, hx => absurd hx (Nat.not_lt_zero x)
  | k + 1, x, hx => by
    show h x <= h (selN (Nat.blt (h (amax h k)) (h k)) k (amax h k))
    cases e : Nat.blt (h (amax h k)) (h k) with
    | true =>
      have l := Found.Pnp90.blt_lt _ _ e
      show h x <= h k
      cases Nat.lt_or_ge x k with
      | inl lx => exact Nat.le_trans (amax_ge h k x lx) (Nat.le_of_lt l)
      | inr rx =>
        have ex : x = k := Nat.le_antisymm (Nat.le_of_lt_succ hx) rx
        rw [ex]; exact Nat.le_refl _
    | false =>
      show h x <= h (amax h k)
      cases Nat.lt_or_ge x k with
      | inl lx => exact amax_ge h k x lx
      | inr rx =>
        have ex : x = k := Nat.le_antisymm (Nat.le_of_lt_succ hx) rx
        rw [ex]
        cases Nat.lt_or_ge (h (amax h k)) (h k) with
        | inl l => rw [Found.Pnp90.lt_blt _ _ l] at e; exact Bool.noConfusion e
        | inr r => exact r

theorem sum_le (h : Nat -> Nat) (P : Nat -> Bool) (M : Nat) : forall k,
    (forall x, x < k -> P x = false -> h x = 0) -> (forall x, x < k -> h x <= M) -> sumI h k <= M * cntI P k
  | 0, _, _ => Nat.le_refl 0
  | k + 1, hz, hM => by
    have ih := sum_le h P M k (fun x hx => hz x (Nat.lt_succ_of_lt hx)) (fun x hx => hM x (Nat.lt_succ_of_lt hx))
    show sumI h k + h k <= M * (cntI P k + bv (P k))
    cases e : P k with
    | false =>
      rw [hz k (Nat.lt_succ_self k) e]
      exact ih
    | true => exact Nat.add_le_add ih (hM k (Nat.lt_succ_self k))

theorem and_false' (b : Bool) : (b && false) = false := by cases b <;> rfl

/-- The averaging step. -/
theorem avg (n : Nat) (rho : Nat -> Option Nat) (Ws : List Clause) (hT : 0 < lsum (covCnt n rho) Ws) :
    Exists fun i => Exists fun j => i < n + 1 /\ j < n /\ remP rho i = true /\ freeH n rho j = true /\
      lsum (covCnt n rho) Ws <= (lcnt (fun D => covB n D i j) Ws * cntI (freeH n rho) n) * cntI (remP rho) (n + 1) := by
  let H : Nat -> Nat -> Nat := fun i j => lsum (fun D => bv (remP rho i && freeH n rho j && covB n D i j)) Ws
  let F := cntI (freeH n rho) n
  let R := cntI (remP rho) (n + 1)
  let js : Nat -> Nat := fun i => amax (H i) n
  let G : Nat -> Nat := fun i => H i (js i) * F
  have eT : lsum (covCnt n rho) Ws = sumI (fun i => sumI (fun j => H i j) n) (n + 1) := by
    show lsum (fun D => sumI (rowC n rho D) (n + 1)) Ws = _
    rw [swap (fun D i => rowC n rho D i) (n + 1) Ws]
    refine sumI_ext _ _ ?_ (n + 1)
    intro i
    show lsum (fun D => cntI (fun j => remP rho i && freeH n rho j && covB n D i j) n) Ws = _
    rw [lsum_ext _ (fun D => sumI (fun j => bv (remP rho i && freeH n rho j && covB n D i j)) n)
      (fun D => cntI_sumI _ n) Ws]
    exact swap (fun D j => bv (remP rho i && freeH n rho j && covB n D i j)) n Ws
  have Hz : forall i j, (remP rho i && freeH n rho j) = false -> H i j = 0 := by
    intro i j e
    refine lsum_zero _ ?_ Ws
    intro D
    show bv (remP rho i && freeH n rho j && covB n D i j) = 0
    rw [e]; try rfl
  have s1 : forall i, sumI (H i) n <= G i := by
    intro i
    refine sum_le (H i) (freeH n rho) (H i (js i)) n ?_ ?_
    · intro j _ e
      exact Hz i j (by rw [e]; exact and_false' _)
    · intro j hj
      exact amax_ge (H i) n j hj
  have s2 : lsum (covCnt n rho) Ws <= sumI G (n + 1) := by
    rw [eT]
    exact sumI_le _ _ (n + 1) (fun i _ => s1 i)
  let is := amax G (n + 1)
  have s3 : sumI G (n + 1) <= G is * R := by
    refine sum_le G (remP rho) (G is) (n + 1) ?_ ?_
    · intro i _ e
      show H i (js i) * F = 0
      rw [Hz i (js i) (by rw [e]; try rfl)]
      exact zero_mul' F
    · intro i hi
      exact amax_ge G (n + 1) i hi
  have s4 := Nat.le_trans s2 s3
  have isl : is < n + 1 := amax_succ_lt G n
  cases n with
  | zero =>
    have f0 : G is = 0 := rfl
    rw [f0, zero_mul'] at s4
    exact absurd (Nat.lt_of_lt_of_le hT s4) (Nat.lt_irrefl 0)
  | succ m =>
    have jsl : js is < m + 1 := amax_succ_lt (H is) m
    cases e : (remP rho is && freeH (m + 1) rho (js is)) with
    | false =>
      have g0 : G is = 0 := by
        show H is (js is) * F = 0
        rw [Hz is (js is) e]
        exact zero_mul' F
      rw [g0, zero_mul'] at s4
      exact absurd (Nat.lt_of_lt_of_le hT s4) (Nat.lt_irrefl 0)
    | true =>
      refine Exists.intro is (Exists.intro (js is) (And.intro isl (And.intro jsl
        (And.intro (Found.Pnp62.and_l e) (And.intro (Found.Pnp62.and_r e) ?_)))))
      have eH : H is (js is) = lcnt (fun D => covB (m + 1) D is (js is)) Ws := by
        refine lsum_ext _ _ ?_ Ws
        intro D
        show bv (remP rho is && freeH (m + 1) rho (js is) && covB (m + 1) D is (js is)) = bv (covB (m + 1) D is (js is))
        rw [e]; try rfl
      have s5 : lsum (covCnt (m + 1) rho) Ws <= (H is (js is) * F) * R := s4
      rw [eH] at s5
      exact s5

end Found.Pnp97

#print axioms Found.Pnp97.sumI_zero
#print axioms Found.Pnp97.sumI_add
#print axioms Found.Pnp97.sumI_ext
#print axioms Found.Pnp97.lsum_ext
#print axioms Found.Pnp97.lsum_zero
#print axioms Found.Pnp97.cntI_sumI
#print axioms Found.Pnp97.swap
#print axioms Found.Pnp97.zero_mul'
#print axioms Found.Pnp97.amax_le
#print axioms Found.Pnp97.amax_succ_lt
#print axioms Found.Pnp97.amax_ge
#print axioms Found.Pnp97.sum_le
#print axioms Found.Pnp97.and_false'
#print axioms Found.Pnp97.avg
