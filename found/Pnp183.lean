/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 183. found/Pnp183 -- counting literals over n variables (tools for the general
  Ben-Sasson--Wigderson size-width relation).

    * litOf: the literals over the variables 0, 1, 2, ... in the order (false,0), (true,0),
      (false,1), ... (code inverts it); litOf_inj; lit_cover: every literal of a variable below n is litOf i,
      i < n + n;
    * cntL n C: the number of literals over n variables that occur in C; cntL_mono, cntL_len
      (at most the length), cntL_cons;
    * canon n C: those literals as a clause, of length cntL n C, with mem_canon, canon_mem;
    * amax_avg: some index carries at least the average.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp182

namespace Found.Pnp183

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (beqB beqLit memL beqLit_eq beqLit_refl or_l or_r)
open Found.Pnp65 (bv)
open Found.Pnp95 (sumI)
open Found.Pnp96 (sumI_le)
open Found.Pnp97 (sumI_add amax amax_le amax_ge)

def nextL (l : Lit) : Lit := cond l.1 (false, l.2 + 1) (true, l.2)

def litOf : Nat -> Lit
  | 0 => (false, 0)
  | i + 1 => nextL (litOf i)

def code (l : Lit) : Nat := l.2 + l.2 + bv l.1

theorem code_next (l : Lit) : code (nextL l) = code l + 1 := by
  cases l with
  | mk b v =>
    cases b with
    | false => rfl
    | true =>
      show v + 1 + (v + 1) + 0 = v + v + 1 + 1
      rw [Nat.add_zero, Nat.add_succ, Nat.succ_add]

theorem code_litOf : forall i, code (litOf i) = i
  | 0 => rfl
  | i + 1 => by
    show code (nextL (litOf i)) = i + 1
    rw [code_next, code_litOf i]

theorem litOf_inj (i j : Nat) (h : litOf i = litOf j) : i = j := by
  have t := congrArg code h
  rw [code_litOf, code_litOf] at t
  exact t

theorem litOf_ev : forall v, litOf (v + v) = (false, v) /\ litOf (v + v + 1) = (true, v)
  | 0 => And.intro rfl rfl
  | v + 1 => by
    have ih := litOf_ev v
    have e : v + 1 + (v + 1) = v + v + 1 + 1 := by rw [Nat.add_succ, Nat.succ_add]
    have a : litOf (v + 1 + (v + 1)) = (false, v + 1) := by
      rw [e]
      show nextL (litOf (v + v + 1)) = (false, v + 1)
      rw [ih.2]
      rfl
    refine And.intro a ?_
    show nextL (litOf (v + 1 + (v + 1))) = (true, v + 1)
    rw [a]
    rfl

theorem lit_cover (n : Nat) (l : Lit) (hl : l.2 < n) : Exists fun i => i < n + n /\ litOf i = l := by
  cases l with
  | mk b v =>
    have hv : v + 1 <= n := hl
    have hb : v + v + 1 < n + n := by
      have t : v + 1 + (v + 1) <= n + n := Nat.add_le_add hv hv
      have e : v + 1 + (v + 1) = v + v + 1 + 1 := by rw [Nat.add_succ, Nat.succ_add]
      rw [e] at t
      exact t
    cases b with
    | false => exact Exists.intro (v + v) (And.intro (Nat.lt_of_le_of_lt (Nat.le_succ _) hb) (litOf_ev v).1)
    | true => exact Exists.intro (v + v + 1) (And.intro hb (litOf_ev v).2)

/-- Number of literals over the first n variables occurring in C. -/
def cntL (n : Nat) (C : Clause) : Nat := sumI (fun i => bv (memL (litOf i) C)) (n + n)

theorem bv_mono (a b : Bool) (h : a = true -> b = true) : bv a <= bv b := by
  cases a with
  | false => exact Nat.zero_le _
  | true => rw [h rfl]; exact Nat.le_refl 1

theorem cntL_mono (n : Nat) (C D : Clause) (h : forall l, memL l C = true -> memL l D = true) :
    cntL n C <= cntL n D :=
  sumI_le _ _ (n + n) (fun i _ => bv_mono _ _ (h (litOf i)))

theorem bv_or (a b : Bool) : bv (a || b) <= bv a + bv b := by
  cases a with
  | false => exact Nat.le_add_left _ _
  | true => exact Nat.le_add_right 1 _

/-- At most one index hits a literal. -/
theorem hit_le (x : Lit) : forall k, sumI (fun i => bv (beqLit x (litOf i))) k <= 1 /\
    (sumI (fun i => bv (beqLit x (litOf i))) k = 1 -> Exists fun i => i < k /\ litOf i = x)
  | 0 => And.intro (Nat.zero_le 1) (fun h => Nat.noConfusion h)
  | k + 1 => by
    have ih := hit_le x k
    show sumI (fun i => bv (beqLit x (litOf i))) k + bv (beqLit x (litOf k)) <= 1 /\
      (sumI (fun i => bv (beqLit x (litOf i))) k + bv (beqLit x (litOf k)) = 1 -> _)
    cases e : beqLit x (litOf k) with
    | false =>
      exact And.intro ih.1 (fun h => by
        cases ih.2 h with
        | intro i hi => exact Exists.intro i (And.intro (Nat.lt_succ_of_lt hi.1) hi.2))
    | true =>
      have xk : x = litOf k := beqLit_eq _ _ e
      cases es : sumI (fun i => bv (beqLit x (litOf i))) k with
      | zero =>
        exact And.intro (Nat.le_refl 1) (fun _ => Exists.intro k (And.intro (Nat.lt_succ_self k) xk.symm))
      | succ m =>
        cases m with
        | zero =>
          cases ih.2 es with
          | intro i hi =>
            have t : i = k := litOf_inj i k (hi.2.trans xk)
            rw [t] at hi
            exact absurd hi.1 (Nat.lt_irrefl k)
        | succ m =>
          have t := ih.1
          rw [es] at t
          exact absurd (Nat.le_of_succ_le_succ t) (Nat.not_succ_le_zero m)

theorem cntL_cons (n : Nat) (x : Lit) (C : Clause) : cntL n (x :: C) <= 1 + cntL n C := by
  have a : cntL n (x :: C) <= sumI (fun i => bv (beqLit x (litOf i)) + bv (memL (litOf i) C)) (n + n) :=
    sumI_le _ _ (n + n) (fun i _ => bv_or _ _)
  rw [sumI_add] at a
  exact Nat.le_trans a (Nat.add_le_add_right (hit_le x (n + n)).1 _)

theorem cntL_len (n : Nat) : forall C : Clause, cntL n C <= C.length
  | [] => by
    have z : cntL n [] <= sumI (fun _ => 0) (n + n) := sumI_le _ _ (n + n) (fun _ _ => Nat.le_refl 0)
    exact Nat.le_trans z (Nat.le_of_eq (Found.Pnp97.sumI_zero (n + n)))
  | x :: C => Nat.le_trans (cntL_cons n x C) (by
      rw [Nat.add_comm]
      exact Nat.succ_le_succ (cntL_len n C))

/-- The literals over n variables in C, as a clause. -/
def canonK (C : Clause) : Nat -> Clause
  | 0 => []
  | k + 1 => cond (memL (litOf k) C) (litOf k :: canonK C k) (canonK C k)

def canon (n : Nat) (C : Clause) : Clause := canonK C (n + n)

theorem canonK_len (C : Clause) : forall k, (canonK C k).length = sumI (fun i => bv (memL (litOf i) C)) k
  | 0 => rfl
  | k + 1 => by
    show (cond (memL (litOf k) C) (litOf k :: canonK C k) (canonK C k)).length =
      sumI (fun i => bv (memL (litOf i) C)) k + bv (memL (litOf k) C)
    cases memL (litOf k) C with
    | true => exact congrArg Nat.succ (canonK_len C k)
    | false => exact canonK_len C k

theorem canon_len (n : Nat) (C : Clause) : (canon n C).length = cntL n C := canonK_len C (n + n)

theorem mem_canonK (C : Clause) (l : Lit) : forall k, memL l (canonK C k) = true -> memL l C = true
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    have h' : memL l (cond (memL (litOf k) C) (litOf k :: canonK C k) (canonK C k)) = true := h
    cases e : memL (litOf k) C with
    | false => rw [e] at h'; exact mem_canonK C l k h'
    | true =>
      rw [e] at h'
      have h2 : (beqLit (litOf k) l || memL l (canonK C k)) = true := h'
      cases eb : beqLit (litOf k) l with
      | true => rw [← beqLit_eq _ _ eb]; exact e
      | false => rw [eb] at h2; exact mem_canonK C l k h2

theorem canonK_mem (C : Clause) (l : Lit) (hl : memL l C = true) : forall k i, i < k -> litOf i = l ->
    memL l (canonK C k) = true
  | 0, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | k + 1, i, hi, he => by
    show memL l (cond (memL (litOf k) C) (litOf k :: canonK C k) (canonK C k)) = true
    cases Nat.lt_or_ge i k with
    | inl lt =>
      have r := canonK_mem C l hl k i lt he
      cases memL (litOf k) C with
      | false => exact r
      | true => exact or_r r
    | inr ge =>
      have ik : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
      rw [ik] at he
      rw [he, hl]
      exact or_l (beqLit_refl l)

theorem mem_canon (n : Nat) (C : Clause) (l : Lit) (h : memL l (canon n C) = true) : memL l C = true :=
  mem_canonK C l (n + n) h

theorem canon_mem (n : Nat) (C : Clause) (l : Lit) (hl : memL l C = true) (hv : l.2 < n) :
    memL l (canon n C) = true := by
  cases lit_cover n l hv with
  | intro i hi => exact canonK_mem C l hl (n + n) i hi.1 hi.2

/-- Some index carries at least the average. -/
theorem amax_avg (h : Nat -> Nat) : forall k, sumI h k <= k * h (amax h k)
  | 0 => Nat.zero_le _
  | k + 1 => by
    have a : sumI h (k + 1) <= sumI (fun _ => h (amax h (k + 1))) (k + 1) :=
      sumI_le _ _ (k + 1) (fun x hx => amax_ge h (k + 1) x hx)
    exact Nat.le_trans a (Nat.le_of_eq (sumI_const _ (k + 1)))
where
  sumI_const (c : Nat) : forall k, sumI (fun _ => c) k = k * c
    | 0 => (Found.Pnp97.zero_mul' c).symm
    | k + 1 => by
      show sumI (fun _ => c) k + c = (k + 1) * c
      rw [sumI_const c k, Nat.succ_mul]

end Found.Pnp183

#print axioms Found.Pnp183.code_next
#print axioms Found.Pnp183.code_litOf
#print axioms Found.Pnp183.litOf_inj
#print axioms Found.Pnp183.litOf_ev
#print axioms Found.Pnp183.lit_cover
#print axioms Found.Pnp183.bv_mono
#print axioms Found.Pnp183.cntL_mono
#print axioms Found.Pnp183.bv_or
#print axioms Found.Pnp183.hit_le
#print axioms Found.Pnp183.cntL_cons
#print axioms Found.Pnp183.cntL_len
#print axioms Found.Pnp183.canonK_len
#print axioms Found.Pnp183.canon_len
#print axioms Found.Pnp183.mem_canonK
#print axioms Found.Pnp183.canonK_mem
#print axioms Found.Pnp183.mem_canon
#print axioms Found.Pnp183.canon_mem
#print axioms Found.Pnp183.amax_avg
