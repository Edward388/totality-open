/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 98. found/Pnp98 -- one round of the restriction game (proof complexity ladder,
  step 1: general resolution; Beame--Pitassi).

  For a list Ws of clauses and a threshold L, a clause is wide and alive under rho when it
  can lose at least one pigeon and covers at least L free pairs; K rho counts such clauses of
  Ws. If K rho >= 1 and L >= 1 there is a remaining pigeon i and a free hole j with
      (K (ext rho i j) * F) * R + K rho * L <= (K rho * F) * R,
  F the free holes and R the remaining pigeons of rho. Proved:
    * mul_add', add_mul', mul_le_r: arithmetic by hand;
    * lcnt_filt, lsum_filt_ge, lcnt_split, lcnt_le: list counts;
    * wa_back: wide and alive under ext rho i j means wide and alive under rho and not
      covering (i, j);
    * step: one round.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp97

namespace Found.Pnp98

open Found.RootComp (Clause)
open Found.Pnp65 (cntI bv)
open Found.Pnp90 (isNone_eq)
open Found.Pnp93 (cntP add4)
open Found.Pnp94 (freeH remP Good)
open Found.Pnp95 (covB covCnt)
open Found.Pnp96 (ext cntP_back cntP_kill covCnt_back)
open Found.Pnp97 (lsum lcnt avg)

theorem mul_add' (a b : Nat) : forall c, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 => by
    show a * (b + c) + a = a * b + (a * c + a)
    rw [mul_add' a b c, Nat.add_assoc]

theorem add_mul' (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, mul_add', Nat.mul_comm c a, Nat.mul_comm c b]

theorem mul_le_r {a b : Nat} (h : a <= b) : forall c, a * c <= b * c
  | 0 => Nat.le_refl 0
  | c + 1 => Nat.add_le_add (mul_le_r h c) h

theorem mul_pos' {a b : Nat} (ha : 1 <= a) (hb : 1 <= b) : 1 <= a * b := by
  cases b with
  | zero => exact absurd hb (Nat.not_succ_le_zero 0)
  | succ b => exact Nat.le_trans ha (Nat.le_add_left a (a * b))

def consIf (b : Bool) (D : Clause) (L : List Clause) : List Clause :=
  match b with
  | true => D :: L
  | false => L

def filt (p : Clause -> Bool) : List Clause -> List Clause
  | [] => []
  | D :: L => consIf (p D) D (filt p L)

theorem lcnt_filt (p q : Clause -> Bool) : forall L, lcnt q (filt p L) = lcnt (fun D => p D && q D) L
  | [] => rfl
  | D :: L => by
    show lcnt q (consIf (p D) D (filt p L)) = bv (p D && q D) + lcnt (fun D => p D && q D) L
    cases e : p D with
    | true =>
      show bv (q D) + lcnt q (filt p L) = bv (true && q D) + _
      rw [lcnt_filt p q L]; try rfl
    | false =>
      show lcnt q (filt p L) = bv (false && q D) + _
      rw [lcnt_filt p q L]
      exact (Nat.zero_add _).symm

theorem lsum_filt_ge (p : Clause -> Bool) (h : Clause -> Nat) (M : Nat) (hp : forall D, p D = true -> M <= h D) :
    forall L, M * lcnt p L <= lsum h (filt p L)
  | [] => Nat.le_refl 0
  | D :: L => by
    have ih := lsum_filt_ge p h M hp L
    show M * (bv (p D) + lcnt p L) <= lsum h (consIf (p D) D (filt p L))
    rw [mul_add']
    cases e : p D with
    | true =>
      show M * 1 + M * lcnt p L <= h D + lsum h (filt p L)
      rw [Nat.mul_one]
      exact Nat.add_le_add (hp D e) ih
    | false =>
      show M * 0 + M * lcnt p L <= lsum h (filt p L)
      rw [Nat.mul_zero, Nat.zero_add]
      exact ih

theorem lcnt_split (p q : Clause -> Bool) : forall L,
    lcnt p L = lcnt (fun D => p D && q D) L + lcnt (fun D => p D && !(q D)) L
  | [] => rfl
  | D :: L => by
    show bv (p D) + lcnt p L = (bv (p D && q D) + lcnt _ L) + (bv (p D && !(q D)) + lcnt _ L)
    rw [lcnt_split p q L, add4]
    cases p D <;> cases q D <;> rfl

theorem lcnt_le (p q : Clause -> Bool) (h : forall D, p D = true -> q D = true) : forall L, lcnt p L <= lcnt q L
  | [] => Nat.le_refl 0
  | D :: L => by
    show bv (p D) + lcnt p L <= bv (q D) + lcnt q L
    refine Nat.add_le_add ?_ (lcnt_le p q h L)
    cases e : p D with
    | false => exact Nat.zero_le _
    | true => rw [h D e]; exact Nat.le_refl _

/-- Wide and alive. -/
def wa (n : Nat) (rho : Nat -> Option Nat) (L : Nat) (D : Clause) : Bool :=
  Nat.ble 1 (cntP n rho D) && Nat.ble L (covCnt n rho D)

def K (n : Nat) (rho : Nat -> Option Nat) (L : Nat) (Ws : List Clause) : Nat := lcnt (wa n rho L) Ws

theorem wa_back (n : Nat) (rho : Nat -> Option Nat) (L : Nat) (i j : Nat) (hi : i < n + 1) (hr : rho i = none)
    (hj : j < n) (D : Clause) (h : wa n (ext rho i j) L D = true) :
    (wa n rho L D && !(covB n D i j)) = true := by
  have a1 : 1 <= cntP n (ext rho i j) D := Nat.le_of_ble_eq_true (Found.Pnp62.and_l h)
  have a2 : L <= covCnt n (ext rho i j) D := Nat.le_of_ble_eq_true (Found.Pnp62.and_r h)
  have b1 : Nat.ble 1 (cntP n rho D) = true := Nat.ble_eq_true_of_le (Nat.le_trans a1 (cntP_back n rho i j hr D))
  have b2 : Nat.ble L (covCnt n rho D) = true := Nat.ble_eq_true_of_le (Nat.le_trans a2 (covCnt_back n rho i j hi hr D))
  have c : covB n D i j = false := by
    cases e : covB n D i j with
    | false => rfl
    | true =>
      rw [cntP_kill n rho i j hi hj D e] at a1
      exact absurd a1 (Nat.not_succ_le_zero 0)
  show (Nat.ble 1 (cntP n rho D) && Nat.ble L (covCnt n rho D) && !(covB n D i j)) = true
  rw [b1, b2, c]; rfl

/-- One round of the restriction game. -/
theorem step (n : Nat) (rho : Nat -> Option Nat) (L : Nat) (Ws : List Clause) (hK : 1 <= K n rho L Ws) (hL : 1 <= L) :
    Exists fun i => Exists fun j => i < n + 1 /\ j < n /\ rho i = none /\ freeH n rho j = true /\
      (K n (ext rho i j) L Ws * cntI (freeH n rho) n) * cntI (remP rho) (n + 1) + K n rho L Ws * L <=
        (K n rho L Ws * cntI (freeH n rho) n) * cntI (remP rho) (n + 1) := by
  let Wl := filt (wa n rho L) Ws
  have t1 : L * K n rho L Ws <= lsum (covCnt n rho) Wl :=
    lsum_filt_ge (wa n rho L) (covCnt n rho) L (fun D h => Nat.le_of_ble_eq_true (Found.Pnp62.and_r h)) Ws
  have t0 : 0 < lsum (covCnt n rho) Wl := Nat.lt_of_lt_of_le (mul_pos' hL hK) t1
  cases avg n rho Wl t0 with
  | intro i hi =>
    cases hi with
    | intro j hj =>
      have hr : rho i = none := isNone_eq _ hj.2.2.1
      refine Exists.intro i (Exists.intro j (And.intro hj.1 (And.intro hj.2.1 (And.intro hr (And.intro hj.2.2.2.1 ?_)))))
      let F := cntI (freeH n rho) n
      let R := cntI (remP rho) (n + 1)
      let c := lcnt (fun D => covB n D i j) Wl
      let K2 := lcnt (fun D => wa n rho L D && !(covB n D i j)) Ws
      have ec : c = lcnt (fun D => wa n rho L D && covB n D i j) Ws := lcnt_filt _ _ Ws
      have eK : K n rho L Ws = c + K2 := by
        rw [ec]; exact lcnt_split (wa n rho L) (fun D => covB n D i j) Ws
      have k' : K n (ext rho i j) L Ws <= K2 :=
        lcnt_le _ _ (fun D h => wa_back n rho L i j hj.1 hr hj.2.1 D h) Ws
      have tT : K n rho L Ws * L <= (c * F) * R :=
        Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.le_trans t1 hj.2.2.2.2)
      have s : (K n (ext rho i j) L Ws * F) * R + K n rho L Ws * L <= (K2 * F) * R + (c * F) * R :=
        Nat.add_le_add (mul_le_r (mul_le_r k' F) R) tT
      have e2 : (K n rho L Ws * F) * R = (K2 * F) * R + (c * F) * R := by
        rw [eK, add_mul', add_mul', Nat.add_comm]
      rw [e2]
      exact s

end Found.Pnp98

#print axioms Found.Pnp98.mul_add'
#print axioms Found.Pnp98.add_mul'
#print axioms Found.Pnp98.mul_le_r
#print axioms Found.Pnp98.mul_pos'
#print axioms Found.Pnp98.lcnt_filt
#print axioms Found.Pnp98.lsum_filt_ge
#print axioms Found.Pnp98.lcnt_split
#print axioms Found.Pnp98.lcnt_le
#print axioms Found.Pnp98.wa_back
#print axioms Found.Pnp98.step
