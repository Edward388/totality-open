/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 234. found/Pnp234 -- Spira's balancing, part 1: subformulas at paths and the middle
  subformula (O1 route; formula size and depth).

    * subAt F p, rep F p H: the subformula at a path and its replacement;
    * ev_rep: replacing a subformula by a formula with the same value keeps the value;
    * lv_rep: lv (rep F p H) + lv (subAt F p) = lv F + lv H;
    * middle: a De Morgan form with L >= 2 leaves has a subformula with L/3 <= s <= 2L/3 leaves.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp233

namespace Found.Pnp234

open Found.Pnp212 (G evG lv)

def subP : List Bool -> G -> G
  | [], F => F
  | _ :: _, .lit j b => .lit j b
  | _ :: _, .cst c => .cst c
  | b :: p, .and A B => subP p (cond b B A)
  | b :: p, .or A B => subP p (cond b B A)

def subAt (F : G) (p : List Bool) : G := subP p F

def repP (H : G) : List Bool -> G -> G
  | [], _ => H
  | _ :: _, .lit _ _ => H
  | _ :: _, .cst _ => H
  | b :: p, .and A B => cond b (.and A (repP H p B)) (.and (repP H p A) B)
  | b :: p, .or A B => cond b (.or A (repP H p B)) (.or (repP H p A) B)

def rep (F : G) (p : List Bool) (H : G) : G := repP H p F

theorem ev_rep (a : Nat -> Bool) (H : G) : forall (F : G) (p : List Bool), evG a H = evG a (subAt F p) ->
    evG a (rep F p H) = evG a F
  | _, [], h => h
  | .lit _ _, _ :: _, h => h
  | .cst _, _ :: _, h => h
  | .and A B, b :: p, h => by
    cases b with
    | true =>
      show (evG a A && evG a (rep B p H)) = (evG a A && evG a B)
      rw [ev_rep a H B p h]
    | false =>
      show (evG a (rep A p H) && evG a B) = (evG a A && evG a B)
      rw [ev_rep a H A p h]
  | .or A B, b :: p, h => by
    cases b with
    | true =>
      show (evG a A || evG a (rep B p H)) = (evG a A || evG a B)
      rw [ev_rep a H B p h]
    | false =>
      show (evG a (rep A p H) || evG a B) = (evG a A || evG a B)
      rw [ev_rep a H A p h]

theorem lv_rep (H : G) : forall (F : G) (p : List Bool), lv (rep F p H) + lv (subAt F p) = lv F + lv H
  | F, [] => Nat.add_comm _ _
  | .lit _ _, _ :: _ => Nat.add_comm _ _
  | .cst _, _ :: _ => Nat.add_comm _ _
  | .and A B, b :: p => by
    cases b with
    | true =>
      show lv A + lv (rep B p H) + lv (subAt B p) = lv A + lv B + lv H
      have t := lv_rep H B p
      rw [Nat.add_assoc, t, Nat.add_assoc]
    | false =>
      show lv (rep A p H) + lv B + lv (subAt A p) = lv A + lv B + lv H
      have t := lv_rep H A p
      rw [Nat.add_right_comm, t, Nat.add_right_comm]
  | .or A B, b :: p => by
    cases b with
    | true =>
      show lv A + lv (rep B p H) + lv (subAt B p) = lv A + lv B + lv H
      have t := lv_rep H B p
      rw [Nat.add_assoc, t, Nat.add_assoc]
    | false =>
      show lv (rep A p H) + lv B + lv (subAt A p) = lv A + lv B + lv H
      have t := lv_rep H A p
      rw [Nat.add_right_comm, t, Nat.add_right_comm]

theorem big_child (L x y : Nat) (h : 2 * L < 3 * (x + y)) (hxy : y <= x) : L < 3 * x := by
  have t : 3 * (x + y) <= 3 * (x + x) := Nat.mul_le_mul_left 3 (Nat.add_le_add_left hxy x)
  have t2 : 2 * L < 2 * (3 * x) := Nat.lt_of_lt_of_le h (Nat.le_trans t (Nat.le_of_eq (by lib_nat)))
  cases Nat.lt_or_ge L (3 * x) with
  | inl l => exact l
  | inr g => exact absurd (Nat.lt_of_lt_of_le t2 (Nat.mul_le_mul_left 2 g)) (Nat.lt_irrefl _)

theorem walk (L : Nat) (hL : 2 <= L) : forall X : G, L <= 3 * lv X ->
    Exists fun p => 3 * lv (subAt X p) <= 2 * L /\ L <= 3 * lv (subAt X p)
  | X, h => by
    cases Nat.lt_or_ge (2 * L) (3 * lv X) with
    | inr g => exact Exists.intro [] (And.intro g h)
    | inl big =>
      cases X with
      | lit j b =>
        have t : 3 * 1 <= 2 * L := Nat.le_trans (Nat.le_of_ble_eq_true rfl : 3 <= 2 * 2) (Nat.mul_le_mul_left 2 hL)
        exact absurd (Nat.lt_of_lt_of_le big t) (Nat.lt_irrefl _)
      | cst c => exact absurd big (Nat.not_lt_zero _)
      | and A B =>
        have big' : 2 * L < 3 * (lv A + lv B) := big
        cases Nat.lt_or_ge (lv A) (lv B) with
        | inl l =>
          have t := big_child L (lv B) (lv A) (by rw [Nat.add_comm]; exact big') (Nat.le_of_lt l)
          cases walk L hL B (Nat.le_of_lt t) with
          | intro p hp => exact Exists.intro (true :: p) hp
        | inr g =>
          have t := big_child L (lv A) (lv B) big' g
          cases walk L hL A (Nat.le_of_lt t) with
          | intro p hp => exact Exists.intro (false :: p) hp
      | or A B =>
        have big' : 2 * L < 3 * (lv A + lv B) := big
        cases Nat.lt_or_ge (lv A) (lv B) with
        | inl l =>
          have t := big_child L (lv B) (lv A) (by rw [Nat.add_comm]; exact big') (Nat.le_of_lt l)
          cases walk L hL B (Nat.le_of_lt t) with
          | intro p hp => exact Exists.intro (true :: p) hp
        | inr g =>
          have t := big_child L (lv A) (lv B) big' g
          cases walk L hL A (Nat.le_of_lt t) with
          | intro p hp => exact Exists.intro (false :: p) hp

/-- The middle subformula. -/
theorem middle (F : G) (hL : 2 <= lv F) :
    Exists fun p => 3 * lv (subAt F p) <= 2 * lv F /\ lv F <= 3 * lv (subAt F p) :=
  walk (lv F) hL F (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl)))

end Found.Pnp234

#print axioms Found.Pnp234.ev_rep
#print axioms Found.Pnp234.lv_rep
#print axioms Found.Pnp234.walk
#print axioms Found.Pnp234.middle
