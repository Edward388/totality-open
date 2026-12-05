/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 48. found/Owf48 -- the index of a seed length: for a length function L with
  n <= L n, nOf L k is the largest j <= k with L j <= k (0 if there is none).

    * go, nOf: downward search with Nat.ble;
    * ble_t, ble_f: the two answers of Nat.ble as inequalities (hand proofs);
    * go_ge, nOf_ge: if L i <= k for some i <= k then i <= nOf L k (so nOf L k grows with k);
    * go_le, nOf_le: if L 0 <= k then L (nOf L k) <= k;
    * go_max, nOf_max: k < L (nOf L k + 1).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf47

namespace Found.Owf48

theorem ble_t : forall (a b : Nat), Nat.ble a b = true -> a <= b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_t a b h)

theorem ble_f : forall (a b : Nat), Nat.ble a b = false -> b < a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | a + 1, b + 1, h => Nat.succ_lt_succ (ble_f a b h)

def go (L : Nat -> Nat) (k : Nat) : Nat -> Nat
  | 0 => 0
  | j + 1 =>
    match Nat.ble (L (j + 1)) k with
    | true => j + 1
    | false => go L k j

def nOf (L : Nat -> Nat) (k : Nat) : Nat := go L k k

theorem go_ge (L : Nat -> Nat) (k i : Nat) (hi : L i <= k) : forall j, i <= j -> i <= go L k j
  | 0, h => h
  | j + 1, h => by
    show i <= (match Nat.ble (L (j + 1)) k with | true => j + 1 | false => go L k j)
    cases e : Nat.ble (L (j + 1)) k with
    | true => exact h
    | false =>
      cases Nat.lt_or_ge j i with
      | inl hlt =>
        have hij : i = j + 1 := Nat.le_antisymm h hlt
        rw [hij] at hi
        exact absurd hi (Nat.not_le_of_lt (ble_f _ _ e))
      | inr hge => exact go_ge L k i hi j hge

theorem nOf_ge (L : Nat -> Nat) (k i : Nat) (hi : L i <= k) (hik : i <= k) : i <= nOf L k :=
  go_ge L k i hi k hik

theorem go_le (L : Nat -> Nat) (k : Nat) (h0 : L 0 <= k) : forall j, L (go L k j) <= k
  | 0 => h0
  | j + 1 => by
    show L (match Nat.ble (L (j + 1)) k with | true => j + 1 | false => go L k j) <= k
    cases e : Nat.ble (L (j + 1)) k with
    | true => exact ble_t _ _ e
    | false => exact go_le L k h0 j

theorem nOf_le (L : Nat -> Nat) (k : Nat) (h0 : L 0 <= k) : L (nOf L k) <= k := go_le L k h0 k

theorem go_max (L : Nat -> Nat) (k : Nat) : forall j i, go L k j < i -> i <= j -> k < L i
  | 0, i, h1, h2 => absurd (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_irrefl 0)
  | j + 1, i, h1, h2 => by
    have h1' : (match Nat.ble (L (j + 1)) k with | true => j + 1 | false => go L k j) < i := h1
    cases e : Nat.ble (L (j + 1)) k with
    | true =>
      rw [e] at h1'
      exact absurd (Nat.lt_of_lt_of_le h1' h2) (Nat.lt_irrefl _)
    | false =>
      rw [e] at h1'
      cases Nat.lt_or_ge j i with
      | inl hlt =>
        have hij : i = j + 1 := Nat.le_antisymm h2 hlt
        rw [hij]
        exact ble_f _ _ e
      | inr hge => exact go_max L k j i h1' hge

theorem nOf_max (L : Nat -> Nat) (hL : forall n, n <= L n) (k : Nat) : k < L (nOf L k + 1) := by
  cases Nat.lt_or_ge k (nOf L k + 1) with
  | inl hlt => exact Nat.lt_of_lt_of_le hlt (hL _)
  | inr hge => exact go_max L k k (nOf L k + 1) (Nat.lt_succ_self _) hge

end Found.Owf48

#print axioms Found.Owf48.ble_t
#print axioms Found.Owf48.ble_f
#print axioms Found.Owf48.go_ge
#print axioms Found.Owf48.nOf_ge
#print axioms Found.Owf48.go_le
#print axioms Found.Owf48.nOf_le
#print axioms Found.Owf48.go_max
#print axioms Found.Owf48.nOf_max
