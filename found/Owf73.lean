/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 73. found/Owf73 -- the layer index: clog c is the least k with c <= 2^k, found by an
  upward search, and 2^(clog c) <= 2c for c >= 1 (the hypotheses of layer_inv, piece 70).

    * up, clog: the search (fuel c);
    * le_pow2: n <= 2^n;
    * up_le2: the result keeps 2^k <= 2c;
    * up_ge: the result has c <= 2^k when the fuel suffices;
    * clog_up, clog_dn: c <= 2^(clog c) <= c + c.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf72

namespace Found.Owf73

open Found.Pnp9 (pow2)
open Found.Owf48 (ble_t ble_f)

def up (c : Nat) : Nat -> Nat -> Nat
  | k, 0 => k
  | k, fuel + 1 =>
    match Nat.ble c (pow2 k) with
    | true => k
    | false => up c (k + 1) fuel

def clog (c : Nat) : Nat := up c 0 c

theorem le_pow2 : forall n, n <= pow2 n
  | 0 => Nat.zero_le 1
  | n + 1 => by
    show n + 1 <= pow2 n + pow2 n
    exact Nat.add_le_add (le_pow2 n) (Found.Owf1.pow2_pos n)

theorem up_le2 (c : Nat) : forall fuel k, pow2 k <= c + c -> pow2 (up c k fuel) <= c + c
  | 0, _, h => h
  | fuel + 1, k, h => by
    show pow2 (match Nat.ble c (pow2 k) with | true => k | false => up c (k + 1) fuel) <= c + c
    cases e : Nat.ble c (pow2 k) with
    | true => exact h
    | false =>
      have hlt : pow2 k < c := ble_f _ _ e
      exact up_le2 c fuel (k + 1) (Nat.add_le_add (Nat.le_of_lt hlt) (Nat.le_of_lt hlt))

theorem up_ge (c : Nat) : forall fuel k, c <= k + fuel -> c <= pow2 (up c k fuel)
  | 0, k, h => Nat.le_trans h (le_pow2 k)
  | fuel + 1, k, h => by
    show c <= pow2 (match Nat.ble c (pow2 k) with | true => k | false => up c (k + 1) fuel)
    cases e : Nat.ble c (pow2 k) with
    | true => exact ble_t _ _ e
    | false =>
      refine up_ge c fuel (k + 1) ?_
      rw [Nat.add_right_comm]
      exact h

theorem clog_up (c : Nat) : c <= pow2 (clog c) := up_ge c c 0 (Nat.le_of_eq (Nat.zero_add c).symm)

theorem clog_dn (c : Nat) (hc : 1 <= c) : pow2 (clog c) <= c + c :=
  up_le2 c c 0 (Nat.le_trans hc (Nat.le_add_right c c))

end Found.Owf73

#print axioms Found.Owf73.le_pow2
#print axioms Found.Owf73.up_le2
#print axioms Found.Owf73.up_ge
#print axioms Found.Owf73.clog_up
#print axioms Found.Owf73.clog_dn
