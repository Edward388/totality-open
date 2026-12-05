/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 360. found/Owf360 -- the regular layer of a function (T332, Liu--Pass forward for
  general one-way functions, C2a'; Liu--Pass 2020 Lemma 5.2).

  fib f n x counts the n-bit preimages of f x; lay f n x is the least r <= n with
  fib <= 2^r (found by a search of n steps).  On n-bit inputs fib <= 2^lay and, when lay = j + 1,
  2^j < fib.  By Owf359.layer_pigeon some layer r holds at least 2^n / (n + 1) inputs, and on it
  f is 2^r-regular up to a factor 2.
    * lgS, lgS_le, lgS_up, lgS_low;
    * fib, lay, lay_le, fib_up, fib_low;
    * reg_layer.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf359

namespace Found.Owf360

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)

def lgS (v : Nat) : Nat -> Nat -> Nat
  | r, 0 => r
  | r, c + 1 =>
    match Nat.ble v (pow2 r) with
    | true => r
    | false => lgS v (r + 1) c

theorem lgS_le (v : Nat) : forall c r, lgS v r c <= r + c
  | 0, r => Nat.le_refl r
  | c + 1, r => by
    show (match Nat.ble v (pow2 r) with | true => r | false => lgS v (r + 1) c) <= r + (c + 1)
    cases Nat.ble v (pow2 r) with
    | true => exact Nat.le_add_right r _
    | false =>
      refine Nat.le_trans (lgS_le v c (r + 1)) (Nat.le_of_eq ?_)
      generalize r = R
      lib_nat

theorem lgS_up (v : Nat) : forall c r, v <= pow2 (r + c) -> v <= pow2 (lgS v r c)
  | 0, r, h => h
  | c + 1, r, h => by
    show v <= pow2 (match Nat.ble v (pow2 r) with | true => r | false => lgS v (r + 1) c)
    cases e : Nat.ble v (pow2 r) with
    | true => exact Found.Owf48.ble_t _ _ e
    | false =>
      refine lgS_up v c (r + 1) (Nat.le_trans h (Nat.le_of_eq ?_))
      congr 1
      generalize r = R
      lib_nat

theorem lgS_low (v : Nat) : forall c r j, lgS v r c = j + 1 -> r <= j -> pow2 j < v
  | 0, r, j, h, hr => by
    have : j + 1 <= j := Nat.le_trans (Nat.le_of_eq h.symm) hr
    exact absurd this (Found.Owf293.not_succ_le j)
  | c + 1, r, j, h, hr => by
    have h' : (match Nat.ble v (pow2 r) with | true => r | false => lgS v (r + 1) c) = j + 1 := h
    cases e : Nat.ble v (pow2 r) with
    | true =>
      rw [e] at h'
      have : j + 1 <= j := Nat.le_trans (Nat.le_of_eq h'.symm) hr
      exact absurd this (Found.Owf293.not_succ_le j)
    | false =>
      rw [e] at h'
      cases Found.Owf339.lor (r + 1) j with
      | inl hle => exact lgS_low v c (r + 1) j h' hle
      | inr hgt =>
        have hj : j = r := Nat.le_antisymm (Nat.le_of_succ_le_succ hgt) hr
        rw [hj]
        exact Found.Owf48.ble_f _ _ e

section
variable (f : List Bool -> List Bool) (n : Nat)

def fib (x : List Bool) : Nat := count (fun x' => beqL (f x') (f x)) (allBits n)

def lay (x : List Bool) : Nat := lgS (fib f n x) 0 n

theorem lay_le (x : List Bool) : lay f n x <= n :=
  Nat.le_trans (lgS_le _ n 0) (Nat.le_of_eq (Nat.zero_add n))

theorem fib_up (x : List Bool) : fib f n x <= pow2 (lay f n x) :=
  lgS_up _ n 0 (Nat.le_trans (Found.Owf5.count_le_pow _ n) (Nat.le_of_eq (congrArg pow2 (Nat.zero_add n).symm)))

theorem fib_low (x : List Bool) (j : Nat) (h : lay f n x = j + 1) : pow2 j < fib f n x :=
  lgS_low _ n 0 j h (Nat.zero_le j)

theorem reg_layer : Exists fun r => r <= n /\ pow2 n <= (n + 1) * count (fun x => Nat.beq (lay f n x) r) (allBits n) :=
  Found.Owf359.layer_pigeon (lay f n) n (fun x _ => lay_le f n x)

end

end Found.Owf360

#print axioms Found.Owf360.lgS_le
#print axioms Found.Owf360.lgS_up
#print axioms Found.Owf360.lgS_low
#print axioms Found.Owf360.lay_le
#print axioms Found.Owf360.fib_up
#print axioms Found.Owf360.fib_low
#print axioms Found.Owf360.reg_layer
