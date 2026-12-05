/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 372. found/Owf372 -- the next-bit hybrid chain in counting form
  (T332, Liu--Pass forward for general one-way functions, C2e (b)).

  With a constant number g of hybrid steps (the hash slack a is a constant: the forward direction
  only needs a constant distinguishing advantage), each step k < g compares the hybrid with
  k + 1 real bits to the one with k real bits, in the form of Owf203.HcLoc:
      h (k + 1) * 2 * E <= h k * E + z k.
  Summing the steps with weights 2^k:
    * sN: sN z g = sum_{k < g} 2^k z k;
    * nb_chain: h g * 2^g * E <= h 0 * E + sN z g;
    * sN_le: z k <= Z for k < g gives sN z g <= 2^g * Z;
    * nb_chainU: h g * 2^g * E <= h 0 * E + 2^g * Z.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf371

namespace Found.Owf372

open Found.Pnp9 (pow2)

def sN (z : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | g + 1 => sN z g + pow2 g * z g

theorem step_arith (H1 H0 P E Z A S : Nat) (hs : H1 * 2 * E <= H0 * E + Z) (ih : H0 * P * E <= A + S) :
    H1 * (P + P) * E <= A + (S + P * Z) := by
  have h1 : P * (H1 * 2 * E) <= P * (H0 * E + Z) := Nat.mul_le_mul_left P hs
  have e1 : H1 * (P + P) * E = P * (H1 * 2 * E) := by lib_nat
  have e2 : P * (H0 * E + Z) = H0 * P * E + P * Z := by lib_nat
  rw [e1]
  refine Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq e2) ?_)
  refine Nat.le_trans (Nat.add_le_add_right ih _) (Nat.le_of_eq ?_)
  lib_nat

theorem nb_chain (h z : Nat -> Nat) (E : Nat) : forall g : Nat,
    (forall k, k < g -> h (k + 1) * 2 * E <= h k * E + z k) ->
    h g * pow2 g * E <= h 0 * E + sN z g
  | 0, _ => by
    show h 0 * 1 * E <= h 0 * E + 0
    rw [Nat.mul_one, Nat.add_zero]
    exact Nat.le_refl _
  | g + 1, hs => by
    have ih := nb_chain h z E g (fun k hk => hs k (Nat.le_trans hk (Nat.le_succ g)))
    show h (g + 1) * (pow2 g + pow2 g) * E <= h 0 * E + (sN z g + pow2 g * z g)
    exact step_arith _ _ _ _ _ _ _ (hs g (Nat.lt_succ_self g)) ih

theorem sN_le (z : Nat -> Nat) (Z : Nat) : forall g : Nat, (forall k, k < g -> z k <= Z) ->
    sN z g <= pow2 g * Z
  | 0, _ => Nat.zero_le _
  | g + 1, hz => by
    have ih := sN_le z Z g (fun k hk => hz k (Nat.le_trans hk (Nat.le_succ g)))
    show sN z g + pow2 g * z g <= (pow2 g + pow2 g) * Z
    rw [Found.Owf3.add_mul' (pow2 g) (pow2 g) Z]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (hz g (Nat.lt_succ_self g)))

theorem nb_chainU (h : Nat -> Nat) (E Z g : Nat)
    (hs : forall k, k < g -> h (k + 1) * 2 * E <= h k * E + Z) :
    h g * pow2 g * E <= h 0 * E + pow2 g * Z :=
  Nat.le_trans (nb_chain h (fun _ => Z) E g hs)
    (Nat.add_le_add_left (sN_le (fun _ => Z) Z g (fun _ _ => Nat.le_refl Z)) _)

end Found.Owf372

#print axioms Found.Owf372.step_arith
#print axioms Found.Owf372.nb_chain
#print axioms Found.Owf372.sN_le
#print axioms Found.Owf372.nb_chainU
