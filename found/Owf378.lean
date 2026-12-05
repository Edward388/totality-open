/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 378. found/Owf378 -- the next-bit hybrid chain from one summed inequality
  (T332, Liu--Pass forward for general one-way functions, C2e (b) 2).

  One hard-core inequality on the union of the admissible guesses gives the steps only in sum,
  each step j weighted by 2^j (the unused advice bits).  The weighted steps still telescope:
    * tele: sN (h (j+1) 2 E) g + h 0 E = sN (h j E) g + h g 2^g E;
    * nb_sum: sN (h (j+1) 2 E) g <= sN (h j E) g + Z gives h g 2^g E <= h 0 E + Z.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf377
import found.Owf372

namespace Found.Owf378

open Found.Pnp9 (pow2)
open Found.Owf372 (sN)

theorem tele_arith (S1 S0 H0 Hg Hg1 P E : Nat) (ih : S1 + H0 = S0 + Hg * P * E) :
    S1 + P * (Hg1 * 2 * E) + H0 = S0 + P * (Hg * E) + Hg1 * (P + P) * E := by
  have e1 : S1 + P * (Hg1 * 2 * E) + H0 = (S1 + H0) + P * (Hg1 * 2 * E) := by lib_nat
  rw [e1, ih]
  lib_nat

theorem tele (h : Nat -> Nat) (E : Nat) : forall g : Nat,
    sN (fun j => h (j + 1) * 2 * E) g + h 0 * E = sN (fun j => h j * E) g + h g * pow2 g * E
  | 0 => by
    show 0 + h 0 * E = 0 + h 0 * 1 * E
    rw [Nat.mul_one]
  | g + 1 => by
    show sN (fun j => h (j + 1) * 2 * E) g + pow2 g * (h (g + 1) * 2 * E) + h 0 * E =
      sN (fun j => h j * E) g + pow2 g * (h g * E) + h (g + 1) * (pow2 g + pow2 g) * E
    exact tele_arith _ _ _ _ _ _ _ (tele h E g)

theorem nb_sum (h : Nat -> Nat) (E Z g : Nat)
    (hs : sN (fun j => h (j + 1) * 2 * E) g <= sN (fun j => h j * E) g + Z) :
    h g * pow2 g * E <= h 0 * E + Z := by
  apply Found.Owf3.add_cancel_le (sN (fun j => h j * E) g)
  rw [<- tele h E g]
  refine Nat.le_trans (Nat.add_le_add_right hs _) (Nat.le_of_eq ?_)
  generalize sN (fun j => h j * E) g = S
  lib_nat

end Found.Owf378

#print axioms Found.Owf378.tele_arith
#print axioms Found.Owf378.tele
#print axioms Found.Owf378.nb_sum
