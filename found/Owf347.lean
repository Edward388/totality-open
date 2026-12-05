/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 347. found/Owf347 -- from the error bound at seed length N to the bound at the
  security parameter m (T332, Liu--Pass forward in average form, 7).

  With m = B + N the split of Owf300 and 2^B <= 2 (N + 1) (Owf345.spl_up), an error count e with
  2^N <= 6 e gives 2^m + 1 <= e (q + 1) whenever 12 (N + 1) <= q.
    * m_level.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf346

namespace Found.Owf347

open Found.Pnp9 (pow2)
open Found.Owf300 (spl spl_inv)

theorem m_level (m e q : Nat) (he : pow2 (spl m).2 <= 6 * e) (hq : 12 * ((spl m).2 + 1) <= q) :
    pow2 m + 1 <= e * (q + 1) := by
  have hm : pow2 m = pow2 (spl m).1 * pow2 (spl m).2 := by
    rw [<- Found.Owf5.pow2_add, (spl_inv m).1]
  have h1 : pow2 m <= (2 * ((spl m).2 + 1)) * (6 * e) :=
    Nat.le_trans (Nat.le_of_eq hm) (Nat.mul_le_mul (Found.Owf345.spl_up m) he)
  have h2 : (2 * ((spl m).2 + 1)) * (6 * e) = (12 * ((spl m).2 + 1)) * e := by
    generalize (spl m).2 = N
    lib_nat
  have h3 : pow2 m <= q * e := Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq h2) (Nat.mul_le_mul_right e hq))
  have he1 : 1 <= e := by
    cases e with
    | zero =>
      have := Nat.le_trans (Found.Owf1.pow2_pos _) he
      exact absurd this (Nat.not_succ_le_zero 0)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  refine Nat.le_trans (Nat.add_le_add h3 he1) (Nat.le_of_eq ?_)
  generalize q = Q
  lib_nat

end Found.Owf347

#print axioms Found.Owf347.m_level
