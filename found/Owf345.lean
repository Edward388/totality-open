/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 345. found/Owf345 -- the split m = B + N grows on both sides (T332, Liu--Pass
  forward in average form, 5).

  The split spl m = (B, N) of Owf300 has N + 1 <= 2^B (spl_inv); here also 2^B <= 2 (N + 1):
  B grows only when N + 1 = 2^B.  With B + 1 <= 2^B this gives m <= 3 N + 1, so N is large when
  m is large.
    * ltB_false: ltB k m = false -> m <= k;
    * spl_up: 2^B <= 2 (N + 1);
    * m_le_3N: m <= 3 N + 1;
    * N_big: 3 N0 + 1 <= m -> N0 <= N.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf344

namespace Found.Owf345

open Found.Pnp9 (pow2)
open Found.Owf292 (ltB ltB_of_lt)
open Found.Owf300 (spl spl_inv)

theorem ltB_false (k m : Nat) (h : ltB k m = false) : m <= k := by
  cases Found.Owf339.lor m k with
  | inl hle => exact hle
  | inr hgt =>
    rw [ltB_of_lt k m hgt] at h
    cases h

theorem spl_up : forall m, pow2 (spl m).1 <= 2 * ((spl m).2 + 1)
  | 0 => Nat.le_succ 1
  | m + 1 => by
    have ih := spl_up m
    cases hc : ltB ((spl m).2 + 1) (pow2 (spl m).1) with
    | true =>
      have e : spl (m + 1) = ((spl m).1, (spl m).2 + 1) := by
        show (match ltB ((spl m).2 + 1) (pow2 (spl m).1) with
          | true => ((spl m).1, (spl m).2 + 1) | false => ((spl m).1 + 1, (spl m).2)) = _
        rw [hc]
      rw [e]
      exact Nat.le_trans ih (Nat.mul_le_mul_left 2 (Nat.le_succ _))
    | false =>
      have e : spl (m + 1) = ((spl m).1 + 1, (spl m).2) := by
        show (match ltB ((spl m).2 + 1) (pow2 (spl m).1) with
          | true => ((spl m).1, (spl m).2 + 1) | false => ((spl m).1 + 1, (spl m).2)) = _
        rw [hc]
      rw [e]
      have h := ltB_false _ _ hc
      show pow2 (spl m).1 + pow2 (spl m).1 <= 2 * ((spl m).2 + 1)
      rw [Nat.two_mul]
      exact Nat.add_le_add h h

theorem m_le_3N (m : Nat) : m <= 3 * (spl m).2 + 1 := by
  have ⟨h1, _⟩ := spl_inv m
  have hB : (spl m).1 + 1 <= 2 * ((spl m).2 + 1) := Nat.le_trans (Found.Owf17.pow2_ge _) (spl_up m)
  have hB' : (spl m).1 <= 2 * (spl m).2 + 1 := by
    have : (spl m).1 + 1 <= (2 * (spl m).2 + 1) + 1 := Nat.le_trans hB (Nat.le_of_eq (by
      generalize (spl m).2 = N
      lib_nat))
    exact Nat.le_of_succ_le_succ this
  refine Nat.le_trans (Nat.le_of_eq h1.symm) ?_
  refine Nat.le_trans (Nat.add_le_add_right hB' _) (Nat.le_of_eq ?_)
  generalize (spl m).2 = N
  lib_nat

theorem N_big (m N0 : Nat) (h : 3 * N0 + 1 <= m) : N0 <= (spl m).2 := by
  have h2 := Nat.le_trans h (m_le_3N m)
  have h3 := Nat.le_of_succ_le_succ h2
  cases Found.Owf339.lor N0 (spl m).2 with
  | inl hle => exact hle
  | inr hgt =>
    have h4 : 3 * ((spl m).2 + 1) <= 3 * N0 := Nat.mul_le_mul_left 3 hgt
    have h5 : 3 * (spl m).2 + 3 <= 3 * (spl m).2 := Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 3 _).symm) (Nat.le_trans h4 h3)
    exact absurd (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ 1 2)) h5))
      (Found.Owf293.not_succ_le _)

end Found.Owf345

#print axioms Found.Owf345.ltB_false
#print axioms Found.Owf345.spl_up
#print axioms Found.Owf345.m_le_3N
#print axioms Found.Owf345.N_big
