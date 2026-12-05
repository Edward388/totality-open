/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 35. found/Owf35 -- the leftover hash lemma for flat sources (extractor form).

    * coll_flat: a source S without repetitions has collision count C = |S|;
    * lhl_flat: for such S with K = |S| elements and any test T on (seed, output),
        A^2 + B^2 <= 2 A B + (H M)^2 * K * M,
      with A, B, H = 2^(mn), M = 2^m as in Owf34.lhl;
    * lhl_ext: if moreover 2^m * 2^(2e) <= K, then
        (A^2 + B^2) * 2^(2e) <= 2 A B * 2^(2e) + (H M K)^2,
      i.e. |Pr[T(s, h_s x)] - Pr[T(s, y)]| <= 2^(-e): the linear hash extracts m almost
      uniform bits from a flat source of min-entropy m + 2e.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf34

namespace Found.Owf35

open Found.Pnp8 (allBits InL)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (sumL_const_eq)
open Found.Owf33 (N)

/-- A source without repetitions: every element occurs once. -/
def Flat (S : List (List Bool)) : Prop := forall x, InL x S -> count (fun x' => beqL x' x) S = 1

theorem coll_flat (S : List (List Bool)) (hF : Flat S) :
    sumL (fun x => count (fun x' => beqL x' x) S) S = count (fun _ => true) S := by
  rw [sumL_congr_mem _ (fun _ => 1) S hF, sumL_const_eq, Nat.mul_one]

theorem lhl_flat (m n : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n) (hF : Flat S)
    (T : List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) *
        sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) +
      sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) *
        sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) <=
      2 * sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) *
          sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) +
        (pow2 (m * n) * pow2 m) * (pow2 (m * n) * pow2 m) * count (fun _ => true) S * pow2 m := by
  have h := Found.Owf34.lhl m n S hS T
  rw [coll_flat S hF] at h
  generalize count (fun _ => true) S = K at h ⊢
  generalize pow2 (m * n) = H at h ⊢
  generalize pow2 m = M at h ⊢
  have e : H * M * (K * H * M * M) = H * M * (H * M) * K * M := by lib_nat
  rw [e] at h
  exact h

/-- Extractor form: min-entropy m + 2e gives distance at most 2^(-e). -/
theorem lhl_ext (m n e : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n) (hF : Flat S)
    (hK : pow2 m * pow2 (2 * e) <= count (fun _ => true) S)
    (T : List Bool -> List Bool -> Bool) :
    (sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) *
        sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) +
      sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) *
        sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n))) *
        pow2 (2 * e) <=
      2 * sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) *
          sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) *
          pow2 (2 * e) +
        (pow2 (m * n) * pow2 m * count (fun _ => true) S) * (pow2 (m * n) * pow2 m * count (fun _ => true) S) := by
  have h := lhl_flat m n S hS hF T
  generalize sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) = A at h ⊢
  generalize sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) = B at h ⊢
  generalize count (fun _ => true) S = K at h hK ⊢
  generalize pow2 (m * n) = H at h ⊢
  generalize pow2 m = M at h hK ⊢
  generalize pow2 (2 * e) = E at h hK ⊢
  have h1 := Nat.mul_le_mul_right E h
  have e1 : (2 * A * B + H * M * (H * M) * K * M) * E = 2 * A * B * E + H * M * (H * M) * K * (M * E) := by lib_nat
  rw [e1] at h1
  have h2 : H * M * (H * M) * K * (M * E) <= H * M * (H * M) * K * K := Nat.mul_le_mul_left _ hK
  have e2 : H * M * (H * M) * K * K = H * M * K * (H * M * K) := by lib_nat
  rw [e2] at h2
  exact Nat.le_trans h1 (Nat.add_le_add_left h2 _)

end Found.Owf35

#print axioms Found.Owf35.coll_flat
#print axioms Found.Owf35.lhl_flat
#print axioms Found.Owf35.lhl_ext
