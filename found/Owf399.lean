/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 399. found/Owf399 -- the leftover hash lemma in linear form for a source with
  bounded collisions (T332, Liu--Pass forward for general one-way functions, C2e (b5) 5).

  Owf362.lhl_lin needs a flat source.  The second hash of the generator hashes f x for x in a
  layer, a source whose strings repeat up to 2^(j+1) times.  For a source S of K n-bit strings
  with collision count C <= K 2^r and 2^m 2^r 2^(2e) <= K, the same two one-sided bounds hold:
      |Ax - Bx| 2^e <= 2^(mn) 2^m K,
  with Ax = sum_s sum_{x in S} [T s (h_s x)] 2^m and Bx = sum_s sum_z [T s z] K:
    * lhl_cext: the squared form from Owf34.lhl;
    * lhl_clin: both one-sided bounds (Owf42.sq_root).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf398

namespace Found.Owf399

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf33 (N)

theorem lhl_cext (m n e r : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n)
    (hC : sumL (fun x => count (fun x' => beqL x' x) S) S <= count (fun _ => true) S * pow2 r)
    (hK : pow2 m * pow2 r * pow2 (2 * e) <= count (fun _ => true) S)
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
  have h := Found.Owf34.lhl m n S hS T
  generalize sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) = A at h ⊢
  generalize sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) = B at h ⊢
  generalize sumL (fun x => count (fun x' => beqL x' x) S) S = C at h hC
  generalize count (fun _ => true) S = K at h hC hK ⊢
  generalize pow2 (m * n) = H at h ⊢
  generalize pow2 m = M at h hK ⊢
  generalize pow2 r = R at hC hK
  generalize pow2 (2 * e) = E at h hK ⊢
  have h0 : A * A + B * B <= 2 * A * B + H * M * (K * R * H * M * M) :=
    Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)))) _)
  have h1 := Nat.mul_le_mul_right E h0
  have e1 : (2 * A * B + H * M * (K * R * H * M * M)) * E =
      2 * A * B * E + H * M * (H * M) * K * (M * R * E) := by lib_nat
  rw [e1] at h1
  have hK' : M * R * E <= K := hK
  have h2 : H * M * (H * M) * K * (M * R * E) <= H * M * (H * M) * K * K := Nat.mul_le_mul_left _ hK'
  have e2 : H * M * (H * M) * K * K = H * M * K * (H * M * K) := by lib_nat
  rw [e2] at h2
  exact Nat.le_trans h1 (Nat.add_le_add_left h2 _)

theorem lhl_clin (m n e r : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n)
    (hC : sumL (fun x => count (fun x' => beqL x' x) S) S <= count (fun _ => true) S * pow2 r)
    (hK : pow2 m * pow2 r * pow2 (2 * e) <= count (fun _ => true) S) (T : List Bool -> List Bool -> Bool) :
    (sumL (fun s => sumL (fun x => bv (T s (Found.Owf20.rT m x s))) S * pow2 m) (allBits (m * n)) * pow2 e <=
      sumL (fun s => sumL (fun z => bv (T s z)) (allBits m) * count (fun _ => true) S) (allBits (m * n)) * pow2 e +
        pow2 (m * n) * pow2 m * count (fun _ => true) S) /\
    (sumL (fun s => sumL (fun z => bv (T s z)) (allBits m) * count (fun _ => true) S) (allBits (m * n)) * pow2 e <=
      sumL (fun s => sumL (fun x => bv (T s (Found.Owf20.rT m x s))) S * pow2 m) (allBits (m * n)) * pow2 e +
        pow2 (m * n) * pow2 m * count (fun _ => true) S) := by
  have h := lhl_cext m n e r S hS hC hK T
  have eA : sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) =
      sumL (fun s => sumL (fun x => bv (T s (Found.Owf20.rT m x s))) S * pow2 m) (allBits (m * n)) := by
    refine sumL_congr_mem _ _ _ (fun s hs => ?_)
    rw [<- Found.Owf362.nsum m n S hS s (allBits_len _ s hs) T, <- sumL_mulR]
    exact sumL_congr _ _ (fun z => (Found.Owf10.mul_assoc' _ _ _).symm) _
  have eB : sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) =
      sumL (fun s => sumL (fun z => bv (T s z)) (allBits m) * count (fun _ => true) S) (allBits (m * n)) :=
    sumL_congr _ _ (fun s => sumL_mulR _ _ _) _
  rw [eA, eB] at h
  generalize sumL (fun s => sumL (fun x => bv (T s (Found.Owf20.rT m x s))) S * pow2 m) (allBits (m * n)) = A at h ⊢
  generalize sumL (fun s => sumL (fun z => bv (T s z)) (allBits m) * count (fun _ => true) S) (allBits (m * n)) = B at h ⊢
  generalize pow2 (m * n) * pow2 m * count (fun _ => true) S = Z at h ⊢
  have hE : pow2 (2 * e) = pow2 e * pow2 e := by
    rw [Nat.two_mul, Found.Owf5.pow2_add]
  rw [hE] at h
  generalize pow2 e = P at h ⊢
  have h1 : (A * P) * (A * P) + (B * P) * (B * P) <= 2 * (A * P) * (B * P) + Z * Z := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h (Nat.le_of_eq ?_))
    · lib_nat
    · lib_nat
  have h2 : (B * P) * (B * P) + (A * P) * (A * P) <= 2 * (B * P) * (A * P) + Z * Z := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h1 (Nat.le_of_eq ?_))
    · lib_nat
    · lib_nat
  exact And.intro (Found.Owf42.sq_root _ _ _ h1) (Found.Owf42.sq_root _ _ _ h2)

end Found.Owf399

#print axioms Found.Owf399.lhl_cext
#print axioms Found.Owf399.lhl_clin
