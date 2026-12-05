/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 115. found/Owf115 -- parameter tools: division with remainder, bounds on the window
  weights and the rare-bad-group condition from Chebyshev.
    * exists_div: X = q M + r with r < M;
    * pow_mono: a <= b gives a^R <= b^R;
    * pcB_le, wR_le: block counts are at most 2^K (resp. 2^(N+N)) for every input;
    * gRh_le: clog(h^R) <= R K when h <= 2^K;
    * sum_le_const, sum_sq_le: A1 <= Gm 2^K and A2 <= Gm Gm 2^K for a weight bounded by Gm;
    * hc_cheb: L A2 2^K (G + G) <= D D (D >= 1) gives #bad groups * (G + G) <= 2^(bl K L).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf114

namespace Found.Owf115

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL len_allBits)
open Found.Owf9 (sumL_mono)
open Found.Owf10 (sumL_bv)
open Found.Owf20 (sumL_const_eq)
open Found.Owf73 (clog)
open Found.Owf77 (clog_le)
open Found.Owf83 (bl)
open Found.Owf90 (badG)
open Found.Owf93 (wR)
open Found.Owf94 (pcB)
open Found.Owf101 (gRh)
open Found.Owf103 (cheb_drop)
open Found.Owf105 (count_le_all bv_le_one)

theorem exists_div (M : Nat) (hM : 1 <= M) : forall X : Nat, Exists fun q => Exists fun r => X = q * M + r /\ r < M
  | 0 => Exists.intro 0 (Exists.intro 0 (And.intro (by rw [Nat.zero_mul]) hM))
  | X + 1 => by
    have ⟨q, r, hX, hr⟩ := exists_div M hM X
    cases Nat.lt_or_ge (r + 1) M with
    | inl h => exact Exists.intro q (Exists.intro (r + 1) (And.intro (by rw [hX]; rfl) h))
    | inr h =>
      have hrM : r + 1 = M := Nat.le_antisymm hr h
      refine Exists.intro (q + 1) (Exists.intro 0 (And.intro ?_ hM))
      rw [hX, Nat.add_assoc, hrM, Found.Owf3.add_mul', Nat.one_mul]
      rfl

theorem pow_mono (a b : Nat) (h : a <= b) : forall R : Nat, a ^ R <= b ^ R
  | 0 => Nat.le_refl 1
  | R + 1 => Nat.mul_le_mul (pow_mono a b h R) h

theorem pcB_le (G : List Bool -> List Bool) (K : Nat) (u : List Bool) : pcB G K u <= pow2 K :=
  count_le_all _ K

theorem wR_le (F : List Bool -> List Bool) (N : Nat) (w r : List Bool) : wR F N w r <= pow2 (N + N) := by
  unfold wR
  rw [Found.Owf5.pow2_add, ← len_allBits N, Nat.mul_comm, ← sumL_const_eq]
  refine sumL_mono _ _ _ (fun w' _ => ?_)
  rw [← Nat.mul_one (count (fun _ => true) (allBits N)), ← sumL_const_eq]
  exact sumL_mono _ _ _ (fun r' _ => bv_le_one _)

theorem gRh_le (h : List Bool -> Nat) (K R : Nat) (hh : forall u, h u <= pow2 K) (u : List Bool) :
    gRh h R u <= R * K := by
  unfold gRh
  refine clog_le _ _ ?_
  rw [Found.Owf95.pow2_mul]
  exact pow_mono _ _ (hh u) R

theorem sum_le_const (K Gm : Nat) (g : List Bool -> Nat) (hg : forall u, g u <= Gm) :
    sumL g (allBits K) <= Gm * pow2 K := by
  rw [Nat.mul_comm, ← len_allBits K, ← sumL_const_eq]
  exact sumL_mono _ _ _ (fun u _ => hg u)

theorem sum_sq_le (K Gm : Nat) (g : List Bool -> Nat) (hg : forall u, g u <= Gm) :
    sumL (fun u => g u * g u) (allBits K) <= Gm * Gm * pow2 K :=
  sum_le_const K (Gm * Gm) (fun u => g u * g u) (fun u => Nat.mul_le_mul (hg u) (hg u))

/-- Rare bad groups from Chebyshev. -/
theorem hc_cheb (K L G D : Nat) (g : List Bool -> Nat) (hD : 1 <= D * D)
    (h : L * sumL (fun u => g u * g u) (allBits K) * pow2 K * (G + G) <= D * D) :
    count (badG K L (sumL g (allBits K)) D g) (allBits (bl K L)) * (G + G) <= pow2 (bl K L) := by
  have c := Nat.mul_le_mul_right (G + G) (cheb_drop K L D g)
  have e1 : count (badG K L (sumL g (allBits K)) D g) (allBits (bl K L)) * (D * D) * (G + G) =
      D * D * (count (badG K L (sumL g (allBits K)) D g) (allBits (bl K L)) * (G + G)) := by
    generalize count (badG K L (sumL g (allBits K)) D g) (allBits (bl K L)) = c
    lib_nat
  have e2 : L * sumL (fun u => g u * g u) (allBits K) * pow2 K * pow2 (bl K L) * (G + G) =
      L * sumL (fun u => g u * g u) (allBits K) * pow2 K * (G + G) * pow2 (bl K L) := by
    generalize L * sumL (fun u => g u * g u) (allBits K) * pow2 K = A
    lib_nat
  rw [e1, e2] at c
  exact Found.Owf10.mul_cancel_le (D * D) _ _ hD (Nat.le_trans c (Nat.mul_le_mul_right _ h))

end Found.Owf115

#print axioms Found.Owf115.exists_div
#print axioms Found.Owf115.pow_mono
#print axioms Found.Owf115.pcB_le
#print axioms Found.Owf115.wR_le
#print axioms Found.Owf115.gRh_le
#print axioms Found.Owf115.sum_le_const
#print axioms Found.Owf115.sum_sq_le
#print axioms Found.Owf115.hc_cheb
