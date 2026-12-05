/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 116. found/Owf116 -- the window masses under normalized parameter conditions.  With
  K0 = N + N, P0 = 2^K0, Gm = R K0 (every rounded surprise is at most Gm), the real mean
  a = sum_v clog(pcB RBu (v)^R) and the part count PP = sum_u [P(tk N u)], take the group
  deviations D = Gm d 2^K (weights) and d 2^K (indicator) with 2 L G <= d d.  Then
      L G a + (G Gm d + j L Gm) P0 <= R T P0  and  (S + G d + j L) 2^K1 <= L G PP
          give  #(outside pwin) * 2^(j+1) <= 4 * 2^(bl K1 (L G)),
      (R Lam + L G + G Gm d + j L Gm) P0 <= L G a
          gives #(outside rwin) * 2^(j+1) <= 2 * 2^(bl K0 (L G)).
    * gp_le, gr_le: the weights are at most Gm; sum_gp: the pseudo mean is twice the real one;
    * pwin_norm, rwin_norm: the masses.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf115

namespace Found.Owf116

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf37 (tk)
open Found.Owf73 (clog)
open Found.Owf83 (bl)
open Found.Owf94 (pcB)
open Found.Owf100 (RBu gS)
open Found.Owf101 (gRh pwin)
open Found.Owf102 (rwin)
open Found.Owf109 (mean_gS pow2_K1)
open Found.Owf113 (pwin_grp rwin_grp)
open Found.Owf115 (wR_le pcB_le gRh_le sum_le_const sum_sq_le hc_cheb)

theorem gp_le (F : List Bool -> List Bool) (N R : Nat) (u : List Bool) : gRh (gS F N) R u <= R * (N + N) :=
  gRh_le (gS F N) (N + N) R (fun _ => wR_le F N _ _) u

theorem gr_le (F : List Bool -> List Bool) (N R : Nat) (u : List Bool) :
    gRh (pcB (RBu F N) (N + N)) R u <= R * (N + N) :=
  gRh_le _ (N + N) R (fun u => pcB_le _ _ u) u

theorem sum_gp (F : List Bool -> List Bool) (N R : Nat) :
    sumL (gRh (gS F N) R) (allBits (N + (N + 1))) = 2 * sumL (gRh (pcB (RBu F N) (N + N)) R) (allBits (N + N)) :=
  mean_gS F N (fun c => clog (c ^ R))

theorem one_le_mul (a b : Nat) (ha : 1 <= a) (hb : 1 <= b) : 1 <= a * b :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one 1).symm) (Nat.mul_le_mul ha hb)

/-- The pseudo window mass under normalized conditions. -/
theorem pwin_norm (F : List Bool -> List Bool) (N : Nat) (P : List Bool -> Bool) (R T S L G d j : Nat)
    (hN : 1 <= N) (hR : 1 <= R) (hd : 1 <= d) (hdd : 2 * L * G <= d * d)
    (hU : L * G * sumL (gRh (pcB (RBu F N) (N + N)) R) (allBits (N + N)) +
        (G * (R * (N + N) * d) + j * L * (R * (N + N))) * pow2 (N + N) <= R * T * pow2 (N + N))
    (hS : (S + G * d + j * L) * pow2 (N + (N + 1)) <= L * G * sumL (fun u => bv (P (tk N u))) (allBits (N + (N + 1)))) :
    count (fun W => !(pwin F N P R T S (L * G) W)) (allBits (bl (N + (N + 1)) (L * G))) * 2 ^ (j + 1) <=
      2 * pow2 (bl (N + (N + 1)) (L * G)) + 2 * pow2 (bl (N + (N + 1)) (L * G)) := by
  have hP1 := pow2_K1 N
  have hpos : 1 <= pow2 (N + (N + 1)) := Found.Owf1.pow2_pos _
  -- the deviations
  refine pwin_grp F N P R T S L G (R * (N + N) * d * pow2 (N + (N + 1))) (d * pow2 (N + (N + 1))) j (R * (N + N))
    (gp_le F N R) (sum_le_const _ _ _ (gp_le F N R)) ?_ ?_ ?_ ?_
  · -- hU
    rw [sum_gp, hP1]
    revert hU
    generalize sumL (gRh (pcB (RBu F N) (N + N)) R) (allBits (N + N)) = a
    generalize pow2 (N + N) = P0
    generalize R * (N + N) = Gm
    intro hU
    have e1 : G * (L * (2 * a)) + G * (Gm * d * (2 * P0)) + j * (L * (Gm * (2 * P0))) =
        2 * (L * G * a + (G * (Gm * d) + j * L * Gm) * P0) := by lib_nat
    have e2 : R * T * (2 * P0) = 2 * (R * T * P0) := by lib_nat
    rw [e1, e2]
    exact Nat.mul_le_mul_left 2 hU
  · -- hL
    have e1 : S * pow2 (N + (N + 1)) + G * (d * pow2 (N + (N + 1))) + j * (L * (1 * pow2 (N + (N + 1)))) =
        (S + G * d + j * L) * pow2 (N + (N + 1)) := by
      generalize pow2 (N + (N + 1)) = P1
      lib_nat
    have e2 : G * (L * sumL (fun u => bv (P (tk N u))) (allBits (N + (N + 1)))) =
        L * G * sumL (fun u => bv (P (tk N u))) (allBits (N + (N + 1))) := by
      generalize sumL (fun u => bv (P (tk N u))) (allBits (N + (N + 1))) = A
      lib_nat
    rw [e1, e2]
    exact hS
  · -- hc1
    have hNN : 1 <= N + N := Nat.le_trans hN (Nat.le_add_right N N)
    have hD : 1 <= R * (N + N) * d * pow2 (N + (N + 1)) :=
      one_le_mul _ _ (one_le_mul _ _ (one_le_mul _ _ hR hNN) hd) hpos
    refine hc_cheb _ L G _ _ (one_le_mul _ _ hD hD) ?_
    have hsq := sum_sq_le (N + (N + 1)) (R * (N + N)) (gRh (gS F N) R) (gp_le F N R)
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left L hsq))) ?_
    generalize pow2 (N + (N + 1)) = P1
    generalize R * (N + N) = Gm
    have e1 : L * (Gm * Gm * P1) * P1 * (G + G) = (2 * L * G) * (Gm * Gm * P1 * P1) := by lib_nat
    have e2 : Gm * d * P1 * (Gm * d * P1) = (d * d) * (Gm * Gm * P1 * P1) := by lib_nat
    rw [e1, e2]
    exact Nat.mul_le_mul_right _ hdd
  · -- hc2
    refine hc_cheb _ L G _ _ (one_le_mul _ _ (one_le_mul _ _ hd hpos) (one_le_mul _ _ hd hpos)) ?_
    have hsq := sum_sq_le (N + (N + 1)) 1 (fun u => bv (P (tk N u))) (fun u => Found.Owf105.bv_le_one _)
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left L hsq))) ?_
    generalize pow2 (N + (N + 1)) = P1
    have e1 : L * (1 * 1 * P1) * P1 * (G + G) = (2 * L * G) * (P1 * P1) := by lib_nat
    have e2 : d * P1 * (d * P1) = (d * d) * (P1 * P1) := by lib_nat
    rw [e1, e2]
    exact Nat.mul_le_mul_right _ hdd

/-- The real window mass under normalized conditions. -/
theorem rwin_norm (F : List Bool -> List Bool) (N R Lam L G d j : Nat)
    (hN : 1 <= N) (hR : 1 <= R) (hd : 1 <= d) (hdd : 2 * L * G <= d * d)
    (hL : (R * Lam + L * G + G * (R * (N + N) * d) + j * L * (R * (N + N))) * pow2 (N + N) <=
      L * G * sumL (gRh (pcB (RBu F N) (N + N)) R) (allBits (N + N))) :
    count (fun W => !(rwin (RBu F N) (N + N) R Lam (L * G) W)) (allBits (bl (N + N) (L * G))) * 2 ^ (j + 1) <=
      2 * pow2 (bl (N + N) (L * G)) := by
  have hpos : 1 <= pow2 (N + N) := Found.Owf1.pow2_pos _
  have hNN : 1 <= N + N := Nat.le_trans hN (Nat.le_add_right N N)
  have hD : 1 <= R * (N + N) * d * pow2 (N + N) :=
    one_le_mul _ _ (one_le_mul _ _ (one_le_mul _ _ hR hNN) hd) hpos
  refine rwin_grp (RBu F N) (N + N) R Lam L G (R * (N + N) * d * pow2 (N + N)) j (R * (N + N))
    (gr_le F N R) (sum_le_const _ _ _ (gr_le F N R)) ?_ ?_
  · revert hL
    generalize sumL (gRh (pcB (RBu F N) (N + N)) R) (allBits (N + N)) = a
    generalize pow2 (N + N) = P0
    generalize R * (N + N) = Gm
    intro hL
    have e1 : (R * Lam + L * G) * P0 + G * (Gm * d * P0) + j * (L * (Gm * P0)) =
        (R * Lam + L * G + G * (Gm * d) + j * L * Gm) * P0 := by lib_nat
    have e2 : G * (L * a) = L * G * a := by lib_nat
    rw [e1, e2]
    exact hL
  · refine hc_cheb _ L G _ _ (one_le_mul _ _ hD hD) ?_
    have hsq := sum_sq_le (N + N) (R * (N + N)) (gRh (pcB (RBu F N) (N + N)) R) (gr_le F N R)
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left L hsq))) ?_
    generalize pow2 (N + N) = P0
    generalize R * (N + N) = Gm
    have e1 : L * (Gm * Gm * P0) * P0 * (G + G) = (2 * L * G) * (Gm * Gm * P0 * P0) := by lib_nat
    have e2 : Gm * d * P0 * (Gm * d * P0) = (d * d) * (Gm * Gm * P0 * P0) := by lib_nat
    rw [e1, e2]
    exact Nat.mul_le_mul_right _ hdd

end Found.Owf116

#print axioms Found.Owf116.gp_le
#print axioms Found.Owf116.gr_le
#print axioms Found.Owf116.sum_gp
#print axioms Found.Owf116.one_le_mul
#print axioms Found.Owf116.pwin_norm
#print axioms Found.Owf116.rwin_norm
