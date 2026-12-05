/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 113. found/Owf113 -- grouped Chernoff for bounded weights and exponentially small
  window masses.  Arrange t = L * G blocks of K bits in G groups of L blocks; a group is bad
  when its sum of a weight g <= Gm deviates by D (piece 90).  If bad groups are rare
  (#bad * 2G <= 2^(bl K L)), at most 2 (2^(bl K L))^G / 2^(j+1) block sequences have more than
  j bad groups, and every other sequence has its flat sum within G D + j L Gm 2^K of the mean:
      bsum * 2^K <= G L A1 + G D + j L Gm 2^K,     G L A1 <= bsum * 2^K + G D + j L Gm 2^K.
  Applied to the two pseudo-window weights and the real-window weight:
      #(outside pwin) * 2^(j+1) <= 2 * 2^(bl K1 t) + 2 * 2^(bl K1 t),
      #(outside rwin) * 2^(j+1) <= 2 * 2^(bl K0 t).
    * tail_gen: the Markov step for any group predicate;
    * bsum_le, one_grpG, grp_devG, good_dev: the deviation bounds;
    * pow2_bl: 2^(bl K G) = (2^K)^G;
    * pwin_grp, rwin_grp: the window masses.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf112

namespace Found.Owf113

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf20 (sumL_const_eq)
open Found.Owf37 (tk dp)
open Found.Owf48 (ble_f)
open Found.Owf83 (bl bsum markov_exp)
open Found.Owf84 (cnt_all)
open Found.Owf86 (two_pow pow2_bv)
open Found.Owf90 (badG)
open Found.Owf94 (pcB)
open Found.Owf100 (gS)
open Found.Owf101 (gRh pwin)
open Found.Owf102 (rwin)
open Found.Owf103 (or_false count_or_le)
open Found.Owf112 (bsum_grp bl_grp)

/-- The Markov step for any group predicate. -/
theorem tail_gen (K' G j : Nat) (beta : List Bool -> Bool) (hc : count beta (allBits K') * (G + G) <= pow2 K') :
    count (fun w => Nat.ble (j + 1) (bsum K' (fun v => bv (beta v)) G w)) (allBits (bl K' G)) * 2 ^ (j + 1) <=
      2 * pow2 K' ^ G := by
  refine Nat.le_trans (markov_exp 2 K' (j + 1) G (Nat.le_succ 1) _) ?_
  rw [sumL_congr _ _ (fun v => pow2_bv (beta v)), sumL_add, sumL_const_eq, cnt_all, Nat.mul_one, sumL_bv]
  exact two_pow _ _ G hc

theorem bsum_le (K Gm : Nat) (g : List Bool -> Nat) (hg : forall u, g u <= Gm) : forall L w, bsum K g L w <= L * Gm
  | 0, _ => Nat.le_of_eq (Nat.zero_mul Gm).symm
  | L + 1, w => by
    show g (tk K w) + bsum K g L (dp K w) <= (L + 1) * Gm
    rw [Found.Owf3.add_mul', Nat.one_mul, Nat.add_comm (L * Gm)]
    exact Nat.add_le_add (hg _) (bsum_le K Gm g hg L (dp K w))

theorem one_grpG (K L D A1 Gm : Nat) (g : List Bool -> Nat) (hg : forall u, g u <= Gm) (hA : A1 <= Gm * pow2 K)
    (v : List Bool) :
    bsum K g L v * pow2 K <= L * A1 + D + bv (badG K L A1 D g v) * (L * (Gm * pow2 K)) /\
      L * A1 <= bsum K g L v * pow2 K + D + bv (badG K L A1 D g v) * (L * (Gm * pow2 K)) := by
  cases e : badG K L A1 D g v with
  | true =>
    have hb : bsum K g L v * pow2 K <= L * (Gm * pow2 K) := by
      rw [← Found.Owf10.mul_assoc']
      exact Nat.mul_le_mul_right _ (bsum_le K Gm g hg L v)
    refine ⟨?_, ?_⟩
    · show _ <= L * A1 + D + 1 * (L * (Gm * pow2 K))
      rw [Nat.one_mul]
      exact Nat.le_trans hb (Nat.le_add_left _ _)
    · show _ <= _ + D + 1 * (L * (Gm * pow2 K))
      rw [Nat.one_mul]
      exact Nat.le_trans (Nat.mul_le_mul_left L hA) (Nat.le_add_left _ _)
  | false =>
    have ⟨e1, e2⟩ := or_false _ _ e
    have l1 := ble_f _ _ e1
    have l2 := ble_f _ _ e2
    refine ⟨?_, ?_⟩
    · show _ <= L * A1 + D + 0 * (L * (Gm * pow2 K))
      rw [Nat.zero_mul, Nat.add_zero]
      exact Nat.le_of_lt l1
    · show _ <= _ + D + 0 * (L * (Gm * pow2 K))
      rw [Nat.zero_mul, Nat.add_zero]
      exact Nat.le_of_lt l2

theorem grp_devG (K L D A1 Gm : Nat) (g : List Bool -> Nat) (hg : forall u, g u <= Gm) (hA : A1 <= Gm * pow2 K) :
    forall G w,
      bsum (bl K L) (fun v => bsum K g L v) G w * pow2 K <=
          G * (L * A1) + G * D + bsum (bl K L) (fun v => bv (badG K L A1 D g v)) G w * (L * (Gm * pow2 K)) /\
        G * (L * A1) <= bsum (bl K L) (fun v => bsum K g L v) G w * pow2 K + G * D +
          bsum (bl K L) (fun v => bv (badG K L A1 D g v)) G w * (L * (Gm * pow2 K))
  | 0, _ => ⟨Nat.le_of_eq (by show 0 * pow2 K = 0 * (L * A1) + 0 * D + 0 * (L * (Gm * pow2 K)); lib_nat),
      Nat.le_of_eq (by show 0 * (L * A1) = 0 * pow2 K + 0 * D + 0 * (L * (Gm * pow2 K)); lib_nat)⟩
  | G + 1, w => by
    have ⟨a1, a2⟩ := one_grpG K L D A1 Gm g hg hA (tk (bl K L) w)
    have ⟨b1, b2⟩ := grp_devG K L D A1 Gm g hg hA G (dp (bl K L) w)
    show (bsum K g L (tk (bl K L) w) + bsum (bl K L) (fun v => bsum K g L v) G (dp (bl K L) w)) * pow2 K <=
        (G + 1) * (L * A1) + (G + 1) * D + (bv (badG K L A1 D g (tk (bl K L) w)) +
          bsum (bl K L) (fun v => bv (badG K L A1 D g v)) G (dp (bl K L) w)) * (L * (Gm * pow2 K)) /\
      (G + 1) * (L * A1) <= (bsum K g L (tk (bl K L) w) +
          bsum (bl K L) (fun v => bsum K g L v) G (dp (bl K L) w)) * pow2 K + (G + 1) * D +
        (bv (badG K L A1 D g (tk (bl K L) w)) +
          bsum (bl K L) (fun v => bv (badG K L A1 D g v)) G (dp (bl K L) w)) * (L * (Gm * pow2 K))
    generalize bsum K g L (tk (bl K L) w) = x at a1 a2 ⊢
    generalize bsum (bl K L) (fun v => bsum K g L v) G (dp (bl K L) w) = y at b1 b2 ⊢
    generalize bv (badG K L A1 D g (tk (bl K L) w)) = p at a1 a2 ⊢
    generalize bsum (bl K L) (fun v => bv (badG K L A1 D g v)) G (dp (bl K L) w) = q at b1 b2 ⊢
    generalize L * (Gm * pow2 K) = Q at a1 a2 b1 b2 ⊢
    generalize pow2 K = P at a1 a2 b1 b2 ⊢
    generalize L * A1 = M at a1 a2 b1 b2 ⊢
    refine ⟨?_, ?_⟩
    · have t := Nat.add_le_add a1 b1
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t (Nat.le_of_eq ?_)) <;> lib_nat
    · have t := Nat.add_le_add a2 b2
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t (Nat.le_of_eq ?_)) <;> lib_nat

/-- On a sequence with at most j bad groups the flat sum is within G D + j L Gm 2^K of the mean. -/
theorem good_dev (K L G D A1 Gm j : Nat) (g : List Bool -> Nat) (hg : forall u, g u <= Gm)
    (hA : A1 <= Gm * pow2 K) (w : List Bool)
    (hgood : Nat.ble (j + 1) (bsum (bl K L) (fun v => bv (badG K L A1 D g v)) G w) = false) :
    bsum K g (L * G) w * pow2 K <= G * (L * A1) + G * D + j * (L * (Gm * pow2 K)) /\
      G * (L * A1) <= bsum K g (L * G) w * pow2 K + G * D + j * (L * (Gm * pow2 K)) := by
  have hj : bsum (bl K L) (fun v => bv (badG K L A1 D g v)) G w <= j := Nat.le_of_lt_succ (ble_f _ _ hgood)
  have hq := Nat.mul_le_mul_right (L * (Gm * pow2 K)) hj
  have ⟨d1, d2⟩ := grp_devG K L D A1 Gm g hg hA G w
  rw [bsum_grp]
  exact ⟨Nat.le_trans d1 (Nat.add_le_add_left hq _), Nat.le_trans d2 (Nat.add_le_add_left hq _)⟩

theorem pow2_bl (K : Nat) : forall G, pow2 (bl K G) = pow2 K ^ G
  | 0 => rfl
  | G + 1 => by
    show pow2 (K + bl K G) = pow2 K ^ G * pow2 K
    rw [Found.Owf5.pow2_add, pow2_bl K G, Nat.mul_comm]

section pseudo
variable (F : List Bool -> List Bool) (N : Nat) (P : List Bool -> Bool) (R T S L G D D' j Gm : Nat)

/-- The pseudo window mass, exponentially small in j. -/
theorem pwin_grp
    (hg : forall u, gRh (gS F N) R u <= Gm)
    (hA : sumL (gRh (gS F N) R) (allBits (N + (N + 1))) <= Gm * pow2 (N + (N + 1)))
    (hU : G * (L * sumL (gRh (gS F N) R) (allBits (N + (N + 1)))) + G * D + j * (L * (Gm * pow2 (N + (N + 1)))) <=
      (R * T) * pow2 (N + (N + 1)))
    (hL : S * pow2 (N + (N + 1)) + G * D' + j * (L * (1 * pow2 (N + (N + 1)))) <=
      G * (L * sumL (fun u => bv (P (tk N u))) (allBits (N + (N + 1)))))
    (hc1 : count (badG (N + (N + 1)) L (sumL (gRh (gS F N) R) (allBits (N + (N + 1)))) D (gRh (gS F N) R))
      (allBits (bl (N + (N + 1)) L)) * (G + G) <= pow2 (bl (N + (N + 1)) L))
    (hc2 : count (badG (N + (N + 1)) L (sumL (fun u => bv (P (tk N u))) (allBits (N + (N + 1)))) D'
      (fun u => bv (P (tk N u)))) (allBits (bl (N + (N + 1)) L)) * (G + G) <= pow2 (bl (N + (N + 1)) L)) :
    count (fun W => !(pwin F N P R T S (L * G) W)) (allBits (bl (N + (N + 1)) (L * G))) * 2 ^ (j + 1) <=
      2 * pow2 (bl (N + (N + 1)) (L * G)) + 2 * pow2 (bl (N + (N + 1)) (L * G)) := by
  have hP1 : forall u, bv (P (tk N u)) <= 1 := fun u => Found.Owf105.bv_le_one _
  have hPA : sumL (fun u => bv (P (tk N u))) (allBits (N + (N + 1))) <= 1 * pow2 (N + (N + 1)) := by
    rw [Nat.one_mul]
    exact Nat.le_trans (Nat.le_of_eq (sumL_bv _ _)) (Found.Owf105.count_le_all _ _)
  have hout : forall W, (!(pwin F N P R T S (L * G) W)) = true ->
      Nat.ble (j + 1) (bsum (bl (N + (N + 1)) L) (fun v => bv (badG (N + (N + 1)) L
        (sumL (gRh (gS F N) R) (allBits (N + (N + 1)))) D (gRh (gS F N) R) v)) G W) = true \/
      Nat.ble (j + 1) (bsum (bl (N + (N + 1)) L) (fun v => bv (badG (N + (N + 1)) L
        (sumL (fun u => bv (P (tk N u))) (allBits (N + (N + 1)))) D' (fun u => bv (P (tk N u))) v)) G W) = true := by
    intro W hW
    cases e1 : Nat.ble (j + 1) (bsum (bl (N + (N + 1)) L) (fun v => bv (badG (N + (N + 1)) L
        (sumL (gRh (gS F N) R) (allBits (N + (N + 1)))) D (gRh (gS F N) R) v)) G W) with
    | true => exact Or.inl rfl
    | false =>
      cases e2 : Nat.ble (j + 1) (bsum (bl (N + (N + 1)) L) (fun v => bv (badG (N + (N + 1)) L
          (sumL (fun u => bv (P (tk N u))) (allBits (N + (N + 1)))) D' (fun u => bv (P (tk N u))) v)) G W) with
      | true => exact Or.inr rfl
      | false =>
        exfalso
        have u1 := (good_dev _ _ _ _ _ _ _ _ hg hA W e1).1
        have l2 := (good_dev _ _ _ _ _ _ _ _ hP1 hPA W e2).2
        have hup : bsum (N + (N + 1)) (gRh (gS F N) R) (L * G) W <= R * T := by
          cases Nat.lt_or_ge (R * T) (bsum (N + (N + 1)) (gRh (gS F N) R) (L * G) W) with
          | inr h => exact h
          | inl h =>
            exfalso
            exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
              (Found.Owf95.lt_mul_pos _ _ _ h (Found.Owf1.pow2_pos _)) u1) hU)
        have hlo : S <= bsum (N + (N + 1)) (fun u => bv (P (tk N u))) (L * G) W := by
          cases Nat.lt_or_ge (bsum (N + (N + 1)) (fun u => bv (P (tk N u))) (L * G) W) S with
          | inr h => exact h
          | inl h =>
            exfalso
            have h3 : bsum (N + (N + 1)) (fun u => bv (P (tk N u))) (L * G) W * pow2 (N + (N + 1)) + G * D' +
                j * (L * (1 * pow2 (N + (N + 1)))) <
                S * pow2 (N + (N + 1)) + G * D' + j * (L * (1 * pow2 (N + (N + 1)))) :=
              Nat.add_lt_add_right (Nat.add_lt_add_right
                (Found.Owf95.lt_mul_pos _ _ _ h (Found.Owf1.pow2_pos _)) _) _
            exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt l2 (Nat.lt_of_lt_of_le h3 hL))
        have hp : pwin F N P R T S (L * G) W = true := by
          unfold pwin
          rw [Nat.ble_eq_true_of_le hup, Nat.ble_eq_true_of_le hlo]
          rfl
        rw [hp] at hW
        exact Bool.noConfusion hW
  have hcnt := count_or_le _ _ _ hout (allBits (bl (N + (N + 1)) (L * G)))
  have t1 := tail_gen (bl (N + (N + 1)) L) G j _ hc1
  have t2 := tail_gen (bl (N + (N + 1)) L) G j _ hc2
  rw [← bl_grp] at t1 t2
  rw [← pow2_bl, ← bl_grp] at t1 t2
  refine Nat.le_trans (Nat.mul_le_mul_right _ hcnt) ?_
  rw [Found.Owf3.add_mul']
  exact Nat.add_le_add t1 t2

end pseudo

section real
variable (Gf : List Bool -> List Bool) (K R Lam L G D j Gm : Nat)

/-- The real window mass, exponentially small in j. -/
theorem rwin_grp
    (hg : forall u, gRh (pcB Gf K) R u <= Gm)
    (hA : sumL (gRh (pcB Gf K) R) (allBits K) <= Gm * pow2 K)
    (hL : (R * Lam + L * G) * pow2 K + G * D + j * (L * (Gm * pow2 K)) <=
      G * (L * sumL (gRh (pcB Gf K) R) (allBits K)))
    (hc : count (badG K L (sumL (gRh (pcB Gf K) R) (allBits K)) D (gRh (pcB Gf K) R))
      (allBits (bl K L)) * (G + G) <= pow2 (bl K L)) :
    count (fun W => !(rwin Gf K R Lam (L * G) W)) (allBits (bl K (L * G))) * 2 ^ (j + 1) <=
      2 * pow2 (bl K (L * G)) := by
  have hout : forall W, (!(rwin Gf K R Lam (L * G) W)) = true ->
      Nat.ble (j + 1) (bsum (bl K L) (fun v => bv (badG K L (sumL (gRh (pcB Gf K) R) (allBits K)) D
        (gRh (pcB Gf K) R) v)) G W) = true \/ false = true := by
    intro W hW
    cases e1 : Nat.ble (j + 1) (bsum (bl K L) (fun v => bv (badG K L (sumL (gRh (pcB Gf K) R) (allBits K)) D
        (gRh (pcB Gf K) R) v)) G W) with
    | true => exact Or.inl rfl
    | false =>
      exfalso
      have l1 := (good_dev _ _ _ _ _ _ _ _ hg hA W e1).2
      have hlo : R * Lam + L * G <= bsum K (gRh (pcB Gf K) R) (L * G) W := by
        cases Nat.lt_or_ge (bsum K (gRh (pcB Gf K) R) (L * G) W) (R * Lam + L * G) with
        | inr h => exact h
        | inl h =>
          exfalso
          have h3 : bsum K (gRh (pcB Gf K) R) (L * G) W * pow2 K + G * D + j * (L * (Gm * pow2 K)) <
              (R * Lam + L * G) * pow2 K + G * D + j * (L * (Gm * pow2 K)) :=
            Nat.add_lt_add_right (Nat.add_lt_add_right (Found.Owf95.lt_mul_pos _ _ _ h (Found.Owf1.pow2_pos _)) _) _
          exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt l1 (Nat.lt_of_lt_of_le h3 hL))
      have hp : rwin Gf K R Lam (L * G) W = true := by
        unfold rwin
        rw [Nat.ble_eq_true_of_le hlo]
      rw [hp] at hW
      exact Bool.noConfusion hW
  have hcnt := count_or_le _ _ (fun _ => false) hout (allBits (bl K (L * G)))
  have h0 : forall A : List (List Bool), count (fun _ => false) A = 0 := by
    intro A
    induction A with
    | nil => rfl
    | cons _ _ ih => exact ih
  rw [h0, Nat.add_zero] at hcnt
  have t1 := tail_gen (bl K L) G j _ hc
  rw [← pow2_bl, ← bl_grp] at t1
  exact Nat.le_trans (Nat.mul_le_mul_right _ hcnt) t1

end real

end Found.Owf113

#print axioms Found.Owf113.tail_gen
#print axioms Found.Owf113.bsum_le
#print axioms Found.Owf113.one_grpG
#print axioms Found.Owf113.grp_devG
#print axioms Found.Owf113.good_dev
#print axioms Found.Owf113.pow2_bl
#print axioms Found.Owf113.pwin_grp
#print axioms Found.Owf113.rwin_grp
