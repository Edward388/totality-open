/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 86. found/Owf86 -- grouped Chernoff: additive concentration of a hit count with an
  exponentially small failure count. The blocks are arranged in G groups of L blocks; a group is
  bad when its hit count deviates (Owf85.bad). If the bad groups are rare (c * 2G <= 2^(bl N L)),
  then
      #{w : at least j+1 bad groups} * 2^(j+1) <= 2 * (2^(bl N L))^G,
  and on every block sequence the total hit count B satisfies
      B * 2^N <= G L mu + G D + K L 2^N,   G L mu <= B * 2^N + G D + K L 2^N   (K = bad groups).

    * pow_frac: (k + r + 1)^k * r <= (k + r)^(k+1); two_pow: c * 2G <= H gives (H + c)^G <= 2 H^G;
    * grp_tail: the bound on the number of block sequences with many bad groups;
    * hits_le: a hit count over L blocks is at most L;
    * grp_dev: the two deviation bounds.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf85

namespace Found.Owf86

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf20 (sumL_const_eq)
open Found.Owf37 (tk dp)
open Found.Owf12 (mul_pow' pow_le_base)
open Found.Owf83 (bl bsum markov_exp ble_le)
open Found.Owf84 (cnt_all)
open Found.Owf85 (bad)

theorem pow_frac : forall (k r : Nat), (k + r + 1) ^ k * r <= (k + r) ^ (k + 1)
  | 0, r => by
    show 1 * r <= 1 * (0 + r)
    rw [Nat.zero_add]
    exact Nat.le_refl _
  | k + 1, r => by
    have ih := pow_frac k (r + 1)
    have e1 : k + (r + 1) + 1 = k + 1 + r + 1 := by lib_nat
    have e2 : k + (r + 1) = k + 1 + r := by lib_nat
    rw [e1, e2] at ih
    have hr : r <= k + 1 + r := Nat.le_add_left r (k + 1)
    generalize k + 1 + r = M at ih hr ⊢
    show (M + 1) ^ k * (M + 1) * r <= M ^ (k + 1) * M
    have h1 : (M + 1) * r <= M * (r + 1) := by
      have e3 : (M + 1) * r = M * r + r := by lib_nat
      have e4 : M * (r + 1) = M * r + M := by lib_nat
      rw [e3, e4]
      exact Nat.add_le_add_left hr _
    generalize (M + 1) ^ k = X at ih ⊢
    generalize M ^ (k + 1) = Z at ih ⊢
    have t1 := Nat.mul_le_mul_left X h1
    have t2 := Nat.mul_le_mul_right M ih
    have e5 : X * (M + 1) * r = X * ((M + 1) * r) := by lib_nat
    have e6 : X * (M * (r + 1)) = X * (r + 1) * M := by lib_nat
    rw [e5]
    rw [e6] at t1
    exact Nat.le_trans t1 t2

theorem two_pow (H c G : Nat) (h : c * (G + G) <= H) : (H + c) ^ G <= 2 * H ^ G := by
  cases G with
  | zero => exact Nat.le_succ 1
  | succ g =>
    have hf := pow_frac (g + 1) (g + 1)
    have hG : 1 <= g + 1 := Nat.succ_le_succ (Nat.zero_le g)
    have h2 : (g + 1 + (g + 1) + 1) ^ (g + 1) <= 2 * (g + 1 + (g + 1)) ^ (g + 1) := by
      apply Found.Owf10.mul_cancel_le (g + 1) _ _ hG
      have e : (g + 1 + (g + 1)) ^ (g + 1 + 1) = (g + 1 + (g + 1)) ^ (g + 1) * (g + 1 + (g + 1)) := rfl
      rw [e] at hf
      generalize (g + 1 + (g + 1)) ^ (g + 1) = X at hf ⊢
      generalize (g + 1 + (g + 1) + 1) ^ (g + 1) = Y at hf ⊢
      have e5 : X * (g + 1 + (g + 1)) = (g + 1) * (2 * X) := by lib_nat
      rw [e5, Nat.mul_comm Y] at hf
      exact hf
    have h3 : (g + 1 + (g + 1)) * (H + c) <= (g + 1 + (g + 1) + 1) * H := by
      have e6 : (g + 1 + (g + 1)) * (H + c) = (g + 1 + (g + 1)) * H + c * (g + 1 + (g + 1)) := by lib_nat
      have e7 : (g + 1 + (g + 1) + 1) * H = (g + 1 + (g + 1)) * H + H := by lib_nat
      rw [e6, e7]
      exact Nat.add_le_add_left h _
    have h4 := pow_le_base h3 (g + 1)
    rw [mul_pow', mul_pow'] at h4
    have hpos : 1 <= (g + 1 + (g + 1)) ^ (g + 1) := Found.Owf83.pow_le_exp _ (Nat.le_trans hG (Nat.le_add_right _ _)) 0 _ (Nat.zero_le _)
    apply Found.Owf10.mul_cancel_le ((g + 1 + (g + 1)) ^ (g + 1)) _ _ hpos
    refine Nat.le_trans h4 ?_
    have t := Nat.mul_le_mul_right (H ^ (g + 1)) h2
    refine Nat.le_trans t (Nat.le_of_eq ?_)
    generalize (g + 1 + (g + 1)) ^ (g + 1) = X
    generalize H ^ (g + 1) = Z
    lib_nat

theorem pow2_bv (b : Bool) : 2 ^ bv b = 1 + bv b := by cases b <;> rfl

/-- Few block sequences have many bad groups. -/
theorem grp_tail (N L G D mu j : Nat) (g : List Bool -> Bool)
    (hc : count (bad N L mu D g) (allBits (bl N L)) * (G + G) <= pow2 (bl N L)) :
    count (fun w => Nat.ble (j + 1) (bsum (bl N L) (fun v => bv (bad N L mu D g v)) G w))
        (allBits (bl (bl N L) G)) * 2 ^ (j + 1) <= 2 * pow2 (bl N L) ^ G := by
  refine Nat.le_trans (markov_exp 2 (bl N L) (j + 1) G (Nat.le_succ 1) _) ?_
  rw [sumL_congr _ _ (fun v => pow2_bv (bad N L mu D g v)), sumL_add, sumL_const_eq, cnt_all, Nat.mul_one, sumL_bv]
  exact two_pow _ _ G hc

theorem hits_le (N : Nat) (g : List Bool -> Bool) : forall L w, bsum N (fun u => bv (g u)) L w <= L
  | 0, _ => Nat.le_refl 0
  | L + 1, w => by
    show bv (g (tk N w)) + bsum N (fun u => bv (g u)) L (dp N w) <= L + 1
    have hb : bv (g (tk N w)) <= 1 := by
      cases g (tk N w) with
      | false => exact Nat.zero_le 1
      | true => exact Nat.le_refl 1
    rw [Nat.add_comm L 1]
    exact Nat.add_le_add hb (hits_le N g L (dp N w))

/-- One group: the deviation bounds with the bad-group slack. -/
theorem one_grp (N L D mu : Nat) (g : List Bool -> Bool) (hmu : mu <= pow2 N) (v : List Bool) :
    bsum N (fun u => bv (g u)) L v * pow2 N <= L * mu + D + bv (bad N L mu D g v) * (L * pow2 N) /\
      L * mu <= bsum N (fun u => bv (g u)) L v * pow2 N + D + bv (bad N L mu D g v) * (L * pow2 N) := by
  cases e : bad N L mu D g v with
  | true =>
    have hb := Nat.mul_le_mul_right (pow2 N) (hits_le N g L v)
    refine ⟨?_, ?_⟩
    · show _ <= L * mu + D + 1 * (L * pow2 N)
      rw [Nat.one_mul]
      exact Nat.le_trans hb (Nat.le_add_left _ _)
    · show _ <= _ + D + 1 * (L * pow2 N)
      rw [Nat.one_mul]
      exact Nat.le_trans (Nat.mul_le_mul_left L hmu) (Nat.le_add_left _ _)
  | false =>
    have e1 : Nat.ble (L * mu + D) (bsum N (fun u => bv (g u)) L v * pow2 N) = false := by
      unfold bad at e
      cases h : Nat.ble (L * mu + D) (bsum N (fun u => bv (g u)) L v * pow2 N) with
      | false => rfl
      | true => rw [h] at e; exact Bool.noConfusion e
    have e2 : Nat.ble (bsum N (fun u => bv (g u)) L v * pow2 N + D) (L * mu) = false := by
      unfold bad at e
      rw [e1] at e
      exact e
    have l1 := Found.Owf48.ble_f _ _ e1
    have l2 := Found.Owf48.ble_f _ _ e2
    refine ⟨?_, ?_⟩
    · show _ <= L * mu + D + 0 * (L * pow2 N)
      rw [Nat.zero_mul, Nat.add_zero]
      exact Nat.le_of_lt l1
    · show _ <= _ + D + 0 * (L * pow2 N)
      rw [Nat.zero_mul, Nat.add_zero]
      exact Nat.le_of_lt l2

/-- The total deviation over G groups. -/
theorem grp_dev (N L D mu : Nat) (g : List Bool -> Bool) (hmu : mu <= pow2 N) : forall G w,
    bsum (bl N L) (fun v => bsum N (fun u => bv (g u)) L v) G w * pow2 N <=
        G * (L * mu) + G * D + bsum (bl N L) (fun v => bv (bad N L mu D g v)) G w * (L * pow2 N) /\
      G * (L * mu) <= bsum (bl N L) (fun v => bsum N (fun u => bv (g u)) L v) G w * pow2 N + G * D +
        bsum (bl N L) (fun v => bv (bad N L mu D g v)) G w * (L * pow2 N)
  | 0, _ => ⟨Nat.le_of_eq (by show 0 * pow2 N = 0 * (L * mu) + 0 * D + 0 * (L * pow2 N); lib_nat),
      Nat.le_of_eq (by show 0 * (L * mu) = 0 * pow2 N + 0 * D + 0 * (L * pow2 N); lib_nat)⟩
  | G + 1, w => by
    have ⟨a1, a2⟩ := one_grp N L D mu g hmu (tk (bl N L) w)
    have ⟨b1, b2⟩ := grp_dev N L D mu g hmu G (dp (bl N L) w)
    show (bsum N (fun u => bv (g u)) L (tk (bl N L) w) +
          bsum (bl N L) (fun v => bsum N (fun u => bv (g u)) L v) G (dp (bl N L) w)) * pow2 N <=
        (G + 1) * (L * mu) + (G + 1) * D + (bv (bad N L mu D g (tk (bl N L) w)) +
          bsum (bl N L) (fun v => bv (bad N L mu D g v)) G (dp (bl N L) w)) * (L * pow2 N) /\
      (G + 1) * (L * mu) <= (bsum N (fun u => bv (g u)) L (tk (bl N L) w) +
          bsum (bl N L) (fun v => bsum N (fun u => bv (g u)) L v) G (dp (bl N L) w)) * pow2 N + (G + 1) * D +
        (bv (bad N L mu D g (tk (bl N L) w)) +
          bsum (bl N L) (fun v => bv (bad N L mu D g v)) G (dp (bl N L) w)) * (L * pow2 N)
    generalize bsum N (fun u => bv (g u)) L (tk (bl N L) w) = x at a1 a2 ⊢
    generalize bsum (bl N L) (fun v => bsum N (fun u => bv (g u)) L v) G (dp (bl N L) w) = y at b1 b2 ⊢
    generalize bv (bad N L mu D g (tk (bl N L) w)) = p at a1 a2 ⊢
    generalize bsum (bl N L) (fun v => bv (bad N L mu D g v)) G (dp (bl N L) w) = q at b1 b2 ⊢
    generalize L * pow2 N = Q at a1 a2 b1 b2 ⊢
    generalize pow2 N = P at a1 a2 b1 b2 ⊢
    generalize L * mu = M at a1 a2 b1 b2 ⊢
    refine ⟨?_, ?_⟩
    · have t := Nat.add_le_add a1 b1
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t (Nat.le_of_eq ?_)) <;> lib_nat
    · have t := Nat.add_le_add a2 b2
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t (Nat.le_of_eq ?_)) <;> lib_nat

end Found.Owf86

#print axioms Found.Owf86.pow_frac
#print axioms Found.Owf86.two_pow
#print axioms Found.Owf86.pow2_bv
#print axioms Found.Owf86.grp_tail
#print axioms Found.Owf86.hits_le
#print axioms Found.Owf86.one_grp
#print axioms Found.Owf86.grp_dev
