/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 101. found/Pnp101 -- Haken's theorem with numbers: every resolution refutation of
  the pigeonhole principle PHP(6k, 6k - 1) has at least (18/17)^(3k) distinct clauses (proof
  complexity ladder, step 1: general resolution).

  Statement (haken_num): for k >= 1, n + 1 = 6 k and a resolution refutation p of PHP n,
      18 ^ (3 k) <= 17 ^ (3 k) * (number of distinct clauses of p).
  It is Pnp100.haken with t = r = 3 k, b = 2 k, L = 2 k^2 and N = n (n + 1) - L; the width
  condition is (k + a)(c + k) >= 2 k^2 when a + c = k. Proved:
    * two_mul', three_mul', six_mul', add_cancel_l', add_cancel_l_eq, swap4, pow_mul',
      pow_le, cancel_r, sq6: arithmetic by hand;
    * width_num: the width condition;
    * haken_num: the bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp100

namespace Found.Pnp101

open Found.Pnp62 (RProof)
open Found.Pnp66 (PHP)
open Found.Pnp93 (nodes)
open Found.Pnp98 (mul_add' add_mul' mul_le_r mul_pos')
open Found.Pnp99 (le_ex add_cancel_r' mul_le_l' mul_assoc' pow_pos')
open Found.Pnp100 (dd haken)

theorem two_mul' (k : Nat) : 2 * k = k + k := by
  have e := add_mul' 1 1 k
  rw [Nat.one_mul] at e
  exact e

theorem three_mul' (k : Nat) : 3 * k = 2 * k + k := by
  have e := add_mul' 2 1 k
  rw [Nat.one_mul] at e
  exact e

theorem six_mul' (k : Nat) : 6 * k = 3 * k + 3 * k := add_mul' 3 3 k

theorem add_cancel_l' {x a b : Nat} (h : x + a <= x + b) : a <= b := by
  rw [Nat.add_comm x a, Nat.add_comm x b] at h
  exact add_cancel_r' x h

theorem add_cancel_l_eq {x a b : Nat} (h : x + a = x + b) : a = b :=
  Nat.le_antisymm (add_cancel_l' (Nat.le_of_eq h)) (add_cancel_l' (Nat.le_of_eq h.symm))

theorem swap4 (x y z w : Nat) : (x * y) * (z * w) = (x * z) * (y * w) :=
  calc (x * y) * (z * w) = x * (y * (z * w)) := mul_assoc' x y (z * w)
    _ = x * ((y * z) * w) := by rw [mul_assoc' y z w]
    _ = x * ((z * y) * w) := by rw [Nat.mul_comm y z]
    _ = x * (z * (y * w)) := by rw [mul_assoc' z y w]
    _ = (x * z) * (y * w) := (mul_assoc' x z (y * w)).symm

theorem pow_mul' (a b : Nat) : forall r, (a * b) ^ r = a ^ r * b ^ r
  | 0 => rfl
  | r + 1 => by
    show (a * b) ^ r * (a * b) = (a ^ r * a) * (b ^ r * b)
    rw [pow_mul' a b r, swap4]

theorem pow_le {a b : Nat} (h : a <= b) : forall r, a ^ r <= b ^ r
  | 0 => Nat.le_refl 1
  | r + 1 => Nat.le_trans (mul_le_r (pow_le h r) a) (mul_le_l' h (b ^ r))

theorem cancel_r {x y z : Nat} (hz : 1 <= z) (h : x * z <= y * z) : x <= y := by
  cases Nat.lt_or_ge y x with
  | inr r => exact r
  | inl l =>
    have a : (y + 1) * z <= y * z := Nat.le_trans (mul_le_r l z) h
    rw [add_mul', Nat.one_mul] at a
    have b : z <= 0 := add_cancel_l' (Nat.le_trans a (Nat.le_of_eq (Nat.add_zero _).symm))
    exact absurd (Nat.le_trans hz b) (Nat.not_succ_le_zero 0)

theorem zpow {m : Nat} (h : 1 <= m) : (0 : Nat) ^ m = 0 := by
  cases m with
  | zero => exact absurd h (Nat.not_succ_le_zero 0)
  | succ m => exact Nat.mul_zero (0 ^ m)

theorem sq6 (k : Nat) : (6 * k) * (6 * k) = 18 * (2 * (k * k)) :=
  calc (6 * k) * (6 * k) = (6 * 6) * (k * k) := swap4 6 k 6 k
    _ = (18 * 2) * (k * k) := rfl
    _ = 18 * (2 * (k * k)) := mul_assoc' 18 2 (k * k)

/-- The width condition for t = 3 k, b = 2 k, L = 2 k^2. -/
theorem width_num (k s u : Nat) (hsu : s + u = 3 * k) (hs : s <= 2 * k) (hb : 2 * k < s + s) :
    2 * (k * k) <= s * u := by
  rw [three_mul', two_mul'] at hsu
  rw [two_mul'] at hs hb
  rw [two_mul']
  have ks : k <= s := by
    cases Nat.lt_or_ge s k with
    | inr r => exact r
    | inl l => exact absurd (Nat.lt_of_lt_of_le hb (Nat.add_le_add (Nat.le_of_lt l) (Nat.le_of_lt l))) (Nat.lt_irrefl _)
  cases le_ex _ _ ks with
  | intro a ha =>
    rw [ha] at hs hsu
    cases le_ex _ _ (add_cancel_l' hs) with
    | intro c hc =>
      have e1 : (k + a) + (c + k) = k + k + k := by
        rw [Nat.add_assoc k a, <- Nat.add_assoc a c k, <- hc, <- Nat.add_assoc]
      have hu : u = c + k := add_cancel_l_eq (hsu.trans e1.symm)
      rw [ha, hu]
      have e2 : k * k = a * k + c * k := by
        have t := add_mul' a c k
        rw [<- hc] at t
        exact t
      have lo : k * c + (k * k + a * k) <= (k + a) * (c + k) := by
        rw [mul_add']
        exact Nat.add_le_add (mul_le_r (Nat.le_add_right k a) c) (Nat.le_of_eq (add_mul' k a k).symm)
      have eq : k * k + k * k = k * c + (k * k + a * k) := by
        rw [congrArg (fun x => k * k + x) e2, Nat.mul_comm c k, <- Nat.add_assoc, Nat.add_comm]
      rw [eq]
      exact lo

/-- Haken's theorem with numbers. -/
theorem haken_num (k n : Nat) (hk : 1 <= k) (hn : n + 1 = 6 * k) (p : RProof (PHP n) []) :
    18 ^ (3 * k) <= 17 ^ (3 * k) * (dd (nodes p)).length := by
  have kk : 1 <= k * k := mul_pos' hk hk
  have hL : 1 <= 2 * (k * k) := by rw [two_mul']; exact Nat.le_trans kk (Nat.le_add_right _ _)
  have hb : 1 <= 2 * k := by rw [two_mul']; exact Nat.le_trans hk (Nat.le_add_right _ _)
  have hbt : 2 * k < 3 * k := by
    rw [three_mul']
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hk _)
  -- n >= 2 k and k <= n + 1
  have e6 : 6 * k = 2 * k + 4 * k := add_mul' 2 4 k
  have h4 : 1 <= 4 * k := Nat.le_trans (Nat.le_of_ble_eq_true rfl : 1 <= 4) (mul_le_l' hk 4)
  have n2 : 2 * k <= n := by
    have t : 2 * k + 1 <= n + 1 := by
      rw [hn, e6]
      exact Nat.add_le_add_left h4 _
    exact Nat.le_of_succ_le_succ t
  have k1 : k <= n + 1 := by
    rw [hn, six_mul', three_mul']
    exact Nat.le_trans (Nat.le_add_left k (2 * k)) (Nat.le_add_right _ _)
  have LM : 2 * (k * k) <= n * (n + 1) := by
    rw [<- mul_assoc' 2 k k]
    exact Nat.le_trans (mul_le_l' k1 (2 * k)) (mul_le_r n2 (n + 1))
  cases le_ex _ _ LM with
  | intro N hN =>
    have hM : N + 2 * (k * k) = n * (n + 1) := by rw [hN, Nat.add_comm]
    have H := haken n N (2 * (k * k)) (3 * k) (3 * k) (2 * k) p hM hL hb hbt (by rw [hn]; exact six_mul' k)
      (fun s u hsu hs hb' => width_num k s u hsu hs hb')
    have M1 : 1 <= n * (n + 1) := Nat.le_trans hL LM
    -- 18 N <= 17 M
    have M18 : n * (n + 1) <= 18 * (2 * (k * k)) := by
      rw [<- sq6, <- hn]
      exact mul_le_r (Nat.le_succ n) (n + 1)
    have e18 : 18 * N + 18 * (2 * (k * k)) = 17 * (n * (n + 1)) + n * (n + 1) := by
      rw [<- mul_add', hM, Nat.mul_comm 18, Nat.mul_comm 17]
      try rfl
    have N17 : 18 * N <= 17 * (n * (n + 1)) := by
      have t : 18 * N + 18 * (2 * (k * k)) <= 17 * (n * (n + 1)) + 18 * (2 * (k * k)) := by
        rw [e18]; exact Nat.add_le_add_left M18 _
      exact add_cancel_r' _ t
    cases Nat.lt_or_ge 0 N with
    | inr r =>
      have z : N = 0 := Found.Pnp66.le_zero_eq r
      rw [z, zpow (Nat.le_trans hb (Nat.le_of_lt hbt)), Nat.mul_zero] at H
      exact absurd (Nat.le_trans (pow_pos' M1 _) H) (Nat.not_succ_le_zero 0)
    | inl l =>
      have a : 18 ^ (3 * k) * N ^ (3 * k) <= (17 ^ (3 * k) * (dd (nodes p)).length) * N ^ (3 * k) := by
        rw [<- pow_mul' 18 N (3 * k)]
        refine Nat.le_trans (pow_le N17 _) ?_
        rw [pow_mul' 17 (n * (n + 1)) (3 * k), mul_assoc' (17 ^ (3 * k)) (dd (nodes p)).length (N ^ (3 * k))]
        exact mul_le_l' H _
      exact cancel_r (pow_pos' l _) a

end Found.Pnp101

#print axioms Found.Pnp101.two_mul'
#print axioms Found.Pnp101.three_mul'
#print axioms Found.Pnp101.six_mul'
#print axioms Found.Pnp101.add_cancel_l'
#print axioms Found.Pnp101.add_cancel_l_eq
#print axioms Found.Pnp101.swap4
#print axioms Found.Pnp101.pow_mul'
#print axioms Found.Pnp101.pow_le
#print axioms Found.Pnp101.cancel_r
#print axioms Found.Pnp101.zpow
#print axioms Found.Pnp101.sq6
#print axioms Found.Pnp101.width_num
#print axioms Found.Pnp101.haken_num
