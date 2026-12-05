/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 117. found/Owf117 -- choosing the window bounds and the hash lengths from the real
  mean.  For t blocks with real mean a (t a <= R B0 P0), deviation budget E with E <= c R and
  t + E <= c' R, there is T with t a + E P0 <= R T P0 and a second-hash length m2 such that
  either m2 = 0 and T <= c + c' + 2 ee (little real entropy), or m2 + 2 ee = Lam with
  (R Lam + t + E) P0 <= t a and T <= Lam + c + c' + 1.  With c + c' + 4 ee + 3 <= S <= t, the
  first-hash length m1 = B0 + 1 - m2 (one bit of stretch) satisfies m1 + 2 ee + T' + 1 <= B0 + t
  (T' from S + T' = t + T), and when at most half of the pseudo inputs lie outside the window
  the extractor condition 2^m1 2^(2 ee) 2^T' <= #window of piece 101 holds.
    * choose_T: T and m2;
    * fit: the length condition;
    * hbig_of: the extractor condition from the window mass.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf116

namespace Found.Owf117

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf115 (exists_div)

theorem choose_T (t a R P0 E c c' ee B0 : Nat) (hR : 1 <= R) (hP : 1 <= P0)
    (hE : E <= c * R) (hE' : t + E <= c' * R) (ha : t * a <= R * B0 * P0) :
    Exists fun T => t * a + E * P0 <= R * T * P0 /\ Exists fun m2 => m2 <= B0 /\
      ((m2 = 0 /\ T <= c + c' + 2 * ee) \/
       (Exists fun Lam => m2 + 2 * ee = Lam /\ (R * Lam + t + E) * P0 <= t * a /\ T <= Lam + c + c' + 1)) := by
  have hM : 1 <= R * P0 := Nat.le_trans (Nat.le_of_eq (Nat.mul_one 1).symm) (Nat.mul_le_mul hR hP)
  have ⟨q, r, hq, hr⟩ := exists_div (R * P0) hM (t * a)
  refine Exists.intro (q + 1 + c) (And.intro ?_ ?_)
  · -- upper window bound
    have h1 : t * a <= q * (R * P0) + R * P0 := by rw [hq]; exact Nat.add_le_add_left (Nat.le_of_lt hr) _
    have h2 : E * P0 <= c * R * P0 := Nat.mul_le_mul_right _ hE
    have e : R * (q + 1 + c) * P0 = q * (R * P0) + R * P0 + c * R * P0 := by lib_nat
    rw [e]
    exact Nat.add_le_add h1 h2
  · -- q is at most B0
    have hqB : q <= B0 := by
      cases Nat.lt_or_ge B0 q with
      | inr h => exact h
      | inl h =>
        exfalso
        have h3 : (B0 + 1) * (R * P0) <= q * (R * P0) := Nat.mul_le_mul_right _ h
        have h4 : q * (R * P0) <= t * a := by rw [hq]; exact Nat.le_add_right _ _
        have h5 : R * B0 * P0 + R * P0 = (B0 + 1) * (R * P0) := by lib_nat
        have h6 : R * B0 * P0 < R * B0 * P0 + R * P0 := Nat.lt_add_of_pos_right hM
        rw [h5] at h6
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h6 (Nat.le_trans h3 (Nat.le_trans h4 ha)))
    cases Nat.lt_or_ge q (c' + 2 * ee) with
    | inl hsmall =>
      refine Exists.intro 0 (And.intro (Nat.zero_le _) (Or.inl (And.intro rfl ?_)))
      have h1 : q + 1 <= c' + 2 * ee := hsmall
      have e : q + 1 + c = c + (q + 1) := Nat.add_comm _ _
      rw [e, Nat.add_assoc]
      exact Nat.add_le_add_left h1 c
    | inr hbig =>
      have ⟨m2, hm2⟩ := Found.Owf10.exists_add _ _ hbig
      refine Exists.intro m2 (And.intro ?_ (Or.inr (Exists.intro (m2 + 2 * ee) (And.intro rfl (And.intro ?_ ?_)))))
      · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left m2 (c' + 2 * ee)) (Nat.le_of_eq hm2)) hqB
      · -- the real window bound
        have h1 : (R * (m2 + 2 * ee) + t + E) * P0 <= (R * (m2 + 2 * ee) + c' * R) * P0 := by
          rw [Nat.add_assoc]
          exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hE' _)
        have h2 : (R * (m2 + 2 * ee) + c' * R) * P0 = q * (R * P0) := by
          rw [← hm2]
          lib_nat
        have h3 : q * (R * P0) <= t * a := by rw [hq]; exact Nat.le_add_right _ _
        exact Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq h2) h3)
      · rw [← hm2]
        have e : c' + 2 * ee + m2 + 1 + c = m2 + 2 * ee + c + c' + 1 := by lib_nat
        rw [e]
        exact Nat.le_refl _

theorem cancel_r (a b c : Nat) (h : a + c <= b + c) : a <= b :=
  Found.Owf3.add_cancel_le c a b (by rw [Nat.add_comm c a, Nat.add_comm c b]; exact h)

/-- The length condition of the first hash. -/
theorem fit (t T S T' m1 m2 c c' ee B0 : Nat) (hS : c + c' + 4 * ee + 3 <= S) (hT : S + T' = t + T)
    (hm : m1 + m2 = B0 + 1)
    (hcase : (m2 = 0 /\ T <= c + c' + 2 * ee) \/
      (Exists fun Lam => m2 + 2 * ee = Lam /\ T <= Lam + c + c' + 1)) :
    m1 + 2 * ee + T' + 1 <= B0 + t := by
  -- add S to both sides
  refine cancel_r _ _ S ?_
  cases hcase with
  | inl h =>
    have ⟨h0, hT0⟩ := h
    rw [h0, Nat.add_zero] at hm
    have e1 : m1 + 2 * ee + T' + 1 + S = m1 + 2 * ee + 1 + (S + T') := by lib_nat
    rw [e1, hT, hm]
    have e2 : B0 + 1 + 2 * ee + 1 + (t + T) = (B0 + t) + (T + 2 * ee + 2) := by lib_nat
    rw [e2]
    refine Nat.add_le_add_left (Nat.le_trans ?_ hS) _
    have e3 : c + c' + 4 * ee + 3 = (c + c' + 2 * ee) + 2 * ee + 3 := by lib_nat
    rw [e3]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hT0 _) _) (Nat.le_add_right _ 1)
  | inr h =>
    have ⟨Lam, hL, hTL⟩ := h
    have e1 : m1 + 2 * ee + T' + 1 + S + (2 * ee + m2) = (m1 + m2) + 4 * ee + 1 + (S + T') := by lib_nat
    refine cancel_r _ _ (2 * ee + m2) ?_
    rw [e1, hT, hm]
    have e2 : B0 + 1 + 4 * ee + 1 + (t + T) = (B0 + t) + (T + 4 * ee + 2) := by lib_nat
    have e3 : B0 + t + S + (2 * ee + m2) = (B0 + t) + (S + Lam) := by rw [← hL]; lib_nat
    rw [e2, e3]
    refine Nat.add_le_add_left ?_ _
    have t1 : T + 4 * ee + 2 <= Lam + c + c' + 1 + 4 * ee + 2 := Nat.add_le_add_right (Nat.add_le_add_right hTL _) _
    have e4 : Lam + c + c' + 1 + 4 * ee + 2 = Lam + (c + c' + 4 * ee + 3) := by lib_nat
    rw [e4] at t1
    exact Nat.le_trans t1 (Nat.le_trans (Nat.add_le_add_left hS Lam) (Nat.le_of_eq (Nat.add_comm Lam S)))

/-- The extractor condition from the window mass. -/
theorem hbig_of (B1 m1 ee T' : Nat) (g : List Bool -> Bool) (hfit : m1 + 2 * ee + T' + 1 <= B1)
    (hout : count (fun W => !(g W)) (allBits B1) * 2 <= pow2 B1) :
    pow2 m1 * pow2 (2 * ee) * pow2 T' <= count g (allBits B1) := by
  have hh := Found.Owf110.compl_half g B1 hout
  have e : pow2 m1 * pow2 (2 * ee) * pow2 T' * 2 = pow2 (m1 + 2 * ee + T' + 1) := by
    rw [Found.Owf5.pow2_add, Found.Owf5.pow2_add, Found.Owf5.pow2_add]
    rfl
  refine Found.Owf10.mul_cancel_le 2 _ _ (Nat.le_succ 1) ?_
  show 2 * (pow2 m1 * pow2 (2 * ee) * pow2 T') <= 2 * count g (allBits B1)
  rw [Nat.mul_comm 2 (pow2 m1 * pow2 (2 * ee) * pow2 T'), Nat.mul_comm 2 (count g (allBits B1)), e]
  exact Nat.le_trans (Found.Owf95.pow2_le _ _ hfit) hh

end Found.Owf117

#print axioms Found.Owf117.choose_T
#print axioms Found.Owf117.cancel_r
#print axioms Found.Owf117.fit
#print axioms Found.Owf117.hbig_of
