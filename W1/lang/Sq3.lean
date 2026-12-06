/-
  lang/Sq3 — T43, cycle 200: 3 a square mod q ⇒ q ≡ ±1 (mod 12)   ((3/q) = (−1/q)(−3/q)).

    neg1_nonsq       q = 4k + 3: −1 is not a square                  (Euler)
    sq3_mod12        q > 3 prime, u² = 3 ⇒ q ≡ 1 or 11 (mod 12)
      q ≡ 1 (4): i exists, −3 = (iu)² is a square ⇒ 3 | q − 1 (Eisen.inert_neg3)
      q ≡ 3 (4): 3 | q − 1 would make −3 = z² and −1 = (z/u)² a square
  The input for Dirichlet in the class −1 mod 12.

  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Eisen
import W1.lang.GaussSplit
import W1.lang.EisenAp
import W1.lang.InertPow

namespace Sq3

open FTAChain ZMod

theorem mod4 (c : Nat) : ∃ d e, c = d * 4 + e ∧ e < 4 :=
  match div_exists 3 c with
  | ⟨d, e, k, hc, he⟩ => ⟨d, e, hc, Nat.lt_of_lt_of_le (Nat.lt_succ_self e) (by rw [show (4 : Nat) = 3 + 1 from rfl, ← he]; exact Nat.succ_le_succ (Nat.le_add_right e k))⟩

theorem mod3 (c : Nat) : ∃ d e, c = d * 3 + e ∧ e < 3 :=
  match div_exists 2 c with
  | ⟨d, e, k, hc, he⟩ => ⟨d, e, hc, Nat.lt_of_lt_of_le (Nat.lt_succ_self e) (by rw [show (3 : Nat) = 2 + 1 from rfl, ← he]; exact Nat.succ_le_succ (Nat.le_add_right e k))⟩

/-- an odd integer is not even. -/
theorem oddeven (x y : Int) (h : 2 * x + 1 = 2 * y) : False := GaussInt.int_odd_ne_even x y h

theorem neg1_nonsq (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k) + 1 + 1 + 1)
    (y : Zp (2 * (2 * k) + 1 + 1)) (hy : (ring (2 * (2 * k) + 1 + 1)).mul y y = (ring (2 * (2 * k) + 1 + 1)).neg (ring (2 * (2 * k) + 1 + 1)).one) : False := by
  have hy0 : y ≠ (ring (2 * (2 * k) + 1 + 1)).zero := fun e => by
    rw [e, DetChain.mul_zero] at hy
    have h1 : (ring (2 * (2 * k) + 1 + 1)).one = (ring (2 * (2 * k) + 1 + 1)).zero := by
      rw [← DetChain.neg_neg' (ring (2 * (2 * k) + 1 + 1)) (ring (2 * (2 * k) + 1 + 1)).one, ← hy]; exact (DetChain.neg_unique (ring (2 * (2 * k) + 1 + 1)) _ _ ((ring (2 * (2 * k) + 1 + 1)).zero_add _)).symm
    apply QChar.ne_pm (2 * k)
    rw [h1]; exact (DetChain.neg_unique (ring (2 * (2 * k) + 1 + 1)) _ _ ((ring (2 * (2 * k) + 1 + 1)).zero_add _)).symm
  have e := Euler.euler_square (2 * k) hpr y hy0
  rw [hy, TwoPower.negone_odd' (2 * (2 * k) + 1) k] at e
  exact QChar.ne_pm (2 * k) e

/-- **q ≡ 1 (mod 4), u² = 3 ⇒ q ≡ 1 (mod 12).** -/
theorem sq3_split (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k + 1) + 1 + 1 + 1)
    (u : Zp (2 * (2 * k + 1) + 1 + 1)) (hu : (ring (2 * (2 * k + 1) + 1 + 1)).mul u u = Eisen.three (2 * (2 * k + 1) + 1)) :
    ∃ s, 2 * (2 * k + 1) + 1 + 1 + 1 = s * 12 + 1 := by
  match GaussSplit.split_one_mod_four k hpr with
  | ⟨i, hi⟩ =>
    have hz : (ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).mul i u) ((ring (2 * (2 * k + 1) + 1 + 1)).mul i u) = (ring (2 * (2 * k + 1) + 1 + 1)).neg (Eisen.three (2 * (2 * k + 1) + 1)) := by
      rw [show (ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).mul i u) ((ring (2 * (2 * k + 1) + 1 + 1)).mul i u) = (ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).mul i i) ((ring (2 * (2 * k + 1) + 1 + 1)).mul u u) by lib_ring, hi, hu,
        DetChain.neg_mul_left, (ring (2 * (2 * k + 1) + 1 + 1)).one_mul]
    match Eisen.inert_neg3 (2 * (2 * k + 1) + 1) hpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) _ hz with
    | ⟨c, hc⟩ =>
      match mod4 c with
      | ⟨d, e, hd, he⟩ =>
        have h1 : 4 * k + 4 = (d * 4 + e) * 3 := (show 4 * k + 4 = 2 * (2 * k + 1) + 1 + 1 by lib_nat).trans (hc.trans (by rw [hd]))
        have hI : 4 * Int.ofNat k + 4 = (Int.ofNat d * 4 + Int.ofNat e) * 3 := congrArg Int.ofNat h1
        match e, he with
        | 0, _ => exact ⟨d, by rw [show 2 * (2 * k + 1) + 1 + 1 + 1 = (4 * k + 4) + 1 by lib_nat, h1]; lib_nat⟩
        | 1, _ => exact absurd hI (fun h0 => have h : 4 * Int.ofNat k + 4 = (Int.ofNat d * 4 + 1) * 3 := h0; oddeven (2 * Int.ofNat k - 6 * Int.ofNat d) 0 (by rw [show 2 * (2 * Int.ofNat k - 6 * Int.ofNat d) + 1 = (4 * Int.ofNat k + 4) - (Int.ofNat d * 4 + 1) * 3 by lib_int, h]; lib_int))
        | 2, _ => exact absurd hI (fun h0 => have h : 4 * Int.ofNat k + 4 = (Int.ofNat d * 4 + 2) * 3 := h0; PrimaryUnique.four_bad (Int.ofNat k - 3 * Int.ofNat d) (by rw [show 4 * (Int.ofNat k - 3 * Int.ofNat d) = (4 * Int.ofNat k + 4) - (Int.ofNat d * 4 + 2) * 3 + 2 by lib_int, h]; lib_int))
        | 3, _ => exact absurd hI (fun h0 => have h : 4 * Int.ofNat k + 4 = (Int.ofNat d * 4 + 3) * 3 := h0; oddeven (2 * Int.ofNat k - 6 * Int.ofNat d - 3) 0 (by rw [show 2 * (2 * Int.ofNat k - 6 * Int.ofNat d - 3) + 1 = (4 * Int.ofNat k + 4) - (Int.ofNat d * 4 + 3) * 3 by lib_int, h]; lib_int))
        | e + 4, he => exact absurd he (fun h => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 e) h))

/-- **q ≡ 3 (mod 4), q > 3, u² = 3 ⇒ q ≡ 11 (mod 12).** -/
theorem sq3_inert (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k) + 1 + 1 + 1)
    (h3 : 2 * (2 * k) + 1 + 1 + 1 ≠ 3) (u : Zp (2 * (2 * k) + 1 + 1)) (hu : (ring (2 * (2 * k) + 1 + 1)).mul u u = Eisen.three (2 * (2 * k) + 1)) :
    ∃ s, 2 * (2 * k) + 1 + 1 + 1 = s * 12 + 11 := by
  have hk : 1 ≤ k := by
    cases k with
    | zero => exact absurd rfl h3
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  have hJ : 2 ≤ 2 * (2 * k) + 1 := by
    match k, hk with
    | k + 1, _ => exact Nat.le_trans (Nat.le_add_left 2 (4 * k + 3)) (Nat.le_of_eq (by lib_nat))
  have hno : ¬ Dv (1 + 2) (2 * (2 * k) + 1 + 1) := fun hd => by
    match Eisen.split_neg3 (2 * (2 * k) + 1) hpr hd with
    | ⟨z, hz⟩ =>
      have hu0 : u ≠ (ring (2 * (2 * k) + 1 + 1)).zero := fun e => Eisen.three_ne_zero (2 * (2 * k) + 1) hJ (by rw [← hu, e, DetChain.mul_zero])
      have hw := ZMod.inv_exists (2 * (2 * k) + 1) hpr u hu0
      generalize Frobenius.pw (ring (2 * (2 * k) + 1 + 1)) u (2 * (2 * k) + 1) = w at hw
      apply neg1_nonsq k hpr ((ring (2 * (2 * k) + 1 + 1)).mul z w)
      rw [show (ring (2 * (2 * k) + 1 + 1)).mul ((ring (2 * (2 * k) + 1 + 1)).mul z w) ((ring (2 * (2 * k) + 1 + 1)).mul z w) = (ring (2 * (2 * k) + 1 + 1)).mul ((ring (2 * (2 * k) + 1 + 1)).mul z z) ((ring (2 * (2 * k) + 1 + 1)).mul w w) by lib_ring, hz, ← hu,
        show (ring (2 * (2 * k) + 1 + 1)).mul ((ring (2 * (2 * k) + 1 + 1)).neg ((ring (2 * (2 * k) + 1 + 1)).mul u u)) ((ring (2 * (2 * k) + 1 + 1)).mul w w) = (ring (2 * (2 * k) + 1 + 1)).neg ((ring (2 * (2 * k) + 1 + 1)).mul ((ring (2 * (2 * k) + 1 + 1)).mul w u) ((ring (2 * (2 * k) + 1 + 1)).mul w u)) by lib_ring, hw,
        (ring (2 * (2 * k) + 1 + 1)).one_mul]
  match mod3 (2 * (2 * k) + 1 + 1 + 1) with
  | ⟨c, e, hc, he⟩ =>
    match e, he with
    | 0, _ =>
      exfalso
      cases hpr 3 ⟨c, by rw [hc]; rfl⟩ with
      | inl e => exact Nat.noConfusion (Nat.succ.inj e)
      | inr e => exact h3 e.symm
    | 1, _ => exact absurd ⟨c, Nat.succ.inj (hc.trans (by rfl))⟩ hno
    | 2, _ =>
      match mod4 c with
      | ⟨d, f, hd, hf⟩ =>
        have h1 : 4 * k + 3 = (d * 4 + f) * 3 + 2 := (show 4 * k + 3 = 2 * (2 * k) + 1 + 1 + 1 by lib_nat).trans (hc.trans (by rw [hd]))
        have hI : 4 * Int.ofNat k + 3 = (Int.ofNat d * 4 + Int.ofNat f) * 3 + 2 := congrArg Int.ofNat h1
        match f, hf with
        | 0, _ => exact absurd hI (fun h0 => have h : 4 * Int.ofNat k + 3 = (Int.ofNat d * 4 + 0) * 3 + 2 := h0; oddeven (2 * Int.ofNat k + 1 - 6 * Int.ofNat d - 1) 0 (by rw [show 2 * (2 * Int.ofNat k + 1 - 6 * Int.ofNat d - 1) + 1 = (4 * Int.ofNat k + 3) - ((Int.ofNat d * 4 + 0) * 3 + 2) by lib_int, h]; lib_int))
        | 1, _ => exact absurd hI (fun h0 => have h : 4 * Int.ofNat k + 3 = (Int.ofNat d * 4 + 1) * 3 + 2 := h0; PrimaryUnique.four_bad (3 * Int.ofNat d - Int.ofNat k + 1) (by rw [show 4 * (3 * Int.ofNat d - Int.ofNat k + 1) = ((Int.ofNat d * 4 + 1) * 3 + 2) - (4 * Int.ofNat k + 3) + 2 by lib_int, ← h]; lib_int))
        | 2, _ => exact absurd hI (fun h0 => have h : 4 * Int.ofNat k + 3 = (Int.ofNat d * 4 + 2) * 3 + 2 := h0; oddeven (2 * Int.ofNat k - 6 * Int.ofNat d - 3) 0 (by rw [show 2 * (2 * Int.ofNat k - 6 * Int.ofNat d - 3) + 1 = (4 * Int.ofNat k + 3) - ((Int.ofNat d * 4 + 2) * 3 + 2) by lib_int, h]; lib_int))
        | 3, _ => exact ⟨d, by rw [show 2 * (2 * k) + 1 + 1 + 1 = 4 * k + 3 by lib_nat, h1]; lib_nat⟩
        | f + 4, hf => exact absurd hf (fun h => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 f) h))
    | e + 3, he => exact absurd he (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 e) h))

end Sq3

#print axioms Sq3.mod4
#print axioms Sq3.mod3
#print axioms Sq3.oddeven
#print axioms Sq3.neg1_nonsq
#print axioms Sq3.sq3_split
#print axioms Sq3.sq3_inert
