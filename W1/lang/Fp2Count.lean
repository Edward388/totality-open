/-
  lang/Fp2Count — T43, cycle 74: tools for the supersingular count over 𝔽_{p²}, p = 4j + 3.

    key2, key2_inj    an injective order key on 𝔽_p × 𝔽_p: (a, b) ↦ a·p + b
    i2, hi2           i = (0, 1) has i² = −1 in 𝔽_p[i]
    inert_norm        u² + v² = p² ⇒ {u, v} = {p, 0}            (p inert in ℤ[i]: −1 is not a square mod p)

  Lean 4 core only, proofs by hand (lib_nat, lib_ring), no axioms.
-/
import W1.lang.Fp2Inst
import W1.lang.FinSign
import W1.lang.GaussSplit
import W1.lang.CMModular

namespace Fp2Count

open FTAChain ZMod Fp2

variable (j : Nat)

def key2 (x : Zp (2 * (2 * j) + 1 + 1) × Zp (2 * (2 * j) + 1 + 1)) : Nat := x.1.val * (2 * (2 * j) + 1 + 1 + 1) + x.2.val

theorem divmod_unique (P x y x' y' : Nat) (hy : y < P) (hy' : y' < P) (h : x * P + y = x' * P + y') : x = x' ∧ y = y' := by
  have hxx : x = x' := by
    cases Nat.lt_or_ge x x' with
    | inl hl =>
      exfalso
      have a : x * P + y < (x + 1) * P := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hy _
      have b : (x + 1) * P ≤ x' * P := Nat.mul_le_mul_right P hl
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h ▸ a) (Nat.le_trans b (Nat.le_add_right _ _)))
    | inr hg =>
      cases Nat.lt_or_ge x' x with
      | inl hl =>
        exfalso
        have a : x' * P + y' < (x' + 1) * P := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hy' _
        have b : (x' + 1) * P ≤ x * P := Nat.mul_le_mul_right P hl
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h ▸ a) (Nat.le_trans b (Nat.le_add_right _ _)))
      | inr hg' => exact Nat.le_antisymm hg' hg
  rw [hxx] at h
  exact ⟨hxx, QRChain.add_left_cancel' _ _ _ h⟩

theorem key2_inj (x y : Zp (2 * (2 * j) + 1 + 1) × Zp (2 * (2 * j) + 1 + 1)) (h : key2 j x = key2 j y) : x = y :=
  match divmod_unique _ _ _ _ _ x.2.property y.2.property h with
  | ⟨h1, h2⟩ => Prod.ext (Subtype.ext h1) (Subtype.ext h2)

def i2 : Zp (2 * (2 * j) + 1 + 1) × Zp (2 * (2 * j) + 1 + 1) := ((ring (2 * (2 * j) + 1 + 1)).zero, (ring (2 * (2 * j) + 1 + 1)).one)

theorem hi2 : (F2 (2 * (2 * j) + 1)).mul (i2 j) (i2 j) = (F2 (2 * (2 * j) + 1)).neg (F2 (2 * (2 * j) + 1)).one := by
  apply Prod.ext
  · show (ring (2 * (2 * j) + 1 + 1)).add ((ring (2 * (2 * j) + 1 + 1)).mul (ring (2 * (2 * j) + 1 + 1)).zero (ring (2 * (2 * j) + 1 + 1)).zero) ((ring (2 * (2 * j) + 1 + 1)).mul ((ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one) ((ring (2 * (2 * j) + 1 + 1)).mul (ring (2 * (2 * j) + 1 + 1)).one (ring (2 * (2 * j) + 1 + 1)).one)) = (ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one
    lib_ring
  · show (ring (2 * (2 * j) + 1 + 1)).add ((ring (2 * (2 * j) + 1 + 1)).mul (ring (2 * (2 * j) + 1 + 1)).zero (ring (2 * (2 * j) + 1 + 1)).one) ((ring (2 * (2 * j) + 1 + 1)).mul (ring (2 * (2 * j) + 1 + 1)).one (ring (2 * (2 * j) + 1 + 1)).zero) = (ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).zero
    lib_ring

/-- **p ≡ 3 (mod 4) is inert in ℤ[i]**: u² + v² = p² forces {u, v} = {p, 0}. -/
theorem inert_norm (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * j) + 1 + 1 + 1) (u v : Nat)
    (h : u * u + v * v = (2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) :
    (u = 2 * (2 * j) + 1 + 1 + 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2 * (2 * j) + 1 + 1 + 1) := by
  have hz : (ring (2 * (2 * j) + 1 + 1)).add ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (mk _ u)) ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ v) (mk _ v)) = (ring (2 * (2 * j) + 1 + 1)).zero := by
    rw [TwoPower.mk_mul, TwoPower.mk_mul, PrimeOneModQ.mk_add, h]
    exact Subtype.ext (dv_md_zero _ _ ⟨2 * (2 * j) + 1 + 1 + 1, rfl⟩)
  have hv : mk (2 * (2 * j) + 1 + 1) v = (ring (2 * (2 * j) + 1 + 1)).zero := by
    by_cases hv0 : mk (2 * (2 * j) + 1 + 1) v = (ring (2 * (2 * j) + 1 + 1)).zero
    · exact hv0
    · exfalso
      let w := (ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (ConicSum.iv (2 * j) (mk _ v))
      have hvi := ConicSum.iv_mul_self (2 * j) hpr _ hv0
      apply GaussSplit.inert_three_mod_four j hpr w
      have hu2 : (ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (mk _ u) = (ring (2 * (2 * j) + 1 + 1)).neg ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ v) (mk _ v)) := DetChain.neg_unique (ring (2 * (2 * j) + 1 + 1)) _ _ hz
      show (ring (2 * (2 * j) + 1 + 1)).mul ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (ConicSum.iv (2 * j) (mk _ v))) ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (ConicSum.iv (2 * j) (mk _ v))) = _
      rw [show (ring (2 * (2 * j) + 1 + 1)).mul ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (ConicSum.iv (2 * j) (mk _ v))) ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (ConicSum.iv (2 * j) (mk _ v)))
          = (ring (2 * (2 * j) + 1 + 1)).mul ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (mk _ u)) ((ring (2 * (2 * j) + 1 + 1)).mul (ConicSum.iv (2 * j) (mk _ v)) (ConicSum.iv (2 * j) (mk _ v))) by lib_ring, hu2]
      rw [show (ring (2 * (2 * j) + 1 + 1)).mul ((ring (2 * (2 * j) + 1 + 1)).neg ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ v) (mk _ v))) ((ring (2 * (2 * j) + 1 + 1)).mul (ConicSum.iv (2 * j) (mk _ v)) (ConicSum.iv (2 * j) (mk _ v)))
          = (ring (2 * (2 * j) + 1 + 1)).neg ((ring (2 * (2 * j) + 1 + 1)).mul ((ring (2 * (2 * j) + 1 + 1)).mul (ConicSum.iv (2 * j) (mk _ v)) (mk _ v)) ((ring (2 * (2 * j) + 1 + 1)).mul (ConicSum.iv (2 * j) (mk _ v)) (mk _ v))) by lib_ring, hvi]
      lib_ring
  have hu : mk (2 * (2 * j) + 1 + 1) u = (ring (2 * (2 * j) + 1 + 1)).zero := by
    rw [hv, DetChain.mul_zero, DetChain.add_zero'] at hz
    cases nozd _ hpr _ _ hz with
    | inl e => exact e
    | inr e => exact e
  match md_zero_dv _ _ (congrArg Subtype.val hu), md_zero_dv _ _ (congrArg Subtype.val hv) with
  | ⟨u1, hu1⟩, ⟨v1, hv1⟩ =>
    have h1 : (2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1) * (u1 * u1 + v1 * v1)
        = (2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1) * 1 := by
      have e1 : (2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1) * (u1 * u1 + v1 * v1) = u * u + v * v := by
        rw [hu1, hv1]; lib_nat
      rw [e1, h, Nat.mul_one]
    have h2 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) h1
    cases u1 with
    | zero =>
      right
      have : v1 * v1 = 1 := by rw [← h2]; lib_nat
      have hv1' : v1 = 1 := by
        cases v1 with
        | zero => exact absurd this (fun e => Nat.noConfusion e)
        | succ v2 =>
          cases v2 with
          | zero => rfl
          | succ v3 => exact absurd this (fun e => by
              have : 4 ≤ (v3 + 1 + 1) * (v3 + 1 + 1) := Nat.mul_le_mul (Nat.le_add_left 2 v3) (Nat.le_add_left 2 v3)
              rw [e] at this; exact Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_add_left 2 2) this))
      rw [hu1, hv1, hv1']; exact ⟨by lib_nat, by lib_nat⟩
    | succ u2 =>
      left
      have hv0 : v1 = 0 := by
        cases v1 with
        | zero => rfl
        | succ v2 =>
          exfalso
          have : 2 ≤ (u2 + 1) * (u2 + 1) + (v2 + 1) * (v2 + 1) :=
            Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _)))
              (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _)))
          rw [h2] at this; exact Nat.not_succ_le_self 1 this
      have hu2 : u2 = 0 := by
        rw [hv0] at h2
        cases u2 with
        | zero => rfl
        | succ u3 =>
          exfalso
          have : 4 ≤ (u3 + 1 + 1) * (u3 + 1 + 1) := Nat.mul_le_mul (Nat.le_add_left 2 u3) (Nat.le_add_left 2 u3)
          rw [show (u3 + 1 + 1) * (u3 + 1 + 1) = (u3 + 1 + 1) * (u3 + 1 + 1) + 0 * 0 by lib_nat, h2] at this
          exact Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_add_left 2 2) this)
      rw [hu1, hv1, hu2, hv0]; exact ⟨by lib_nat, by lib_nat⟩

end Fp2Count

#print axioms Fp2Count.divmod_unique
#print axioms Fp2Count.key2_inj
#print axioms Fp2Count.hi2
#print axioms Fp2Count.inert_norm
