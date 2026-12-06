/-
  lang/CubicSuper2 — T43, cycle 91: base change of y² = x³ + 1 to ℚ(√−3) at every inert prime p ≡ 2 (mod 3).

  p = 2k + 3 with 3 | p + 1, 𝔽_{p²} = 𝔽_p[√n] for any non-residue n (Fq2Inst.ffq), q = p² ≡ 1 (mod 3).
    inert_norm3'    u² + 3w² = p² ⇒ u = p, w = 0                   (−3 is not a square mod p: Eisen.inert_neg3)
    cubic_super2    Σ_{z ∈ 𝔽_{p²}} χ(z³ + 1) = 2p,  #E(𝔽_{p²}) = (p + 1)²,  a_{(p)} = −2p
    base_change2    a_{(p)} = a_p² − 2p                              (a_p = 0: SexticFamily.psi_inert)
  Extends CubicSuper (p ≡ 11 mod 12, 𝔽_p[i]) to p ≡ 5 (mod 12) as well, so to every inert prime of ℚ(√−3) with p > 3.

  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.CubicSuper
import W1.lang.Fq2Inst
import W1.lang.BaseChange

namespace CubicSuper2

open FTAChain ZMod YMChain FiniteRecChain FinField FinConic FinMoment FinCubic

variable (k : Nat)

theorem inert_norm3' (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = (2 * k + 1 + 1 + 1)) (h3 : ¬ Dv (1 + 2) ((2 * k + 1) + 1)) (hj : 2 ≤ 2 * k + 1) (u w : Nat)
    (h : u * u + 3 * (w * w) = (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1)) : u = (2 * k + 1 + 1 + 1) ∧ w = 0 := by
  have hz : (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul (mk _ u) (mk _ u)) ((ring (2 * k + 1 + 1)).mul (Eisen.three (2 * k + 1)) ((ring (2 * k + 1 + 1)).mul (mk _ w) (mk _ w))) = (ring (2 * k + 1 + 1)).zero := by
    rw [show Eisen.three (2 * k + 1) = mk _ 3 from EisenNorm.three_mk _, TwoPower.mk_mul, TwoPower.mk_mul, TwoPower.mk_mul,
      PrimeOneModQ.mk_add, h]
    exact Subtype.ext (dv_md_zero _ _ ⟨(2 * k + 1 + 1 + 1), rfl⟩)
  have hw : mk ((2 * k + 1) + 1) w = (ring (2 * k + 1 + 1)).zero := by
    by_cases hw0 : mk ((2 * k + 1) + 1) w = (ring (2 * k + 1 + 1)).zero
    · exact hw0
    · exfalso
      apply h3
      let t := (ring (2 * k + 1 + 1)).mul (mk _ u) (ConicSum.iv k (mk _ w))
      have hwi := ConicSum.iv_mul_self k hpr _ hw0
      apply Eisen.inert_neg3 (2 * k + 1) hpr hj t
      have hu2 : (ring (2 * k + 1 + 1)).mul (mk _ u) (mk _ u) = (ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul (Eisen.three (2 * k + 1)) ((ring (2 * k + 1 + 1)).mul (mk _ w) (mk _ w))) := DetChain.neg_unique (ring (2 * k + 1 + 1)) _ _ hz
      show (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul (mk _ u) (ConicSum.iv k (mk _ w))) ((ring (2 * k + 1 + 1)).mul (mk _ u) (ConicSum.iv k (mk _ w))) = _
      rw [show (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul (mk _ u) (ConicSum.iv k (mk _ w))) ((ring (2 * k + 1 + 1)).mul (mk _ u) (ConicSum.iv k (mk _ w)))
          = (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul (mk _ u) (mk _ u)) ((ring (2 * k + 1 + 1)).mul (ConicSum.iv k (mk _ w)) (ConicSum.iv k (mk _ w))) by lib_ring, hu2]
      rw [show (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul (Eisen.three (2 * k + 1)) ((ring (2 * k + 1 + 1)).mul (mk _ w) (mk _ w)))) ((ring (2 * k + 1 + 1)).mul (ConicSum.iv k (mk _ w)) (ConicSum.iv k (mk _ w)))
          = (ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul (Eisen.three (2 * k + 1)) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul (ConicSum.iv k (mk _ w)) (mk _ w)) ((ring (2 * k + 1 + 1)).mul (ConicSum.iv k (mk _ w)) (mk _ w)))) by lib_ring, hwi]
      lib_ring
  have hu : mk ((2 * k + 1) + 1) u = (ring (2 * k + 1 + 1)).zero := by
    rw [hw, DetChain.mul_zero, DetChain.mul_zero, DetChain.add_zero'] at hz
    cases nozd _ hpr _ _ hz with
    | inl e => exact e
    | inr e => exact e
  match md_zero_dv _ _ (congrArg Subtype.val hu), md_zero_dv _ _ (congrArg Subtype.val hw) with
  | ⟨u1, hu1⟩, ⟨w1, hw1⟩ =>
    have h1 : (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) * (u1 * u1 + 3 * (w1 * w1)) = (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) * 1 := by
      have e1 : (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) * (u1 * u1 + 3 * (w1 * w1)) = u * u + 3 * (w * w) := by rw [hu1, hw1]; lib_nat
      rw [e1, h, Nat.mul_one]
    have h2 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) h1
    have hw0 : w1 = 0 := by
      cases w1 with
      | zero => rfl
      | succ w2 =>
        exfalso
        have : 3 ≤ u1 * u1 + 3 * ((w2 + 1) * (w2 + 1)) :=
          Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le w2)) (Nat.succ_le_succ (Nat.zero_le w2)))) (Nat.le_add_left _ _)
        rw [h2] at this; exact Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_succ 2) this)
    rw [hw0] at h2
    have hu1' : u1 = 1 := by
      cases u1 with
      | zero => exact absurd h2 (fun e => Nat.noConfusion e)
      | succ u2 =>
        cases u2 with
        | zero => rfl
        | succ u3 =>
          exfalso
          have : 4 ≤ (u3 + 1 + 1) * (u3 + 1 + 1) := Nat.mul_le_mul (Nat.le_add_left 2 u3) (Nat.le_add_left 2 u3)
          rw [show (u3 + 1 + 1) * (u3 + 1 + 1) = (u3 + 1 + 1) * (u3 + 1 + 1) + 3 * (0 * 0) by lib_nat, h2] at this
          exact Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_add_left 2 2) this)
    rw [hu1, hw1, hu1', hw0]; exact ⟨by lib_nat, by lib_nat⟩

theorem h_eq (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = (2 * k + 1 + 1 + 1)) (n : Zp (2 * k + 1 + 1))
    (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) : (Fq2Inst.ffq k hpr n hn).h = (2 * k + 1 + 1 + 1 + 1) * (k + 1) := rfl

theorem hN_form (c : Nat) (hc : 2 * k + 1 + 1 + 1 + 1 = 3 * c) :
    2 * ((2 * k + 1 + 1 + 1 + 1) * (k + 1)) = 3 * (2 * (c * (k + 1))) := by rw [hc]; lib_nat

theorem k_pos (c : Nat) (hc : 2 * k + 1 + 1 + 1 + 1 = 3 * c) : 2 ≤ 2 * k + 1 := by
  cases k with
  | zero =>
    exfalso
    have e : (4 : Int) = 3 * Int.ofNat c := congrArg Int.ofNat hc
    apply CubicSuper.three_ne_one (Int.ofNat c + -1)
    calc 3 * (Int.ofNat c + -1) = 3 * Int.ofNat c + -3 := by lib_int
      _ = 1 := by rw [← e]; rfl
  | succ k' => exact Nat.succ_le_succ (Nat.le_add_left 1 _)

/-- **Base change of y² = x³ + 1 at every inert prime p ≡ 2 (mod 3)**: over 𝔽_{p²}, Σ_z χ(z³ + 1) = 2p. -/
theorem cubic_super2 (c : Nat) (hc : 2 * k + 1 + 1 + 1 + 1 = 3 * c) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = (2 * k + 1 + 1 + 1))
    (n : Zp (2 * k + 1 + 1)) (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) :
    psi (Fq2Inst.ffq k hpr n hn) (Fq2Inst.ffq k hpr n hn).K.one = Int.ofNat (2 * (2 * k + 1 + 1 + 1)) := by
  have hc' : (2 * k + 1 + 1) + 2 = 3 * c := hc
  have h3 : ¬ Dv (1 + 2) ((2 * k + 1) + 1) := fun ⟨q, hq⟩ => CubicSuper.not_dv3 _ _ q hc' hq
  have hj := k_pos k c hc
  have hN : 2 * (Fq2Inst.ffq k hpr n hn).h = 3 * (2 * (c * (k + 1))) := by rw [h_eq]; exact hN_form k c hc
  match FinCubicExact.fin_cubic_trace (Fq2Inst.ffq k hpr n hn) _ hN, FinCubicTrace.psi_one_mod3_ff (Fq2Inst.ffq k hpr n hn) _ hN with
  | ⟨u, w, huw, hs⟩, ⟨T, hT⟩ =>
    have huw' : u * u + 3 * (w * w) = (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) := by
      rw [h_eq] at huw; exact huw.trans (CubicSuper.sq_id k)
    match inert_norm3' k hpr h3 hj u w huw' with
    | ⟨hu, _⟩ =>
      rw [hu] at hs
      cases hs with
      | inl e => exact e
      | inr e => exact absurd (e.symm.trans hT) (fun h => CubicSuper.sign3 _ _ hc' T h)

theorem e_form (c : Nat) (hc : 2 * k + 1 + 1 + 1 + 1 = 3 * c) : ∃ e, 3 * e = 2 * (2 * k + 1 + 1) + 1 := by
  cases c with
  | zero => exact absurd hc (fun h => Nat.noConfusion h)
  | succ c' =>
    have h' : 2 * k + 1 + 1 + 1 + 1 = 3 * c' + 1 + 1 + 1 := by rw [hc]; lib_nat
    have h1 : 2 * k + 1 = 3 * c' := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h'))
    refine ⟨2 * c' + 1, ?_⟩
    rw [show 2 * (2 * k + 1 + 1) + 1 = 2 * (2 * k + 1) + 3 by lib_nat, h1]; lib_nat

/-- **a_{(p)} = a_p² − 2p at every inert prime of ℚ(√−3)**, p > 3. -/
theorem base_change2 (c : Nat) (hc : 2 * k + 1 + 1 + 1 + 1 = 3 * c) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = (2 * k + 1 + 1 + 1))
    (n : Zp (2 * k + 1 + 1)) (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) :
    -psi (Fq2Inst.ffq k hpr n hn) (Fq2Inst.ffq k hpr n hn).K.one = (-CubicJacob.psi k (ring (2 * k + 1 + 1)).one) * (-CubicJacob.psi k (ring (2 * k + 1 + 1)).one) + -2 * Int.ofNat (2 * k + 1 + 1 + 1) := by
  match e_form k c hc with
  | ⟨e, he⟩ =>
  rw [cubic_super2 k c hc hpr n hn, SexticFamily.psi_inert k hpr e he]
  show -(2 * Int.ofNat (2 * k + 1 + 1 + 1)) = _
  lib_int

end CubicSuper2

#print axioms CubicSuper2.inert_norm3'
#print axioms CubicSuper2.h_eq
#print axioms CubicSuper2.hN_form
#print axioms CubicSuper2.k_pos
#print axioms CubicSuper2.cubic_super2
#print axioms CubicSuper2.e_form
#print axioms CubicSuper2.base_change2
