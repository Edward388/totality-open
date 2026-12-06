/-
  lang/CubicSuper — T43, cycle 84: base change of y² = x³ + 1 to ℚ(√−3) at inert primes p ≡ 11 (mod 12).

  p = 12i + 11 = 4j + 3 (j = 3i + 2), 𝔽_{p²} = 𝔽_p[i] (Fp2Inst.ff2), q = p² ≡ 1 (mod 3).
    inert_norm3     u² + 3w² = p² ⇒ u = p, w = 0            (−3 is not a square mod p: Eisen.inert_neg3)
    cubic_super     Σ_{z ∈ 𝔽_{p²}} χ(z³ + 1) = 2p,  i.e. #E(𝔽_{p²}) = (p + 1)²
  With FinCubicExact (ψ(1) = ±2u, u² + 3w² = p²) and ψ(1) ≡ 1 (mod 3) (FinCubicTrace) — the base change of the CM form of
  y² = x³ + 1 to ℚ(√−3) has a_{(p)} = −2p at these inert primes.

  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.FinCubicExact
import W1.lang.Fp2Count
import W1.lang.Eisen

namespace CubicSuper

open FTAChain ZMod YMChain FiniteRecChain FinField FinConic FinMoment FinCubic

variable (j : Nat)

theorem inert_norm3 (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j) + 1 + 1 + 1)) (h3 : ¬ Dv (1 + 2) ((2 * (2 * j) + 1) + 1)) (hj : 2 ≤ 2 * (2 * j) + 1) (u w : Nat)
    (h : u * u + 3 * (w * w) = (2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) : u = (2 * (2 * j) + 1 + 1 + 1) ∧ w = 0 := by
  have hz : (ring (2 * (2 * j) + 1 + 1)).add ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (mk _ u)) ((ring (2 * (2 * j) + 1 + 1)).mul (Eisen.three (2 * (2 * j) + 1)) ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ w) (mk _ w))) = (ring (2 * (2 * j) + 1 + 1)).zero := by
    rw [show Eisen.three (2 * (2 * j) + 1) = mk _ 3 from EisenNorm.three_mk _, TwoPower.mk_mul, TwoPower.mk_mul, TwoPower.mk_mul,
      PrimeOneModQ.mk_add, h]
    exact Subtype.ext (dv_md_zero _ _ ⟨(2 * (2 * j) + 1 + 1 + 1), rfl⟩)
  have hw : mk ((2 * (2 * j) + 1) + 1) w = (ring (2 * (2 * j) + 1 + 1)).zero := by
    by_cases hw0 : mk ((2 * (2 * j) + 1) + 1) w = (ring (2 * (2 * j) + 1 + 1)).zero
    · exact hw0
    · exfalso
      apply h3
      let t := (ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (ConicSum.iv (2 * j) (mk _ w))
      have hwi := ConicSum.iv_mul_self (2 * j) hpr _ hw0
      apply Eisen.inert_neg3 (2 * (2 * j) + 1) hpr hj t
      have hu2 : (ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (mk _ u) = (ring (2 * (2 * j) + 1 + 1)).neg ((ring (2 * (2 * j) + 1 + 1)).mul (Eisen.three (2 * (2 * j) + 1)) ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ w) (mk _ w))) := DetChain.neg_unique (ring (2 * (2 * j) + 1 + 1)) _ _ hz
      show (ring (2 * (2 * j) + 1 + 1)).mul ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (ConicSum.iv (2 * j) (mk _ w))) ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (ConicSum.iv (2 * j) (mk _ w))) = _
      rw [show (ring (2 * (2 * j) + 1 + 1)).mul ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (ConicSum.iv (2 * j) (mk _ w))) ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (ConicSum.iv (2 * j) (mk _ w)))
          = (ring (2 * (2 * j) + 1 + 1)).mul ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ u) (mk _ u)) ((ring (2 * (2 * j) + 1 + 1)).mul (ConicSum.iv (2 * j) (mk _ w)) (ConicSum.iv (2 * j) (mk _ w))) by lib_ring, hu2]
      rw [show (ring (2 * (2 * j) + 1 + 1)).mul ((ring (2 * (2 * j) + 1 + 1)).neg ((ring (2 * (2 * j) + 1 + 1)).mul (Eisen.three (2 * (2 * j) + 1)) ((ring (2 * (2 * j) + 1 + 1)).mul (mk _ w) (mk _ w)))) ((ring (2 * (2 * j) + 1 + 1)).mul (ConicSum.iv (2 * j) (mk _ w)) (ConicSum.iv (2 * j) (mk _ w)))
          = (ring (2 * (2 * j) + 1 + 1)).neg ((ring (2 * (2 * j) + 1 + 1)).mul (Eisen.three (2 * (2 * j) + 1)) ((ring (2 * (2 * j) + 1 + 1)).mul ((ring (2 * (2 * j) + 1 + 1)).mul (ConicSum.iv (2 * j) (mk _ w)) (mk _ w)) ((ring (2 * (2 * j) + 1 + 1)).mul (ConicSum.iv (2 * j) (mk _ w)) (mk _ w)))) by lib_ring, hwi]
      lib_ring
  have hu : mk ((2 * (2 * j) + 1) + 1) u = (ring (2 * (2 * j) + 1 + 1)).zero := by
    rw [hw, DetChain.mul_zero, DetChain.mul_zero, DetChain.add_zero'] at hz
    cases nozd _ hpr _ _ hz with
    | inl e => exact e
    | inr e => exact e
  match md_zero_dv _ _ (congrArg Subtype.val hu), md_zero_dv _ _ (congrArg Subtype.val hw) with
  | ⟨u1, hu1⟩, ⟨w1, hw1⟩ =>
    have h1 : (2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1) * (u1 * u1 + 3 * (w1 * w1)) = (2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1) * 1 := by
      have e1 : (2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1) * (u1 * u1 + 3 * (w1 * w1)) = u * u + 3 * (w * w) := by rw [hu1, hw1]; lib_nat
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

theorem three_ne_one : ∀ X : Int, 3 * X ≠ 1
  | Int.ofNat 0 => fun e => Int.noConfusion e (fun h => Nat.noConfusion h)
  | Int.ofNat (n + 1) => fun e => by
    have h : 3 * n + 2 + 1 = 0 + 1 := by
      have := Int.ofNat.inj e
      rw [show 3 * n + 2 + 1 = 3 * (n + 1) by lib_nat]; exact this
    exact Nat.noConfusion (Nat.succ.inj h)
  | Int.negSucc n => fun e => Int.noConfusion e

theorem h_eq (k : Nat) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1)
    (hn : Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) :
    (Fp2Inst.ff2 k hpr hn).h = (2 * k + 1 + 1 + 1 + 1) * (k + 1) := rfl

theorem sq_id (k : Nat) : 2 * ((2 * k + 1 + 1 + 1 + 1) * (k + 1)) + 1 = (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) := by lib_nat

theorem not_dv3 (a c q : Nat) (hc : a + 2 = 3 * c) (hq : a = q * (1 + 2)) : False := by
  have e1 : Int.ofNat a + 2 = 3 * Int.ofNat c := congrArg Int.ofNat hc
  have e2 : Int.ofNat a = Int.ofNat q * 3 := congrArg Int.ofNat hq
  apply three_ne_one (Int.ofNat q + -1 * Int.ofNat c + 1)
  calc 3 * (Int.ofNat q + -1 * Int.ofNat c + 1) = Int.ofNat q * 3 + -1 * (3 * Int.ofNat c) + 3 := by lib_int
    _ = 1 := by rw [← e1, ← e2]; lib_int

theorem sign3 (a c : Nat) (hc : a + 2 = 3 * c) (T : Int) (e : -Int.ofNat (2 * (a + 1)) = 1 + 3 * T) : False := by
  have e1 : Int.ofNat a + 2 = 3 * Int.ofNat c := congrArg Int.ofNat hc
  have e3 : Int.ofNat (2 * (a + 1)) = 2 * (Int.ofNat a + 1) := rfl
  rw [e3] at e
  apply three_ne_one (T + 2 * Int.ofNat c)
  calc 3 * (T + 2 * Int.ofNat c) = (1 + 3 * T) + 2 * (3 * Int.ofNat c) + -1 := by lib_int
    _ = 1 := by rw [← e, ← e1]; lib_int

/-- **Base change of y² = x³ + 1 to ℚ(√−3) at p = 12i + 11**: over 𝔽_{p²}, Σ_z χ(z³ + 1) = 2p. -/
theorem cubic_super (i : Nat) (hpr : ∀ d, Dv d (2 * (2 * (3 * i + 2)) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * (3 * i + 2)) + 1 + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (2 * (3 * i + 2)) + 1 + 1)) ((ring (2 * (2 * (3 * i + 2)) + 1 + 1)).neg (ring (2 * (2 * (3 * i + 2)) + 1 + 1)).one) (2 * (3 * i + 2) + 1) = (ring (2 * (2 * (3 * i + 2)) + 1 + 1)).neg (ring (2 * (2 * (3 * i + 2)) + 1 + 1)).one) :
    psi (Fp2Inst.ff2 (2 * (3 * i + 2)) hpr hn) (Fp2Inst.ff2 (2 * (3 * i + 2)) hpr hn).K.one = Int.ofNat (2 * (2 * (2 * (3 * i + 2)) + 1 + 1 + 1)) := by
  have hc : (2 * (2 * (3 * i + 2)) + 1) + 1 + 2 = 3 * (4 * i + 4) := by lib_nat
  have h3 : ¬ Dv (1 + 2) ((2 * (2 * (3 * i + 2)) + 1) + 1) := fun ⟨q, hq⟩ => not_dv3 _ _ q hc hq
  have hj : 2 ≤ (2 * (2 * (3 * i + 2)) + 1) := Nat.succ_le_succ (Nat.le_add_left 1 _)
  have hN : 2 * (Fp2Inst.ff2 (2 * (3 * i + 2)) hpr hn).h = 3 * (2 * ((4 * i + 4) * (2 * (3 * i + 2) + 1))) := by
    rw [h_eq]; lib_nat
  match FinCubicExact.fin_cubic_trace (Fp2Inst.ff2 (2 * (3 * i + 2)) hpr hn) _ hN, FinCubicTrace.psi_one_mod3_ff (Fp2Inst.ff2 (2 * (3 * i + 2)) hpr hn) _ hN with
  | ⟨u, w, huw, hs⟩, ⟨T, hT⟩ =>
    have huw' : u * u + 3 * (w * w) = (2 * (2 * (3 * i + 2)) + 1 + 1 + 1) * (2 * (2 * (3 * i + 2)) + 1 + 1 + 1) := by
      rw [h_eq] at huw; exact huw.trans (sq_id (2 * (3 * i + 2)))
    match inert_norm3 (3 * i + 2) hpr h3 hj u w huw' with
    | ⟨hu, _⟩ =>
      rw [hu] at hs
      cases hs with
      | inl e => exact e
      | inr e =>
        exact absurd (e.symm.trans hT) (fun h => sign3 _ _ hc T h)

end CubicSuper

#print axioms CubicSuper.inert_norm3
#print axioms CubicSuper.three_ne_one
#print axioms CubicSuper.h_eq
#print axioms CubicSuper.sq_id
#print axioms CubicSuper.not_dv3
#print axioms CubicSuper.sign3
#print axioms CubicSuper.cubic_super
