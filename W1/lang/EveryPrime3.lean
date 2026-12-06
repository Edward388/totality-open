/-
  lang/EveryPrime3 — T43, cycle 107: a(𝔽_{p²}) = a_p² − 2p for y² = x³ + 1 at every prime p > 3.

  One model 𝔽_{p²} = 𝔽_p[√n] for p = 2k + 3, k ≥ 1:
    nat_mod3        k = 3t, 3t + 1 or 3t + 2
    every_prime3    −ψ_{𝔽_{p²}}(1) = ψ_{𝔽_p}(1)² − 2p
  (k = 3t: p = 3(2t + 1) is not prime for t ≥ 1; k = 3t + 1: p ≡ 2 (mod 3), CubicSuper2; k = 3t + 2: p ≡ 1 (mod 3),
  HasseDavenport3.)

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.HasseDavenport3
import W1.lang.EveryPrime

namespace EveryPrime3

open FTAChain ZMod YMChain FiniteRecChain

theorem nat_mod3 : ∀ k : Nat, (∃ t, k = 3 * t) ∨ (∃ t, k = 3 * t + 1) ∨ (∃ t, k = 3 * t + 2)
  | 0 => Or.inl ⟨0, rfl⟩
  | k + 1 => by
    cases nat_mod3 k with
    | inl h => match h with | ⟨t, ht⟩ => exact Or.inr (Or.inl ⟨t, by rw [ht]⟩)
    | inr h =>
      cases h with
      | inl h => match h with | ⟨t, ht⟩ => exact Or.inr (Or.inr ⟨t, by rw [ht]⟩)
      | inr h => match h with | ⟨t, ht⟩ => exact Or.inl ⟨t + 1, by rw [ht]; lib_nat⟩

/-- **a(𝔽_{p²}) = a_p² − 2p for y² = x³ + 1 at every prime p > 3.** -/
theorem every_prime3 (k : Nat) (hk : 1 ≤ k) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = (2 * k + 1 + 1 + 1)) (n : Zp (2 * k + 1 + 1))
    (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) :
    -FinCubic.psi (Fq2Inst.ffq k hpr n hn) (Fq2Inst.ffq k hpr n hn).K.one = (-CubicJacob.psi k (ring (2 * k + 1 + 1)).one) * (-CubicJacob.psi k (ring (2 * k + 1 + 1)).one) + -2 * Int.ofNat (2 * k + 1 + 1 + 1) := by
  cases nat_mod3 k with
  | inl h =>
    exfalso
    match h with
    | ⟨t, ht⟩ =>
      cases hpr 3 ⟨2 * t + 1, by rw [ht]; lib_nat⟩ with
      | inl e => exact Nat.noConfusion (Nat.succ.inj (show (2 : Nat) + 1 = 0 + 1 from e))
      | inr e =>
        have e' : 2 * k = 0 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj e.symm))
        cases k with
        | zero => exact Nat.not_succ_le_zero 0 hk
        | succ k' => exact Nat.noConfusion (show 2 * k' + 1 + 1 = 0 from e')
  | inr h =>
    cases h with
    | inl h =>
      match h with
      | ⟨t, ht⟩ =>
        subst ht
        exact CubicSuper2.base_change2 (3 * t + 1) (2 * t + 2) (by lib_nat) hpr n hn
    | inr h =>
      match h with
      | ⟨t, ht⟩ => subst ht; exact HasseDavenport3.hasse_davenport_split3 t hpr n hn

end EveryPrime3

#print axioms EveryPrime3.nat_mod3
#print axioms EveryPrime3.every_prime3
