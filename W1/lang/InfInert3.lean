/-
  lang/InfInert3 — T43, cycle 126: infinitely many primes inert in ℚ(√−3) (p ≡ 2 mod 3).

    has2        every N ≡ 2 (mod 3) has a prime factor ≡ 2 (mod 3)
    inf_inert3  ∀ B, ∃ prime p = 3k + 2 > B                                 (a factor of 3·B! − 1)
  With InfCyclo (ℓ = 3) both Frobenius classes of Gal(ℚ(√−3)/ℚ) contain infinitely many primes.

  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import W1.lang.InfInert
import W1.lang.EveryPrime3

namespace InfInert3

open FTAChain ZMod LibInt InfSplit

theorem three_ne (X r : Int) (h : 3 * X = r) (h1 : r = 1 ∨ r = 2 ∨ r = -1 ∨ r = -2) : False := by
  rcases h1 with e | e | e | e <;> rw [e] at h
  · exact CubicSuper.three_ne_one X h
  · exact CubicSuper.three_ne_one (1 - X) (by rw [show 3 * (1 - X) = 3 - 3 * X by lib_int, h]; lib_int)
  · exact CubicSuper.three_ne_one (-X) (by rw [show 3 * -X = -(3 * X) by lib_int, h]; lib_int)
  · exact CubicSuper.three_ne_one (X + 1) (by rw [show 3 * (X + 1) = 3 * X + 3 by lib_int, h]; lib_int)

/-- **Every N ≡ 2 (mod 3) has a prime factor ≡ 2 (mod 3).** -/
theorem has2 : ∀ F N, N ≤ F → (∃ a, N = 3 * a + 2) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ k, q = 3 * k + 2) ∧ Dv q N
  | 0, N, hN, ⟨a, ha⟩ => absurd (ha ▸ hN) (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | F + 1, N, hN, ⟨a, ha⟩ => by
    match lp_exists (3 * a) with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl
    rcases EveryPrime3.nat_mod3 (l + 1 + 1) with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩
    · -- q = 3b: q = 3, but 3 ∤ 3a + 2
      exfalso
      have h3 : l + 1 + 1 = 3 := by
        cases hq 3 ⟨b, by rw [hb]; lib_nat⟩ with
        | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
        | inr e => exact e.symm
      rw [h3, ha] at hlN
      match hlN with
      | ⟨r, hr⟩ =>
        exact CubicSuper.three_ne_one (Int.ofNat a + 1 - Int.ofNat r) (by
          have e : Int.ofNat (3 * a + 2) = Int.ofNat (r * 3) := congrArg Int.ofNat hr
          have e' : 3 * Int.ofNat a + 2 = Int.ofNat r * 3 := e
          calc 3 * (Int.ofNat a + 1 - Int.ofNat r) = (3 * Int.ofNat a + 2) - Int.ofNat r * 3 + 1 := by lib_int
            _ = 1 := by rw [e']; lib_int)
    · match hlN with
      | ⟨N', hN'⟩ =>
        have hN'2 : ∃ c, N' = 3 * c + 2 := by
          have key : ∀ c r : Nat, N' = 3 * c + r → 3 * (Int.ofNat a - 3 * Int.ofNat b * Int.ofNat c - Int.ofNat c - Int.ofNat r * Int.ofNat b) = Int.ofNat r - 2 := by
            intro c r hc
            have e : Int.ofNat (3 * a + 2) = Int.ofNat ((3 * c + r) * (3 * b + 1)) := by rw [← ha, hN', hc, hb]
            have e' : 3 * Int.ofNat a + 2 = (3 * Int.ofNat c + Int.ofNat r) * (3 * Int.ofNat b + 1) := e
            calc 3 * (Int.ofNat a - 3 * Int.ofNat b * Int.ofNat c - Int.ofNat c - Int.ofNat r * Int.ofNat b)
                = (3 * Int.ofNat a + 2) - 9 * Int.ofNat b * Int.ofNat c - 3 * Int.ofNat c - 3 * Int.ofNat r * Int.ofNat b - 2 := by lib_int
              _ = Int.ofNat r - 2 := by rw [e']; lib_int
          rcases EveryPrime3.nat_mod3 N' with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
          · exact absurd (key c 0 (by rw [hc]; rfl)) (fun h => three_ne _ _ h (Or.inr (Or.inr (Or.inr rfl))))
          · exact absurd (key c 1 hc) (fun h => three_ne _ _ h (Or.inr (Or.inr (Or.inl rfl))))
          · exact ⟨c, hc⟩
        match hN'2 with
        | ⟨c, hc⟩ =>
        have hlt : N' ≤ F := by
          have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
          have h1 : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1 N') (by rw [← e]; exact hN))
        match has2 F N' hlt ⟨c, hc⟩ with
        | ⟨q, hq', hq2, hqN⟩ => exact ⟨q, hq', hq2, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩
    · exact ⟨l + 1 + 1, hq, ⟨b, hb⟩, hlN⟩

/-- **Infinitely many primes p ≡ 2 (mod 3).** -/
theorem inf_inert3 (B : Nat) : ∃ k, (∀ d, Dv d (3 * k + 2) → d = 1 ∨ d = 3 * k + 2) ∧ B < 3 * k + 2 := by
  match fac_pos B with
  | ⟨f, hf⟩ =>
  match has2 (3 * f + 2) (3 * f + 2) (Nat.le_refl _) ⟨f, rfl⟩ with
  | ⟨q, hq, ⟨k, hk⟩, hqN⟩ =>
    refine ⟨k, by rw [← hk]; exact hq, ?_⟩
    rw [← hk]
    cases Nat.lt_or_ge B q with
    | inl h => exact h
    | inr h =>
      exfalso
      cases k with
      | zero =>
        -- q = 2 ≤ B: 2 | B!, and 2 | 3·B! − 1 = 3f + 2 means 2 | 3f, fine; use q ∤ 1 directly
        match dv_fac B q (by rw [hk]; exact Nat.le_add_left 1 _) h with
        | ⟨r, hr⟩ =>
          have h3 : Dv q (3 * f + 2 + 1) := ⟨3 * r, by rw [show 3 * f + 2 + 1 = 3 * (f + 1) by lib_nat, ← hf, hr]; lib_nat⟩
          have hq2 : q = 1 + 1 := hk
          rw [hq2] at hqN h3
          exact dv_one_absurd 0 (dv_sub 1 _ 1 hqN h3)
      | succ k' =>
        match dv_fac B q (by rw [hk]; exact Nat.le_add_left 1 _) h with
        | ⟨r, hr⟩ =>
          have h3 : Dv q (3 * f + 2 + 1) := ⟨3 * r, by rw [show 3 * f + 2 + 1 = 3 * (f + 1) by lib_nat, ← hf, hr]; lib_nat⟩
          have hq2 : q = (3 * k' + 3 + 1) + 1 := by rw [hk]; lib_nat
          rw [hq2] at hqN h3
          exact dv_one_absurd (3 * k' + 3) (dv_sub (3 * k' + 3 + 1) _ 1 hqN h3)

end InfInert3

#print axioms InfInert3.three_ne
#print axioms InfInert3.has2
#print axioms InfInert3.inf_inert3
