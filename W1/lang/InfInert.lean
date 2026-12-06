/-
  lang/InfInert — T43, cycle 125: infinitely many primes inert in ℚ(i) (p ≡ 3 mod 4).

    has3        every N ≡ 3 (mod 4) has a prime factor ≡ 3 (mod 4)       (a product of primes ≡ 1 (mod 4) is ≡ 1)
    inf_inert   ∀ B, ∃ prime p = 4k + 3 > B                               (a factor of 4·B! − 1)
  With InfSplit both Frobenius classes of Gal(ℚ(i)/ℚ) contain infinitely many primes: the Chebotarev section of the
  reciprocity shell exists for ℚ(i)/ℚ, and the GL1 reciprocity of ℚ(i) is a bijection on characters mod 4.

  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import W1.lang.InfCyclo

namespace InfInert

open FTAChain ZMod LibInt InfSplit

theorem mod4_cases (n : Nat) : (∃ a, n = 4 * a) ∨ (∃ a, n = 4 * a + 1) ∨ (∃ a, n = 4 * a + 2) ∨ (∃ a, n = 4 * a + 3) := by
  cases EveryPrime.nat_even_odd n with
  | inl h => match h with
    | ⟨c, hc⟩ => cases EveryPrime.nat_even_odd c with
      | inl h' => match h' with | ⟨a, ha⟩ => exact Or.inl ⟨a, by rw [hc, ha]; lib_nat⟩
      | inr h' => match h' with | ⟨a, ha⟩ => exact Or.inr (Or.inr (Or.inl ⟨a, by rw [hc, ha]; lib_nat⟩))
  | inr h => match h with
    | ⟨c, hc⟩ => cases EveryPrime.nat_even_odd c with
      | inl h' => match h' with | ⟨a, ha⟩ => exact Or.inr (Or.inl ⟨a, by rw [hc, ha]; lib_nat⟩)
      | inr h' => match h' with | ⟨a, ha⟩ => exact Or.inr (Or.inr (Or.inr ⟨a, by rw [hc, ha]; lib_nat⟩))

/-- 4x + r = 4y + s with r, s < 4 forces r = s; used through Int: 4X = s − r with |s − r| ≤ 3. -/
theorem four_ne (X : Int) (r : Int) (h : 4 * X = r) (h1 : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = -1 ∨ r = -2 ∨ r = -3) : False := by
  have two : ∀ Y : Int, 2 * Y ≠ 1 := fun Y e => GaussInt.two_ne_one Y e
  rcases h1 with e | e | e | e | e | e <;> rw [e] at h
  · exact two (2 * X) (by rw [← h]; lib_int)
  · exact GaussInt.int_odd_ne_even 0 X (FinPrimary.two_cancel _ _ (by rw [show 2 * (2 * X) = 4 * X by lib_int, h]; lib_int)) |> fun x => x
  · exact GaussInt.int_odd_ne_even (2 * X - 2) 0 (by rw [show 2 * (2 * X - 2) + 1 = 4 * X - 3 by lib_int, h]; lib_int)
  · exact GaussInt.int_odd_ne_even (-2 * X - 1) 0 (by rw [show 2 * (-2 * X - 1) + 1 = -(4 * X) - 1 by lib_int, h]; lib_int)
  · exact GaussInt.int_odd_ne_even X 0 (FinPrimary.two_cancel _ _ (by rw [show 2 * (2 * X + 1) = 4 * X + 2 by lib_int, h]; lib_int))
  · exact two (2 * X + 2) (by rw [show 2 * (2 * X + 2) = 4 * X + 4 by lib_int, h]; lib_int)

theorem even_prime (q b : Nat) (hq : ∀ d, Dv d q → d = 1 ∨ d = q) (he : q = 2 * b) : q = 2 := by
  cases hq 2 ⟨b, by rw [he]; lib_nat⟩ with
  | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
  | inr e => exact e.symm

theorem odd_ne_2dv (a r : Nat) (h : 4 * a + 3 = r * 2) : False :=
  odd_not_dv2 (2 * a + 1) r (by rw [← h]; lib_nat)

/-- **Every N ≡ 3 (mod 4) has a prime factor ≡ 3 (mod 4).** -/
theorem has3 : ∀ F N, N ≤ F → (∃ a, N = 4 * a + 3) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ k, q = 4 * k + 3) ∧ Dv q N
  | 0, N, hN, ⟨a, ha⟩ => absurd (ha ▸ hN) (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | F + 1, N, hN, ⟨a, ha⟩ => by
    match lp_exists (4 * a + 1) with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl
    cases mod4_cases (l + 1 + 1) with
    | inl h =>
      exfalso
      match h with
      | ⟨b, hb⟩ =>
        have h2 := even_prime _ (2 * b) hq (by rw [hb]; lib_nat)
        rw [h2, ha] at hlN
        match hlN with | ⟨r, hr⟩ => exact odd_ne_2dv a r hr
    | inr h =>
      cases h with
      | inr h =>
        cases h with
        | inl h =>
          exfalso
          match h with
          | ⟨b, hb⟩ =>
            have h2 := even_prime _ (2 * b + 1) hq (by rw [hb]; lib_nat)
            rw [h2, ha] at hlN
            match hlN with | ⟨r, hr⟩ => exact odd_ne_2dv a r hr
        | inr h => exact ⟨l + 1 + 1, hq, h, hlN⟩
      | inl h =>
        match h, hlN with
        | ⟨b, hb⟩, ⟨N', hN'⟩ =>
          have hN'3 : ∃ c, N' = 4 * c + 3 := by
            have key : ∀ c r : Nat, N' = 4 * c + r → 4 * (Int.ofNat a - 4 * Int.ofNat b * Int.ofNat c - Int.ofNat c - Int.ofNat r * Int.ofNat b) = Int.ofNat r - 3 := by
              intro c r hc
              have e : Int.ofNat (4 * a + 3) = Int.ofNat ((4 * c + r) * (4 * b + 1)) := by
                rw [← ha, hN', hc, hb]
              have e' : 4 * Int.ofNat a + 3 = (4 * Int.ofNat c + Int.ofNat r) * (4 * Int.ofNat b + 1) := e
              calc 4 * (Int.ofNat a - 4 * Int.ofNat b * Int.ofNat c - Int.ofNat c - Int.ofNat r * Int.ofNat b)
                  = (4 * Int.ofNat a + 3) - 16 * Int.ofNat b * Int.ofNat c - 4 * Int.ofNat c - 4 * Int.ofNat r * Int.ofNat b - 3 := by lib_int
                _ = Int.ofNat r - 3 := by rw [e']; lib_int
            rcases mod4_cases N' with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
            · exact absurd (key c 0 (by rw [hc]; rfl)) (fun h => four_ne _ _ h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
            · exact absurd (key c 1 hc) (fun h => four_ne _ _ h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
            · exact absurd (key c 2 hc) (fun h => four_ne _ _ h (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            · exact ⟨c, hc⟩
          match hN'3 with
          | ⟨c, hc⟩ =>
          have hlt : N' ≤ F := by
            have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
            have h1 : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
            exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1 N') (by rw [← e]; exact hN))
          match has3 F N' hlt ⟨c, hc⟩ with
          | ⟨q, hq', hq3, hqN⟩ => exact ⟨q, hq', hq3, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩

/-- **Infinitely many primes p ≡ 3 (mod 4).** -/
theorem inf_inert (B : Nat) : ∃ k, (∀ d, Dv d (2 * (2 * k) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k) + 1 + 1 + 1)
    ∧ B < 2 * (2 * k) + 1 + 1 + 1 := by
  match fac_pos B with
  | ⟨f, hf⟩ =>
  match has3 (4 * f + 3) (4 * f + 3) (Nat.le_refl _) ⟨f, rfl⟩ with
  | ⟨q, hq, ⟨k, hk⟩, hqN⟩ =>
    refine ⟨k, by rw [show 2 * (2 * k) + 1 + 1 + 1 = 4 * k + 3 by lib_nat, ← hk]; exact hq, ?_⟩
    rw [show 2 * (2 * k) + 1 + 1 + 1 = 4 * k + 3 by lib_nat, ← hk]
    cases Nat.lt_or_ge B q with
    | inl h => exact h
    | inr h =>
      exfalso
      have hq2 : q = (4 * k + 2) + 1 := hk
      match dv_fac B q (by rw [hk]; exact Nat.le_add_left 1 _) h with
      | ⟨r, hr⟩ =>
        have h4 : Dv q (4 * f + 3 + 1) := ⟨4 * r, by rw [show 4 * f + 3 + 1 = 4 * (f + 1) by lib_nat, ← hf, hr]; lib_nat⟩
        rw [hq2] at hqN h4
        have := dv_sub (4 * k + 2) _ 1 hqN h4
        exact dv_one_absurd (4 * k + 1) this

end InfInert

#print axioms InfInert.mod4_cases
#print axioms InfInert.four_ne
#print axioms InfInert.even_prime
#print axioms InfInert.odd_ne_2dv
#print axioms InfInert.has3
#print axioms InfInert.inf_inert
