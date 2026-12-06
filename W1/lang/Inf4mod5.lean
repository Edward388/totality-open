/-
  lang/Inf4mod5 — T43, cycle 199: infinitely many primes p ≡ 4 (mod 5).

  N₀ = 20(F + 1)² − 1 ≡ 4 (mod 5), odd, prime to 5. For every prime factor q of N₀, (10(F + 1))² = 5N₀ + 5 ≡ 5, so 5 is a
  square mod q and q ≡ ±1 (mod 5) (Gauss5, the Gauss sum in 𝔽_q[ζ₅]). A product of primes ≡ 1 is ≡ 1, so some factor is ≡ 4;
  with F + 1 = B! the factor exceeds B.
    uniq_rem5, mod5n, cofactor5, castZ5, allowed5, has4, inf_4mod5
  The class −1 mod 5 (split in ℚ(√5), not completely split in ℚ(ζ₅)): with InfCyclo (1 mod 5) both split classes occur.

  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import W1.lang.Gauss5
import W1.lang.Inf7mod8

namespace Inf4mod5

open FTAChain ZMod LibInt InfSplit
open LibRing (castZ castN)

theorem uniq_rem5 (x y r c : Nat) (hr : r < 5) (hc : c < 5) (h : x * 5 + r = y * 5 + c) : r = c := by
  have big : ∀ x y r c : Nat, r < 5 → x < y → x * 5 + r = y * 5 + c → False := fun x y r c hr hxy h => by
    have h1 : x * 5 + r < (x + 1) * 5 := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
    have h2 : (x + 1) * 5 ≤ y * 5 := Nat.mul_le_mul_right 5 hxy
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h ▸ h1) (Nat.le_trans h2 (Nat.le_add_right _ _)))
  cases Nat.lt_or_ge x y with
  | inl hxy => exact absurd h (fun h' => big x y r c hr hxy h')
  | inr hxy =>
    cases Nat.lt_or_ge y x with
    | inl hyx => exact absurd h.symm (fun h' => big y x c r hc hyx h')
    | inr hyx =>
      have e : x = y := Nat.le_antisymm hyx hxy
      subst e
      apply Int.ofNat.inj
      have := congrArg Int.ofNat h
      have e' : Int.ofNat x * 5 + Int.ofNat r = Int.ofNat x * 5 + Int.ofNat c := this
      calc Int.ofNat r = (Int.ofNat x * 5 + Int.ofNat r) - Int.ofNat x * 5 := by lib_int
        _ = Int.ofNat c := by rw [e']; lib_int

/-- residue of n mod 8 as a case split. -/
theorem mod5n (n : Nat) : ∃ a r, n = a * 5 + r ∧ r < 5 :=
  match div_exists 4 n with
  | ⟨a, r, k, hn, hr⟩ => ⟨a, r, hn, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [show (5 : Nat) = 4 + 1 from rfl, ← hr]; exact Nat.succ_le_succ (Nat.le_add_right r k))⟩

theorem cofactor5 (b N' a : Nat) (h : (b * 5 + 1) * N' = a * 5 + 4) : ∃ c, N' = c * 5 + 4 :=
  match mod5n N' with
  | ⟨c, r, hc, hr⟩ => by
    have e : (b * 5 + 1) * N' = (b * 5 * c + b * r + c) * 5 + r := by rw [hc]; lib_nat
    rw [e] at h
    exact ⟨c, by rw [hc, uniq_rem5 _ _ r 4 hr (Nat.lt_succ_self 4) h]⟩


theorem castZ5 (r : Nat) : castZ (ring (2 * r + 1 + 1)) 5 = (ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one (ring (2 * r + 1 + 1)).one))) := by
  show (ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one (ring (2 * r + 1 + 1)).zero)))) = _
  rw [DetChain.add_zero']

/-- Every prime factor of N₀ = 20(F + 1)² − 1 is ≡ 1 or 4 (mod 5). -/
theorem allowed5 (F l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hdv : Dv (l + 1 + 1) (20 * F * F + 40 * F + 19)) : ∃ b r, l + 1 + 1 = b * 5 + r ∧ (r = 1 ∨ r = 4) := by
  have hodd : ∀ c, l + 1 + 1 = 2 * c → False := fun c hc => by
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨c, by rw [hc]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hdv
    match hdv with
    | ⟨r, hr⟩ => exact InfSplit.odd_not_dv2 (10 * F * F + 20 * F + 9) r (by rw [← hr]; lib_nat)
  have h5 : l + 1 + 1 ≠ 5 := fun e => by
    rw [e] at hdv
    match hdv with
    | ⟨r, hr⟩ => exact Nat.noConfusion (uniq_rem5 (4 * F * F + 8 * F + 3) r 4 0 (Nat.lt_succ_self 4) (Nat.succ_pos 4) (by rw [← hr]; lib_nat) |>.symm)
  match EveryPrime.nat_even_odd l with
  | Or.inl ⟨c, hc⟩ => exact absurd (by rw [hc]; lib_nat : l + 1 + 1 = 2 * (c + 1)) (fun e => hodd (c + 1) e)
  | Or.inr ⟨r, hr⟩ =>
    subst hr
    have hu : (ring (2 * r + 1 + 1)).mul (castZ (ring (2 * r + 1 + 1)) (Int.ofNat (10 * (F + 1)))) (castZ (ring (2 * r + 1 + 1)) (Int.ofNat (10 * (F + 1)))) = (ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one (ring (2 * r + 1 + 1)).one))) := by
      match hdv with
      | ⟨w, hw⟩ =>
        rw [← HasseDavenport.castZ_mul, show Int.ofNat (10 * (F + 1)) * Int.ofNat (10 * (F + 1)) = 5 * Int.ofNat (w * (2 * r + 1 + 1 + 1)) + 5 from by
          rw [← hw]; show Int.ofNat (10 * (F + 1) * (10 * (F + 1))) = Int.ofNat (5 * (20 * F * F + 40 * F + 19) + 5); exact congrArg Int.ofNat (by lib_nat),
          IntCast.castZ_add, HasseDavenport.castZ_mul, show Int.ofNat (w * (2 * r + 1 + 1 + 1)) = Int.ofNat w * Int.ofNat (2 * r + 1 + 1 + 1) from rfl,
          HasseDavenport.castZ_mul, CubeAp.castP, DetChain.mul_zero, DetChain.mul_zero, (ring (2 * r + 1 + 1)).zero_add, castZ5]
    match Gauss5.sq5_mod5 r hq h5 _ hu with
    | ⟨s, h⟩ =>
      cases h with
      | inl h => exact ⟨s, 1, h.trans (Nat.mul_comm 5 s ▸ rfl), Or.inl rfl⟩
      | inr h => exact ⟨s, 4, h.trans (Nat.mul_comm 5 s ▸ rfl), Or.inr rfl⟩

/-- **A factor ≡ 4 (mod 5).** -/
theorem has4 (F : Nat) : ∀ G N, N ≤ G → Dv N (20 * F * F + 40 * F + 19) → (∃ a, N = a * 5 + 4) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ b, q = b * 5 + 4) ∧ Dv q N
  | 0, N, hN, _, ⟨a, ha⟩ => absurd (ha ▸ hN) (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hN, hN0, ⟨a, ha⟩ => by
    match lp_exists (a * 5 + 2) with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl
    match allowed5 F l hq (dv_trans _ _ _ hlN hN0) with
    | ⟨b, r, hb, hr⟩ =>
      cases hr with
      | inr h4 => exact ⟨l + 1 + 1, hq, ⟨b, by rw [hb, h4]⟩, hlN⟩
      | inl h1 =>
        match hlN with
        | ⟨N', hN'⟩ =>
        match cofactor5 b N' a (by rw [← h1, ← hb, ← ha, hN']; lib_nat) with
        | ⟨c, hc⟩ =>
        have hlt : N' ≤ G := by
          have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
          have h1' : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e]; exact hN))
        have hN'0 : Dv N' (20 * F * F + 40 * F + 19) := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
        match has4 F G N' hlt hN'0 ⟨c, hc⟩ with
        | ⟨q, hq', hq4, hqN⟩ => exact ⟨q, hq', hq4, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩

/-- **Infinitely many primes p ≡ 4 (mod 5).** -/
theorem inf_4mod5 (B : Nat) : ∃ b, (∀ d, Dv d (b * 5 + 4) → d = 1 ∨ d = b * 5 + 4) ∧ B < b * 5 + 4 := by
  match fac_pos B with
  | ⟨F, hf⟩ =>
  match has4 F (20 * F * F + 40 * F + 19) (20 * F * F + 40 * F + 19) (Nat.le_refl _) ⟨1, by lib_nat⟩ ⟨4 * F * F + 8 * F + 3, by lib_nat⟩ with
  | ⟨q, hq, ⟨b, hb⟩, hqN⟩ =>
    refine ⟨b, by rw [← hb]; exact hq, ?_⟩
    rw [← hb]
    cases Nat.lt_or_ge B q with
    | inl h => exact h
    | inr h =>
      exfalso
      match dv_fac B q (by rw [hb]; exact Nat.le_add_left 1 _) h with
      | ⟨r, hr⟩ =>
        have h5 : Dv q ((20 * F * F + 40 * F + 19) + 1) := ⟨20 * r * (F + 1), by
          rw [show (20 * F * F + 40 * F + 19) + 1 = 20 * (F + 1) * (F + 1) by lib_nat, ← hf, hr]; lib_nat⟩
        have hq2 : q = (b * 5 + 3) + 1 := hb
        rw [hq2] at hqN h5
        exact dv_one_absurd (b * 5 + 2) (dv_sub (b * 5 + 3) _ 1 hqN h5)

end Inf4mod5

#print axioms Inf4mod5.uniq_rem5
#print axioms Inf4mod5.mod5n
#print axioms Inf4mod5.cofactor5
#print axioms Inf4mod5.castZ5
#print axioms Inf4mod5.allowed5
#print axioms Inf4mod5.has4
#print axioms Inf4mod5.inf_4mod5
