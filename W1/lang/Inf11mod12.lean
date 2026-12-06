/-
  lang/Inf11mod12 — T43, cycle 201: infinitely many primes p ≡ 11 (mod 12).

  N₀ = 12(F + 1)² − 1 ≡ 11 (mod 12), odd, prime to 3. For every prime factor q, (6(F + 1))² = 3N₀ + 3 ≡ 3, so 3 is a square and
  q ≡ ±1 (mod 12) (Sq3). A product of primes ≡ 1 is ≡ 1, so some factor is ≡ 11; with F + 1 = B! it exceeds B.
    uniq_rem12, mod12n, cofactor12, castZ3, allowed12, has11, inf_11mod12
  The class −1 mod 12 (split in ℚ(√3)).

  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import W1.lang.Sq3
import W1.lang.Inf4mod5

namespace Inf11mod12

open FTAChain ZMod LibInt InfSplit
open LibRing (castZ castN)

theorem uniq_rem12 (x y r c : Nat) (hr : r < 12) (hc : c < 12) (h : x * 12 + r = y * 12 + c) : r = c := by
  have big : ∀ x y r c : Nat, r < 12 → x < y → x * 12 + r = y * 12 + c → False := fun x y r c hr hxy h => by
    have h1 : x * 12 + r < (x + 1) * 12 := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
    have h2 : (x + 1) * 12 ≤ y * 12 := Nat.mul_le_mul_right 12 hxy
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
      have e' : Int.ofNat x * 12 + Int.ofNat r = Int.ofNat x * 12 + Int.ofNat c := this
      calc Int.ofNat r = (Int.ofNat x * 12 + Int.ofNat r) - Int.ofNat x * 12 := by lib_int
        _ = Int.ofNat c := by rw [e']; lib_int

/-- residue of n mod 8 as a case split. -/
theorem mod12n (n : Nat) : ∃ a r, n = a * 12 + r ∧ r < 12 :=
  match div_exists 11 n with
  | ⟨a, r, k, hn, hr⟩ => ⟨a, r, hn, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [show (12 : Nat) = 11 + 1 from rfl, ← hr]; exact Nat.succ_le_succ (Nat.le_add_right r k))⟩

theorem cofactor12 (b N' a : Nat) (h : (b * 12 + 1) * N' = a * 12 + 11) : ∃ c, N' = c * 12 + 11 :=
  match mod12n N' with
  | ⟨c, r, hc, hr⟩ => by
    have e : (b * 12 + 1) * N' = (b * 12 * c + b * r + c) * 12 + r := by rw [hc]; lib_nat
    rw [e] at h
    exact ⟨c, by rw [hc, uniq_rem12 _ _ r 11 hr (Nat.lt_succ_self 11) h]⟩



theorem castZ3 (r : Nat) : castZ (ring (2 * r + 1 + 1)) 3 = Eisen.three (2 * r + 1) := by
  show (ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one (ring (2 * r + 1 + 1)).zero)) = _
  rw [DetChain.add_zero']; rfl

/-- Every prime factor of N₀ = 12(F + 1)² − 1 is ≡ 1 or 11 (mod 12). -/
theorem allowed12 (F l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hdv : Dv (l + 1 + 1) (12 * F * F + 24 * F + 11)) : ∃ b r, l + 1 + 1 = b * 12 + r ∧ (r = 1 ∨ r = 11) := by
  have hodd : ∀ c, l + 1 + 1 = 2 * c → False := fun c hc => by
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨c, by rw [hc]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hdv
    match hdv with
    | ⟨r, hr⟩ => exact InfSplit.odd_not_dv2 (6 * F * F + 12 * F + 5) r (by rw [← hr]; lib_nat)
  have h3 : l + 1 + 1 ≠ 3 := fun e => by
    rw [e] at hdv
    match hdv with
    | ⟨r, hr⟩ =>
      have hI : Int.ofNat r * 3 = 3 * (4 * Int.ofNat F * Int.ofNat F + 8 * Int.ofNat F + 3) + 2 :=
        (congrArg Int.ofNat hr).symm.trans (congrArg Int.ofNat (by lib_nat : (12 * F * F + 24 * F + 11) = 3 * (4 * F * F + 8 * F + 3) + 2))
      exact EisenAp.three_ne_r (Int.ofNat r - (4 * Int.ofNat F * Int.ofNat F + 8 * Int.ofNat F + 3)) 2 (fun e => Nat.noConfusion e) (Nat.lt_succ_self 2)
        (by show _ = 2; rw [show 3 * (Int.ofNat r - (4 * Int.ofNat F * Int.ofNat F + 8 * Int.ofNat F + 3)) = Int.ofNat r * 3 - 3 * (4 * Int.ofNat F * Int.ofNat F + 8 * Int.ofNat F + 3) by lib_int, hI]; lib_int)
  match EveryPrime.nat_even_odd l with
  | Or.inl ⟨c, hc⟩ => exact absurd (by rw [hc]; lib_nat : l + 1 + 1 = 2 * (c + 1)) (fun e => hodd (c + 1) e)
  | Or.inr ⟨r, hr⟩ =>
    subst hr
    have hu : (ring (2 * r + 1 + 1)).mul (castZ (ring (2 * r + 1 + 1)) (Int.ofNat (6 * (F + 1)))) (castZ (ring (2 * r + 1 + 1)) (Int.ofNat (6 * (F + 1)))) = Eisen.three (2 * r + 1) := by
      match hdv with
      | ⟨w, hw⟩ =>
        rw [← HasseDavenport.castZ_mul, show Int.ofNat (6 * (F + 1)) * Int.ofNat (6 * (F + 1)) = 3 * Int.ofNat (w * (2 * r + 1 + 1 + 1)) + 3 from by
          rw [← hw]; show Int.ofNat (6 * (F + 1) * (6 * (F + 1))) = Int.ofNat (3 * (12 * F * F + 24 * F + 11) + 3); exact congrArg Int.ofNat (by lib_nat),
          IntCast.castZ_add, HasseDavenport.castZ_mul, show Int.ofNat (w * (2 * r + 1 + 1 + 1)) = Int.ofNat w * Int.ofNat (2 * r + 1 + 1 + 1) from rfl,
          HasseDavenport.castZ_mul, CubeAp.castP, DetChain.mul_zero, DetChain.mul_zero, (ring (2 * r + 1 + 1)).zero_add, castZ3]
    match EveryPrime.nat_even_odd r with
    | Or.inl ⟨k, hk⟩ =>
      subst hk
      match Sq3.sq3_inert k hq h3 _ hu with
      | ⟨s, hs⟩ => exact ⟨s, 11, hs, Or.inr rfl⟩
    | Or.inr ⟨k, hk⟩ =>
      subst hk
      match Sq3.sq3_split k hq _ hu with
      | ⟨s, hs⟩ => exact ⟨s, 1, hs, Or.inl rfl⟩

/-- **A factor ≡ 11 (mod 12).** -/
theorem has11 (F : Nat) : ∀ G N, N ≤ G → Dv N (12 * F * F + 24 * F + 11) → (∃ a, N = a * 12 + 11) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ b, q = b * 12 + 11) ∧ Dv q N
  | 0, N, hN, _, ⟨a, ha⟩ => absurd (ha ▸ hN) (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hN, hN0, ⟨a, ha⟩ => by
    match lp_exists (a * 12 + 9) with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl
    match allowed12 F l hq (dv_trans _ _ _ hlN hN0) with
    | ⟨b, r, hb, hr⟩ =>
      cases hr with
      | inr h4 => exact ⟨l + 1 + 1, hq, ⟨b, by rw [hb, h4]⟩, hlN⟩
      | inl h1 =>
        match hlN with
        | ⟨N', hN'⟩ =>
        match cofactor12 b N' a (by rw [← h1, ← hb, ← ha, hN']; lib_nat) with
        | ⟨c, hc⟩ =>
        have hlt : N' ≤ G := by
          have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
          have h1' : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e]; exact hN))
        have hN'0 : Dv N' (12 * F * F + 24 * F + 11) := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
        match has11 F G N' hlt hN'0 ⟨c, hc⟩ with
        | ⟨q, hq', hq4, hqN⟩ => exact ⟨q, hq', hq4, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩

/-- **Infinitely many primes p ≡ 11 (mod 12).** -/
theorem inf_11mod12 (B : Nat) : ∃ b, (∀ d, Dv d (b * 12 + 11) → d = 1 ∨ d = b * 12 + 11) ∧ B < b * 12 + 11 := by
  match fac_pos B with
  | ⟨F, hf⟩ =>
  match has11 F (12 * F * F + 24 * F + 11) (12 * F * F + 24 * F + 11) (Nat.le_refl _) ⟨1, by lib_nat⟩ ⟨F * F + 2 * F, by lib_nat⟩ with
  | ⟨q, hq, ⟨b, hb⟩, hqN⟩ =>
    refine ⟨b, by rw [← hb]; exact hq, ?_⟩
    rw [← hb]
    cases Nat.lt_or_ge B q with
    | inl h => exact h
    | inr h =>
      exfalso
      match dv_fac B q (by rw [hb]; exact Nat.le_add_left 1 _) h with
      | ⟨r, hr⟩ =>
        have h5 : Dv q ((12 * F * F + 24 * F + 11) + 1) := ⟨12 * r * (F + 1), by
          rw [show (12 * F * F + 24 * F + 11) + 1 = 12 * (F + 1) * (F + 1) by lib_nat, ← hf, hr]; lib_nat⟩
        have hq2 : q = (b * 12 + 10) + 1 := hb
        rw [hq2] at hqN h5
        exact dv_one_absurd (b * 12 + 9) (dv_sub (b * 12 + 10) _ 1 hqN h5)


end Inf11mod12

#print axioms Inf11mod12.uniq_rem12
#print axioms Inf11mod12.mod12n
#print axioms Inf11mod12.cofactor12
#print axioms Inf11mod12.castZ3
#print axioms Inf11mod12.allowed12
#print axioms Inf11mod12.has11
#print axioms Inf11mod12.inf_11mod12
