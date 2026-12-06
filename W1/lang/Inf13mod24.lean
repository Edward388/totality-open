/-
  lang/Inf13mod24 — T43, cycle 206: infinitely many primes p ≡ 13 (mod 24).

  a = 6y, y = odd factorial of B: Φ₁₂(a) = a⁴ − a² + 1 ≡ 13 (mod 24). Its prime factors are ≡ 1 (mod 12) (Inf1mod12.allowed1),
  i.e. ≡ 1 or 13 (mod 24); the product is ≡ 13, so some factor is ≡ 13; an odd q ≤ B divides y, hence a, hence 1.
    uniq_rem24, mod24n, cofactor24, allowed13, has13, prod_gen, shift_gen, phi_gen, sq_gen, sq_mod24, dv_lead, inf_13mod24

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.Inf1mod12

namespace Inf13mod24

open FTAChain ZMod LibInt InfSplit

theorem uniq_rem24 (x y r c : Nat) (hr : r < 24) (hc : c < 24) (h : x * 24 + r = y * 24 + c) : r = c := by
  have big : ∀ x y r c : Nat, r < 24 → x < y → x * 24 + r = y * 24 + c → False := fun x y r c hr hxy h => by
    have h1 : x * 24 + r < (x + 1) * 24 := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
    have h2 : (x + 1) * 24 ≤ y * 24 := Nat.mul_le_mul_right 24 hxy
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
      have e' : Int.ofNat x * 24 + Int.ofNat r = Int.ofNat x * 24 + Int.ofNat c := this
      calc Int.ofNat r = (Int.ofNat x * 24 + Int.ofNat r) - Int.ofNat x * 24 := by lib_int
        _ = Int.ofNat c := by rw [e']; lib_int

/-- residue of n mod 24 as a case split. -/
theorem mod24n (n : Nat) : ∃ a r, n = a * 24 + r ∧ r < 24 :=
  match div_exists 23 n with
  | ⟨a, r, k, hn, hr⟩ => ⟨a, r, hn, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [show (24 : Nat) = 23 + 1 from rfl, ← hr]; exact Nat.succ_le_succ (Nat.le_add_right r k))⟩

theorem cofactor24 (b N' a : Nat) (h : (b * 24 + 1) * N' = a * 24 + 13) : ∃ c, N' = c * 24 + 13 :=
  match mod24n N' with
  | ⟨c, r, hc, hr⟩ => by
    have e : (b * 24 + 1) * N' = (b * 24 * c + b * r + c) * 24 + r := by rw [hc]; lib_nat
    rw [e] at h
    exact ⟨c, by rw [hc, uniq_rem24 _ _ r 13 hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 13) (Nat.le_add_right 14 10)) h]⟩

/-- prime factors of Φ₁₂(a) = a(aM) + 1 (a² = M + 1, a even) are ≡ 1 or 13 (mod 24). -/
theorem allowed13 (a M b l : Nat) (hM : a * a = M + 1) (hb : a = 2 * b) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hdv : Dv (l + 1 + 1) (a * (a * M) + 1)) : ∃ c t, l + 1 + 1 = c * 24 + t ∧ (t = 1 ∨ t = 13) := by
  match Inf1mod12.allowed1 a M b l hM hb hq hdv with
  | ⟨s, hs⟩ =>
    match EveryPrime.nat_even_odd s with
    | Or.inl ⟨c, hc⟩ => exact ⟨c, 1, by rw [hs, hc]; lib_nat, Or.inl rfl⟩
    | Or.inr ⟨c, hc⟩ => exact ⟨c, 13, by rw [hs, hc]; lib_nat, Or.inr rfl⟩

theorem has13 (a M b : Nat) (hM : a * a = M + 1) (hb : a = 2 * b) : ∀ G N, N ≤ G → Dv N (a * (a * M) + 1) → (∃ e, N = e * 24 + 13) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ c, q = c * 24 + 13) ∧ Dv q N
  | 0, N, hN, _, ⟨e, he⟩ => absurd (he ▸ hN) (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hN, hN0, ⟨e, he⟩ => by
    match lp_exists (e * 24 + 11) with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [he]; exact hl
    match allowed13 a M b l hM hb hq (dv_trans _ _ _ hlN hN0) with
    | ⟨c, t, hc, ht⟩ =>
      cases ht with
      | inr h13 => exact ⟨l + 1 + 1, hq, ⟨c, by rw [hc, h13]⟩, hlN⟩
      | inl h1 =>
        match hlN with
        | ⟨N', hN'⟩ =>
        match cofactor24 c N' e (by rw [← h1, ← hc, ← he, hN']; lib_nat) with
        | ⟨d, hd⟩ =>
        have hlt : N' ≤ G := by
          have e' : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
          have h1' : 1 ≤ N' * (l + 1) := by rw [hd]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e']; exact hN))
        have hN'0 : Dv N' (a * (a * M) + 1) := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
        match has13 a M b hM hb G N' hlt hN'0 ⟨d, hd⟩ with
        | ⟨q, hq', hq13, hqN⟩ => exact ⟨q, hq', hq13, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩

/-- (AK + T + 1)(AK + T) + 1 with K, T atoms. -/
theorem prod_gen (A K T : Nat) :
    (A * K + (T + 1)) * (A * K + T) + 1 = (A * K * A + A * T + A * (T + 1)) * K + (T * (T + 1) + 1) := by lib_nat

theorem shift_gen (X K c d : Nat) : X * K + (c * K + d) = (X + c) * K + d := by lib_nat

/-- a² = 24A + 12 ⟹ Φ₁₂(a) = a(a(a² − 1)) + 1 ≡ 13 (mod 24). -/
theorem phi_gen (a A : Nat) (ha : a * a = A * 24 + 12) :
    a * (a * (A * 24 + 11)) + 1 = (A * 24 * A + A * 11 + A * (11 + 1) + 5) * 24 + 13 := by
  have e : a * (a * (A * 24 + 11)) + 1 = (a * a) * (A * 24 + 11) + 1 := by lib_nat
  exact e.trans ((congrArg (fun x => x * (A * 24 + 11) + 1) ha).trans ((prod_gen A 24 11).trans (shift_gen _ 24 5 13)))

/-- H² = 6H ⟹ (H(2u + 1))² = (6(u² + u) + 1)(4H) + 2H. -/
theorem sq_gen (H u : Nat) (hH : H * H = 6 * H) :
    (H * (2 * u + 1)) * (H * (2 * u + 1)) = (6 * (u * u + u) + 1) * (4 * H) + 2 * H := by
  rw [show (H * (2 * u + 1)) * (H * (2 * u + 1)) = (H * H) * (4 * (u * u + u) + 1) by lib_nat, hH]; lib_nat

/-- a = 6(2u + 1): a² = 24(6(u² + u) + 1) + 12. -/
theorem sq_mod24 (u : Nat) : (6 * (2 * u + 1)) * (6 * (2 * u + 1)) = (6 * (u * u + u) + 1) * 24 + 12 :=
  sq_gen 6 u rfl

theorem dv_lead (q r X : Nat) : Dv q ((6 * (r * q)) * X) := ⟨6 * r * X, by lib_nat⟩

/-- **Infinitely many primes p ≡ 13 (mod 24).** -/
theorem inf_13mod24 (B : Nat) : ∃ c, (∀ d, Dv d (c * 24 + 13) → d = 1 ∨ d = c * 24 + 13) ∧ B < c * 24 + 13 := by
  match Inf5mod8.ofac_odd B with
  | ⟨u, hu⟩ =>
  have hM : (6 * (2 * u + 1)) * (6 * (2 * u + 1)) = ((6 * (u * u + u) + 1) * 24 + 11) + 1 := sq_mod24 u
  match has13 _ _ (3 * (2 * u + 1)) hM (by lib_nat) _ _ (Nat.le_refl _) ⟨1, (Nat.one_mul _).symm⟩
      ⟨_, phi_gen _ _ (sq_mod24 u)⟩ with
  | ⟨q, hq, ⟨c, hc⟩, hqN⟩ =>
    refine ⟨c, by rw [← hc]; exact hq, ?_⟩
    rw [← hc]
    cases Nat.lt_or_ge B q with
    | inl h => exact h
    | inr h =>
      exfalso
      have e13 : 2 * (12 * c + 6) + 1 = q := by rw [hc]; lib_nat
      match Inf5mod8.dv_ofac B (12 * c + 6) (by rw [e13]; exact h) with
      | ⟨r, hr⟩ =>
        have h0 : 6 * (2 * u + 1) = 6 * (r * q) := by rw [← hu, hr, e13]
        have h1 : Dv q ((6 * (2 * u + 1)) * ((6 * (2 * u + 1)) * ((6 * (u * u + u) + 1) * 24 + 11))) := by
          rw [h0]; exact dv_lead q r _
        have hq2 : q = (c * 24 + 12) + 1 := hc
        rw [hq2] at hqN h1
        exact dv_one_absurd (c * 24 + 11) (dv_sub (c * 24 + 12) _ 1 h1 hqN)

end Inf13mod24

#print axioms Inf13mod24.uniq_rem24
#print axioms Inf13mod24.mod24n
#print axioms Inf13mod24.cofactor24
#print axioms Inf13mod24.allowed13
#print axioms Inf13mod24.has13
#print axioms Inf13mod24.prod_gen
#print axioms Inf13mod24.shift_gen
#print axioms Inf13mod24.phi_gen
#print axioms Inf13mod24.sq_gen
#print axioms Inf13mod24.sq_mod24
#print axioms Inf13mod24.dv_lead
#print axioms Inf13mod24.inf_13mod24
