/-
  lang/Inf9mod16 — T43, cycle 303: infinitely many primes p ≡ 9 (mod 16).

  O = 1·3·5···(2B − 1) (odd factorial), O² = 8C + 1, x = 2O² + 1 = 16C + 3, x⁴ + 1 = 2M with M ≡ 9 (mod 16), M odd.
  Every prime factor q of M has x⁴ = −1 ≠ 1, x⁸ = 1 in 𝔽_q, so 8 | q − 1 (CycloPow.dvd_of_pow): q ≡ 1 or 9 (mod 16). The product
  is ≡ 9, so some factor is ≡ 9 (descent has16, as Inf17mod24.has_gen). An odd q ≤ 2B − 1 divides O, hence x⁴ + 1 − 2, hence 2.
    oddf, oddf_sq, oddf_dv, uniq_rem16, mod16n, cofactor16, has16, allowed16, nM, inf_9mod16
  The class 9 mod 16: split in ℚ(ζ₈), inert in ℚ(ζ₁₆)/ℚ(ζ₈) (a² ≡ 1 mod 16, so Euclid's method applies).
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.Inf17mod24

namespace Inf9mod16

open FTAChain ZMod InfSplit

/-- O(B) = 1·3·5···(2B − 1). -/
def oddf : Nat → Nat
  | 0 => 1
  | k + 1 => oddf k * (2 * k + 1)

theorem odd_sq : ∀ n, ∃ T, (2 * n + 1) * (2 * n + 1) = 8 * T + 1
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    match odd_sq n with
    | ⟨T, hT⟩ => exact ⟨T + n + 1, by
        rw [show (2 * (n + 1) + 1) * (2 * (n + 1) + 1) = (2 * n + 1) * (2 * n + 1) + 8 * (n + 1) by lib_nat, hT]; lib_nat⟩

theorem oddf_sq : ∀ B, ∃ C, oddf B * oddf B = 8 * C + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    match oddf_sq k, odd_sq k with
    | ⟨C, hC⟩, ⟨T, hT⟩ =>
      have e1 : oddf (k + 1) * oddf (k + 1) = (oddf k * oddf k) * ((2 * k + 1) * (2 * k + 1)) := by
        show (oddf k * (2 * k + 1)) * (oddf k * (2 * k + 1)) = _
        lib_nat
      rw [e1, hC, hT]
      exact ⟨8 * C * T + C + T, by lib_nat⟩

theorem oddf_dv : ∀ B k, k < B → Dv (2 * k + 1) (oddf B)
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | B + 1, k, h => by
    show Dv (2 * k + 1) (oddf B * (2 * B + 1))
    cases Nat.lt_or_ge k B with
    | inl hk => exact Inf17mod24.dv_mulr _ _ _ (oddf_dv B k hk)
    | inr hk =>
      have e : k = B := Nat.le_antisymm (Nat.le_of_succ_le_succ h) hk
      rw [e]
      exact ⟨oddf B, by lib_nat⟩

theorem uniq_rem16 (x y r c : Nat) (hr : r < 16) (hc : c < 16) (h : x * 16 + r = y * 16 + c) : r = c := by
  have big : ∀ x y r c : Nat, r < 16 → x < y → x * 16 + r = y * 16 + c → False := fun x y r c hr hxy h => by
    have h1 : x * 16 + r < (x + 1) * 16 := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
    have h2 : (x + 1) * 16 ≤ y * 16 := Nat.mul_le_mul_right 16 hxy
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
      have e' : Int.ofNat x * 16 + Int.ofNat r = Int.ofNat x * 16 + Int.ofNat c := this
      calc Int.ofNat r = (Int.ofNat x * 16 + Int.ofNat r) - Int.ofNat x * 16 := by lib_int
        _ = Int.ofNat c := by rw [e']; lib_int

theorem mod16n (n : Nat) : ∃ a r, n = a * 16 + r ∧ r < 16 :=
  match div_exists 15 n with
  | ⟨a, r, k, hn, hr⟩ => ⟨a, r, hn, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [show (16 : Nat) = 15 + 1 from rfl, ← hr]; exact Nat.succ_le_succ (Nat.le_add_right r k))⟩

theorem cofactor16 (b N' e : Nat) (h : (b * 16 + 1) * N' = e * 16 + 9) : ∃ c, N' = c * 16 + 9 :=
  match mod16n N' with
  | ⟨c, r, hc, hr⟩ => by
    have e' : (b * 16 + 1) * N' = (b * 16 * c + b * r + c) * 16 + r := by rw [hc]; lib_nat
    rw [e'] at h
    exact ⟨c, by rw [hc, uniq_rem16 _ _ r 9 hr (Nat.le_add_left 10 6) h]⟩

/-- **Descent.** If every prime factor of N₀ is ≡ 1 or 9 (mod 16), a divisor N ≡ 9 has a prime factor ≡ 9. -/
theorem has16 (N0 : Nat)
    (hall : ∀ l, (∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) → Dv (l + 1 + 1) N0 →
      ∃ c t, l + 1 + 1 = c * 16 + t ∧ (t = 1 ∨ t = 9)) :
    ∀ G N, N ≤ G → Dv N N0 → (∃ e, N = e * 16 + 9) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ c, q = c * 16 + 9) ∧ Dv q N
  | 0, N, hN, _, ⟨e, he⟩ => absurd (he ▸ hN) (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hN, hN0, ⟨e, he⟩ => by
    match lp_exists (e * 16 + 7) with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [he]; exact hl
    match hall l hq (dv_trans _ _ _ hlN hN0) with
    | ⟨c, t, hc, ht⟩ =>
      cases ht with
      | inr h9 => exact ⟨l + 1 + 1, hq, ⟨c, by rw [hc, h9]⟩, hlN⟩
      | inl h1 =>
        match hlN with
        | ⟨N', hN'⟩ =>
        match cofactor16 c N' e (by rw [← he, hN', hc, h1]; lib_nat) with
        | ⟨d, hd⟩ =>
        have hlt : N' ≤ G := by
          have e' : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
          have h1' : 1 ≤ N' * (l + 1) := by rw [hd]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e']; exact hN))
        have hN'0 : Dv N' N0 := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
        match has16 N0 hall G N' hlt hN'0 ⟨d, hd⟩ with
        | ⟨q, hq', hqa, hqN⟩ => exact ⟨q, hq', hqa, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩

theorem x2g (t C : Nat) : (t * C + 3) * (t * C + 3) = t * (t * C * C + 6 * C) + 9 := by lib_nat
theorem x2 (C : Nat) : (16 * C + 3) * (16 * C + 3) = 16 * (16 * C * C + 6 * C) + 9 := x2g 16 C
theorem x4g (t D : Nat) : (t * D + 9) * (t * D + 9) + 1 = t * (t * (D * D) + 18 * D) + 82 := by lib_nat
theorem x4l (h E D : Nat) : 2 * h * (2 * h * E + 18 * D) + (8 * h + 18) = 2 * ((h * E + 9 * D + 2) * (2 * h) + 9) := by lib_nat
theorem x4 (D : Nat) : (16 * D + 9) * (16 * D + 9) + 1 = 2 * ((8 * (D * D) + 9 * D + 2) * 16 + 9) := by
  rw [x4g 16 D]
  exact x4l 8 (D * D) D

/-- x = 16C + 3 ⟹ x⁴ + 1 = 2M, M = 16K + 9. -/
theorem nM (C : Nat) : ∃ K, (16 * C + 3) ^ 4 + 1 = 2 * (K * 16 + 9) :=
  ⟨8 * ((16 * C * C + 6 * C) * (16 * C * C + 6 * C)) + 9 * (16 * C * C + 6 * C) + 2, by
    show 1 * (16 * C + 3) * (16 * C + 3) * (16 * C + 3) * (16 * C + 3) + 1 = _
    rw [show 1 * (16 * C + 3) * (16 * C + 3) * (16 * C + 3) * (16 * C + 3) = ((16 * C + 3) * (16 * C + 3)) * ((16 * C + 3) * (16 * C + 3)) by
      generalize 16 * C + 3 = y; lib_nat, x2, x4]⟩

theorem odd16 (K r : Nat) (e : K * 16 + 9 = 2 * r) : False :=
  odd_not_dv2 (K * 8 + 4) r (by rw [show 2 * (K * 8 + 4) + 1 = K * 16 + 9 by lib_nat, e]; lib_nat)

theorem keyg (t s : Nat) : (t * s + 1) * (t * s + 1) * (t * s + 1) * (t * s + 1) + 1
    = s * (4 * t + 6 * (t * t) * s + 4 * (t * t * t) * (s * s) + (t * t * t * t) * (s * s * s)) + 2 := by lib_nat

/-- (2s + 1)⁴ + 1 = 2 + O·(…), s = O². -/
theorem key (O : Nat) : (2 * (O * O) + 1) ^ 4 + 1
    = (O * O) * (4 * 2 + 6 * (2 * 2) * (O * O) + 4 * (2 * 2 * 2) * ((O * O) * (O * O)) + (2 * 2 * 2 * 2) * ((O * O) * (O * O) * (O * O))) + 2 := by
  show 1 * (2 * (O * O) + 1) * (2 * (O * O) + 1) * (2 * (O * O) + 1) * (2 * (O * O) + 1) + 1 = _
  rw [show 1 * (2 * (O * O) + 1) * (2 * (O * O) + 1) * (2 * (O * O) + 1) * (2 * (O * O) + 1)
      = (2 * (O * O) + 1) * (2 * (O * O) + 1) * (2 * (O * O) + 1) * (2 * (O * O) + 1) by generalize 2 * (O * O) + 1 = y; lib_nat,
    keyg 2 (O * O)]

theorem par : ∀ k, ∃ j, k = 2 * j ∨ k = 2 * j + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | k + 1 => by
    match par k with
    | ⟨j, Or.inl h⟩ => exact ⟨j, Or.inr (by rw [h])⟩
    | ⟨j, Or.inr h⟩ => exact ⟨j + 1, Or.inl (by rw [h]; lib_nat)⟩

/-- prime factors of M (odd, 2M = x⁴ + 1) are ≡ 1 or 9 (mod 16). -/
theorem allowed16 (x M l : Nat) (hM : x ^ 4 + 1 = 2 * M) (hodd : ∀ r, M ≠ 2 * r) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hdv : Dv (l + 1 + 1) M) : ∃ c t, l + 1 + 1 = c * 16 + t ∧ (t = 1 ∨ t = 9) := by
  have hq2 : l + 1 + 1 ≠ 2 := fun e => by
    rw [e] at hdv
    match hdv with
    | ⟨w, hw⟩ => exact hodd w (by rw [hw]; lib_nat)
  have hdv' : Dv (l + 1 + 1) (x ^ 4 + 1) := by
    match hdv with
    | ⟨w, hw⟩ => exact ⟨2 * w, by rw [hM, hw]; lib_nat⟩
  have hxfull : Frobenius.pw (ring (l + 1)) (mk (l + 1) x) ((0 + 1 + 1) ^ (2 + 1)) = (ring (l + 1)).one := by
    show Frobenius.pw (ring (l + 1)) (mk (l + 1) x) 8 = _
    rw [PrimeOneModQ.mk_pow, Inf1mod24.pow8]; exact Inf1mod24.sq_one l _ hdv'
  have hX1 : Frobenius.pw (ring (l + 1)) (mk (l + 1) x) ((0 + 1 + 1) ^ 2) ≠ (ring (l + 1)).one := by
    show Frobenius.pw (ring (l + 1)) (mk (l + 1) x) 4 ≠ _
    rw [PrimeOneModQ.mk_pow]; exact Inf1mod24.ne_one l _ hq2 hdv'
  match CycloPow.dvd_of_pow l hq 0 2 StrongMult1.two_prime _ hxfull hX1 with
  | ⟨k, hk⟩ =>
  have hk8 : l + 1 + 1 = k * 8 + 1 := by rw [hk]
  match par k with
  | ⟨j, hj⟩ =>
    cases hj with
    | inl h => exact ⟨j, 1, by rw [hk8, h]; lib_nat, Or.inl rfl⟩
    | inr h => exact ⟨j, 9, by rw [hk8, h]; lib_nat, Or.inr rfl⟩

/-- **Infinitely many primes p ≡ 9 (mod 16).** -/
theorem inf_9mod16 (B : Nat) : ∃ c, (∀ d, Dv d (c * 16 + 9) → d = 1 ∨ d = c * 16 + 9) ∧ B < c * 16 + 9 := by
  match oddf_sq B with
  | ⟨C, hC⟩ =>
  have hx : 2 * (oddf B * oddf B) + 1 = 16 * C + 3 := by rw [hC]; lib_nat
  match nM C with
  | ⟨K, hK⟩ =>
  match has16 (K * 16 + 9) (fun l hq hdv => allowed16 (16 * C + 3) (K * 16 + 9) l hK (fun r e => odd16 K r e) hq hdv)
      (K * 16 + 9) (K * 16 + 9) (Nat.le_refl _) ⟨1, by lib_nat⟩ ⟨K, rfl⟩ with
  | ⟨q, hq, ⟨c, hc⟩, hqM⟩ =>
    refine ⟨c, by rw [← hc]; exact hq, ?_⟩
    rw [← hc]
    cases Nat.lt_or_ge B q with
    | inl h => exact h
    | inr h =>
      exfalso
      have hk : 8 * c + 4 < B := by
        have h1 : 2 * (8 * c + 4) + 1 ≤ B := by rw [show 2 * (8 * c + 4) + 1 = c * 16 + 9 by lib_nat, ← hc]; exact h
        have h2 : 8 * c + 4 < 2 * (8 * c + 4) + 1 :=
          Nat.lt_succ_of_le (by rw [show 2 * (8 * c + 4) = (8 * c + 4) + (8 * c + 4) by lib_nat]; exact Nat.le_add_left _ _)
        exact Nat.lt_of_lt_of_le h2 h1
      have hqO : Dv q (oddf B) := by rw [hc, show c * 16 + 9 = 2 * (8 * c + 4) + 1 by lib_nat]; exact oddf_dv B _ hk
      -- q | 2M = x⁴ + 1 = O·Y + 2 and q | O·Y, so q | 2
      have hq2M : Dv q ((2 * (oddf B * oddf B) + 1) ^ 4 + 1) := by
        rw [hx, hK]
        match hqM with
        | ⟨w, hw⟩ => exact ⟨2 * w, by rw [hw]; lib_nat⟩
      rw [key] at hq2M
      have hqOY : Dv q ((oddf B * oddf B) * (4 * 2 + 6 * (2 * 2) * (oddf B * oddf B) + 4 * (2 * 2 * 2) * ((oddf B * oddf B) * (oddf B * oddf B)) + (2 * 2 * 2 * 2) * ((oddf B * oddf B) * (oddf B * oddf B) * (oddf B * oddf B)))) :=
        Inf17mod24.dv_mulr _ _ _ (Inf17mod24.dv_mulr _ _ _ hqO)
      have hq' : q = (c * 16 + 8) + 1 := hc
      rw [hq'] at hqOY hq2M
      have h2 := dv_sub (c * 16 + 8) _ 2 hqOY hq2M
      cases StrongMult1.two_prime _ h2 with
      | inl e => exact Nat.noConfusion (Nat.succ.inj e |> fun e' => (show c * 16 + 8 = 0 from e'))
      | inr e => exact absurd (Nat.succ.inj e) (fun e' => Nat.noConfusion (Nat.succ.inj (show c * 16 + 7 + 1 = 0 + 1 from e')))

end Inf9mod16

#print axioms Inf9mod16.odd_sq
#print axioms Inf9mod16.oddf_sq
#print axioms Inf9mod16.oddf_dv
#print axioms Inf9mod16.uniq_rem16
#print axioms Inf9mod16.mod16n
#print axioms Inf9mod16.cofactor16
#print axioms Inf9mod16.has16
#print axioms Inf9mod16.x2g
#print axioms Inf9mod16.x2
#print axioms Inf9mod16.x4g
#print axioms Inf9mod16.x4l
#print axioms Inf9mod16.x4
#print axioms Inf9mod16.nM
#print axioms Inf9mod16.odd16
#print axioms Inf9mod16.keyg
#print axioms Inf9mod16.key
#print axioms Inf9mod16.par
#print axioms Inf9mod16.allowed16
#print axioms Inf9mod16.inf_9mod16
