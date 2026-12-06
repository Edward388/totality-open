/-
  lang/Inf2e1 — T43, cycle 304: infinitely many primes p ≡ 2^(s+2) + 1 (mod 2^(s+3)), for every s (5 mod 8, 9 mod 16, 17 mod 32, …).

  x = 2O² + 1 ≡ 3 (mod 8) (O the odd factorial). Lifting the exponent: x^(2^(k+1)) = 8·2^k·(2u + 1) + 1 (lte), so
  x^(2^(s+1)) + 1 = 2M with M = u·2^(s+3) + 2^(s+2) + 1. A prime factor q of M has x^(2^(s+1)) = −1, x^(2^(s+2)) = 1 in 𝔽_q, so
  2^(s+2) | q − 1 (CycloPow.dvd_of_pow): q ≡ 1 or 2^(s+2) + 1 (mod 2^(s+3)). Descent (hasG) gives a factor in the class, and an odd
  q ≤ B divides O, hence x^n − 1, hence 2.
    pow_add', sq_pow, lte, one_pow_dv, uniq_remG, modG, cofactorG, hasG, allowedG, inf_2e1
  The classes of the primes that split in ℚ(ζ_{2^(s+2)}) but not in ℚ(ζ_{2^(s+3)}).
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import W1.lang.Inf9mod16

namespace Inf2e1

open FTAChain ZMod InfSplit Inf9mod16

theorem pow_add' (a m : Nat) : ∀ n, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by show a ^ m = a ^ m * 1; generalize a ^ m = y; lib_nat
  | n + 1 => by
    show a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [pow_add' a m n]; generalize a ^ m = y; generalize a ^ n = z; lib_nat

theorem two_pow (k : Nat) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  show 2 ^ k * 2 = _; generalize 2 ^ k = t; lib_nat

theorem sq_pow (a k : Nat) : a ^ (2 ^ (k + 1)) = a ^ (2 ^ k) * a ^ (2 ^ k) := by
  rw [two_pow, pow_add']

theorem pos_pow : ∀ s, ∃ R', 2 ^ s = R' + 1
  | 0 => ⟨0, rfl⟩
  | s + 1 => by
    match pos_pow s with
    | ⟨R', h⟩ => exact ⟨R' + R' + 1, by show 2 ^ s * 2 = _; rw [h]; lib_nat⟩

theorem base_sq (w : Nat) : (8 * w + 3) * (8 * w + 3) = 8 * 1 * (2 * (4 * (w * w) + 3 * w) + 1) + 1 := by
  rw [x2g 8 w]
  show 8 * (8 * w * w + 6 * w) + 9 = _
  rw [show 8 * w * w = 8 * (w * w) by lib_nat]
  generalize w * w = W
  lib_nat

theorem step_sq (R u : Nat) : (8 * R * (2 * u + 1) + 1) * (8 * R * (2 * u + 1) + 1)
    = 8 * (R * 2) * (2 * (2 * R * ((2 * u + 1) * (2 * u + 1)) + u) + 1) + 1 := by lib_nat

/-- **Lifting the exponent**: x ≡ 3 (mod 8) ⟹ x^(2^(k+1)) = 8·2^k·(2u + 1) + 1. -/
theorem lte (w : Nat) : ∀ k, ∃ u, (8 * w + 3) ^ (2 ^ (k + 1)) = 8 * 2 ^ k * (2 * u + 1) + 1
  | 0 => ⟨4 * (w * w) + 3 * w, by
      show 1 * (8 * w + 3) * (8 * w + 3) = 8 * 1 * _ + 1
      rw [show 1 * (8 * w + 3) * (8 * w + 3) = (8 * w + 3) * (8 * w + 3) by generalize 8 * w + 3 = y; lib_nat]
      exact base_sq w⟩
  | k + 1 => by
    match lte w k with
    | ⟨u, hu⟩ =>
      refine ⟨2 * 2 ^ k * ((2 * u + 1) * (2 * u + 1)) + u, ?_⟩
      rw [sq_pow, hu]
      exact step_sq (2 ^ k) u

/-- (O·Z + 1)^n = O·Y + 1. -/
theorem one_pow_dv (O Z : Nat) : ∀ n, ∃ Y, (O * Z + 1) ^ n = O * Y + 1
  | 0 => ⟨0, by show 1 = _; lib_nat⟩
  | n + 1 => by
    match one_pow_dv O Z n with
    | ⟨Y, hY⟩ => exact ⟨Y * Z * O + Y + Z, by show (O * Z + 1) ^ n * (O * Z + 1) = _; rw [hY]; lib_nat⟩

theorem uniq_remG (Nm x y r c : Nat) (hr : r < Nm) (hc : c < Nm) (h : x * Nm + r = y * Nm + c) : r = c := by
  have big : ∀ x y r c : Nat, r < Nm → x < y → x * Nm + r = y * Nm + c → False := fun x y r c hr hxy h => by
    have h1 : x * Nm + r < (x + 1) * Nm := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
    have h2 : (x + 1) * Nm ≤ y * Nm := Nat.mul_le_mul_right Nm hxy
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
      have e' : Int.ofNat x * Int.ofNat Nm + Int.ofNat r = Int.ofNat x * Int.ofNat Nm + Int.ofNat c := this
      calc Int.ofNat r = (Int.ofNat x * Int.ofNat Nm + Int.ofNat r) - Int.ofNat x * Int.ofNat Nm := by lib_int
        _ = Int.ofNat c := by rw [e']; lib_int

theorem modG (M' n : Nat) : ∃ a r, n = a * (M' + 1) + r ∧ r < M' + 1 :=
  match div_exists M' n with
  | ⟨a, r, k, hn, hr⟩ => ⟨a, r, hn, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [← hr]; exact Nat.succ_le_succ (Nat.le_add_right r k))⟩

theorem cofactorG (M' A b N' e : Nat) (hA : A < M' + 1) (h : (b * (M' + 1) + 1) * N' = e * (M' + 1) + A) : ∃ c, N' = c * (M' + 1) + A :=
  match modG M' N' with
  | ⟨c, r, hc, hr⟩ => by
    have e' : (b * (M' + 1) + 1) * N' = (b * (M' + 1) * c + b * r + c) * (M' + 1) + r := by rw [hc]; lib_nat
    rw [e'] at h
    exact ⟨c, by rw [hc, uniq_remG (M' + 1) _ _ r A hr hA h]⟩

/-- **Descent** for the class a' + 2 modulo M' + 1. -/
theorem hasG (M' a' N0 : Nat) (ha : a' + 1 + 1 < M' + 1)
    (hall : ∀ l, (∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) → Dv (l + 1 + 1) N0 →
      ∃ c t, l + 1 + 1 = c * (M' + 1) + t ∧ (t = 1 ∨ t = a' + 1 + 1)) :
    ∀ G N, N ≤ G → Dv N N0 → (∃ e, N = e * (M' + 1) + (a' + 1 + 1)) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ c, q = c * (M' + 1) + (a' + 1 + 1)) ∧ Dv q N
  | 0, N, hN, _, ⟨e, he⟩ => absurd (he ▸ hN) (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hN, hN0, ⟨e, he⟩ => by
    match lp_exists (e * (M' + 1) + a') with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [he]; exact hl
    match hall l hq (dv_trans _ _ _ hlN hN0) with
    | ⟨c, t, hc, ht⟩ =>
      cases ht with
      | inr ha' => exact ⟨l + 1 + 1, hq, ⟨c, by rw [hc, ha']⟩, hlN⟩
      | inl h1 =>
        match hlN with
        | ⟨N', hN'⟩ =>
        match cofactorG M' (a' + 1 + 1) c N' e ha (by rw [← he, hN', hc, h1]; lib_nat) with
        | ⟨d, hd⟩ =>
        have hlt : N' ≤ G := by
          have e' : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
          have h1' : 1 ≤ N' * (l + 1) := by rw [hd]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e']; exact hN))
        have hN'0 : Dv N' N0 := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
        match hasG M' a' N0 ha hall G N' hlt hN'0 ⟨d, hd⟩ with
        | ⟨q, hq', hqa, hqN⟩ => exact ⟨q, hq', hqa, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩

/-- prime factors of M (odd, 2M = x^(2^(s+1)) + 1) are ≡ 1 or 4·2^s + 1 (mod 8·2^s). -/
theorem allowedG (s x M l : Nat) (hM : x ^ (2 ^ (s + 1)) + 1 = 2 * M) (hodd : ∀ r, M ≠ 2 * r)
    (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (hdv : Dv (l + 1 + 1) M) :
    ∃ c t, l + 1 + 1 = c * (8 * 2 ^ s) + t ∧ (t = 1 ∨ t = 4 * 2 ^ s + 1) := by
  have hq2 : l + 1 + 1 ≠ 2 := fun e => by
    rw [e] at hdv
    match hdv with
    | ⟨w, hw⟩ => exact hodd w (by rw [hw]; lib_nat)
  have hdv' : Dv (l + 1 + 1) (x ^ (2 ^ (s + 1)) + 1) := by
    match hdv with
    | ⟨w, hw⟩ => exact ⟨2 * w, by rw [hM, hw]; lib_nat⟩
  have hxfull : Frobenius.pw (ring (l + 1)) (mk (l + 1) x) ((0 + 1 + 1) ^ (s + 1 + 1)) = (ring (l + 1)).one := by
    show Frobenius.pw (ring (l + 1)) (mk (l + 1) x) (2 ^ (s + 1 + 1)) = _
    rw [PrimeOneModQ.mk_pow, sq_pow]; exact Inf1mod24.sq_one l _ hdv'
  have hX1 : Frobenius.pw (ring (l + 1)) (mk (l + 1) x) ((0 + 1 + 1) ^ (s + 1)) ≠ (ring (l + 1)).one := by
    show Frobenius.pw (ring (l + 1)) (mk (l + 1) x) (2 ^ (s + 1)) ≠ _
    rw [PrimeOneModQ.mk_pow]; exact Inf1mod24.ne_one l _ hq2 hdv'
  match CycloPow.dvd_of_pow l hq 0 (s + 1) StrongMult1.two_prime _ hxfull hX1 with
  | ⟨k, hk⟩ =>
  have hk' : l + 1 + 1 = k * (4 * 2 ^ s) + 1 := by
    rw [hk]; show k * (2 ^ s * 2 * 2) + 1 = _; generalize 2 ^ s = R; lib_nat
  match par k with
  | ⟨j, hj⟩ =>
    cases hj with
    | inl h => exact ⟨j, 1, by rw [hk', h]; generalize 2 ^ s = R; lib_nat, Or.inl rfl⟩
    | inr h => exact ⟨j, 4 * 2 ^ s + 1, by rw [hk', h]; generalize 2 ^ s = R; lib_nat, Or.inr rfl⟩

/-- **Infinitely many primes p ≡ 2^(s+2) + 1 (mod 2^(s+3))**, written with R = 2^s: p = c·8R + 4R + 1. -/
theorem inf_2e1 (s B : Nat) : ∃ c, (∀ d, Dv d (c * (8 * 2 ^ s) + (4 * 2 ^ s + 1)) → d = 1 ∨ d = c * (8 * 2 ^ s) + (4 * 2 ^ s + 1))
    ∧ B < c * (8 * 2 ^ s) + (4 * 2 ^ s + 1) := by
  match oddf_sq B, pos_pow s with
  | ⟨C, hC⟩, ⟨R', hR⟩ =>
  have hx : 2 * (oddf B * oddf B) + 1 = 8 * (2 * C) + 3 := by rw [hC]; lib_nat
  match lte (2 * C) s with
  | ⟨u, hu⟩ =>
  have hM : (8 * (2 * C) + 3) ^ (2 ^ (s + 1)) + 1 = 2 * (u * (8 * 2 ^ s) + (4 * 2 ^ s + 1)) := by
    rw [hu]; generalize 2 ^ s = R; lib_nat
  have hodd : ∀ r, u * (8 * 2 ^ s) + (4 * 2 ^ s + 1) ≠ 2 * r := fun r e =>
    odd_not_dv2 (u * (4 * 2 ^ s) + 2 * 2 ^ s) r (by rw [show 2 * (u * (4 * 2 ^ s) + 2 * 2 ^ s) + 1 = u * (8 * 2 ^ s) + (4 * 2 ^ s + 1) by generalize 2 ^ s = R; lib_nat, e]; lib_nat)
  have hM' : 8 * 2 ^ s = (8 * R' + 7) + 1 := by rw [hR]; lib_nat
  have hA' : 4 * 2 ^ s + 1 = (4 * R' + 3) + 1 + 1 := by rw [hR]; lib_nat
  have hlt : (4 * R' + 3) + 1 + 1 < (8 * R' + 7) + 1 := Nat.succ_le_succ (by
    show 4 * R' + 3 + 1 + 1 ≤ 8 * R' + 7
    rw [show 8 * R' + 7 = (4 * R' + 3 + 1 + 1) + (4 * R' + 2) by lib_nat]; exact Nat.le_add_right _ _)
  match hasG (8 * R' + 7) (4 * R' + 3) (u * (8 * 2 ^ s) + (4 * 2 ^ s + 1)) hlt
      (fun l hq hdv => by
        match allowedG s _ _ l hM hodd hq hdv with
        | ⟨c, t, hc, ht⟩ => exact ⟨c, t, by rw [hc, hM'], by rw [← hA']; exact ht⟩)
      (u * (8 * 2 ^ s) + (4 * 2 ^ s + 1)) (u * (8 * 2 ^ s) + (4 * 2 ^ s + 1)) (Nat.le_refl _) ⟨1, by lib_nat⟩ ⟨u, by rw [hM', hA']⟩ with
  | ⟨q, hq, ⟨c, hc⟩, hqM⟩ =>
    have hc' : q = c * (8 * 2 ^ s) + (4 * 2 ^ s + 1) := by rw [hc, hM', hA']
    refine ⟨c, by rw [← hc']; exact hq, ?_⟩
    rw [← hc']
    cases Nat.lt_or_ge B q with
    | inl h => exact h
    | inr h =>
      exfalso
      have hq2k : q = 2 * (c * (4 * 2 ^ s) + 2 * 2 ^ s) + 1 := by rw [hc']; generalize 2 ^ s = R; lib_nat
      have hk : c * (4 * 2 ^ s) + 2 * 2 ^ s < B := by
        have h2 : c * (4 * 2 ^ s) + 2 * 2 ^ s < 2 * (c * (4 * 2 ^ s) + 2 * 2 ^ s) + 1 :=
          Nat.lt_succ_of_le (by rw [show 2 * (c * (4 * 2 ^ s) + 2 * 2 ^ s) = (c * (4 * 2 ^ s) + 2 * 2 ^ s) + (c * (4 * 2 ^ s) + 2 * 2 ^ s) by generalize c * (4 * 2 ^ s) + 2 * 2 ^ s = y; lib_nat]; exact Nat.le_add_left _ _)
        exact Nat.lt_of_lt_of_le h2 (by rw [← hq2k]; exact h)
      have hqO : Dv q (oddf B) := by rw [hq2k]; exact oddf_dv B _ hk
      match one_pow_dv (oddf B) (2 * oddf B) (2 ^ (s + 1)) with
      | ⟨Y, hY⟩ =>
      have hq2M : Dv q (oddf B * Y + 1 + 1) := by
        rw [← hY, show oddf B * (2 * oddf B) + 1 = 8 * (2 * C) + 3 by rw [← hx]; generalize oddf B = o; lib_nat, hM]
        match hqM with
        | ⟨w, hw⟩ => exact ⟨2 * w, by rw [hw]; lib_nat⟩
      have hqOY : Dv q (oddf B * Y) := Inf17mod24.dv_mulr _ _ _ hqO
      have hq' : q = (c * (8 * 2 ^ s) + 4 * 2 ^ s) + 1 := by rw [hc']; generalize 2 ^ s = R; lib_nat
      rw [hq'] at hqOY hq2M
      have h2 := dv_sub (c * (8 * 2 ^ s) + 4 * 2 ^ s) _ 2 hqOY (by rw [show oddf B * Y + 2 = oddf B * Y + 1 + 1 from rfl]; exact hq2M)
      have hge : c * (8 * 2 ^ s) + 4 * 2 ^ s = (c * (8 * R' + 8) + 4 * R' + 2) + 1 + 1 := by rw [hR]; lib_nat
      rw [hge] at h2
      cases StrongMult1.two_prime _ h2 with
      | inl e => exact Nat.noConfusion (Nat.succ.inj e)
      | inr e => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e))

end Inf2e1

#print axioms Inf2e1.pow_add'
#print axioms Inf2e1.two_pow
#print axioms Inf2e1.sq_pow
#print axioms Inf2e1.pos_pow
#print axioms Inf2e1.base_sq
#print axioms Inf2e1.step_sq
#print axioms Inf2e1.lte
#print axioms Inf2e1.one_pow_dv
#print axioms Inf2e1.uniq_remG
#print axioms Inf2e1.modG
#print axioms Inf2e1.cofactorG
#print axioms Inf2e1.hasG
#print axioms Inf2e1.allowedG
#print axioms Inf2e1.inf_2e1
