/-
  lang/Nine9c — T43, cycle 398: **infinitely many primes p ≡ 8 (mod 9)** (Euclid-type, via f(X) = X³ − 3X + 1).

  g(X) = −f(−X) = X³ − 3X − 1. For j = 9·F + 7 with B! = F + 1, n = j + 2 = 9·B! and N₀ = g(n) = j³ + 6j² + 9j + 1 ≡ 8 (mod 9).
  Every prime factor q of N₀ is odd and −n is a root of f mod q, so (Nine9b.root9) 9 | q − 1, 9 | q + 1 or q = 3; q = 3 is
  impossible (N₀ ≡ 2 mod 3). A product of primes ≡ 1 (mod 9) is ≡ 1, so N₀ has a prime factor ≡ 8; it does not divide n.
    uniq_rem, mod9, cofactor9   residues
    three_zero                  3 = 0 in 𝔽_q (q = 2m + 3) ⟹ q = 3
    allowed9                    q prime, q | N, N + (3n + 1) = n³  ⟹  q ≡ 1, q ≡ 8 (mod 9) or q = 3
    has8                        a prime factor ≡ 8 (mod 9) of every divisor N ≡ 8 of N₀ ≡ 8
    inf_8mod9                   ∀ B, ∃ prime p = 9b + 8 > B
  Lean 4 core only, proofs by hand (lib_ring, lib_nat, lib_int), no axioms.
-/
import W1.lang.Nine9b
import W1.lang.Fp2Sqrt
import W1.lang.PrimeOneModQ
import W1.lang.TwoPower
import W1.lang.Inf7mod8

namespace Nine

open FTAChain ZMod LibInt InfSplit

theorem uniq_rem (d x y r c : Nat) (hr : r < d) (hc : c < d) (h : x * d + r = y * d + c) : r = c := by
  have big : ∀ x y r c : Nat, r < d → x < y → x * d + r = y * d + c → False := fun x y r c hr hxy h => by
    have h1 : x * d + r < (x + 1) * d := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
    have h2 : (x + 1) * d ≤ y * d := Nat.mul_le_mul_right d hxy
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
      have e' : Int.ofNat x * Int.ofNat d + Int.ofNat r = Int.ofNat x * Int.ofNat d + Int.ofNat c := this
      calc Int.ofNat r = (Int.ofNat x * Int.ofNat d + Int.ofNat r) - Int.ofNat x * Int.ofNat d := by lib_int
        _ = Int.ofNat c := by rw [e']; lib_int

theorem mod9 (n : Nat) : ∃ a r, n = a * 9 + r ∧ r < 9 :=
  match div_exists 8 n with
  | ⟨a, r, k, hn, hr⟩ => ⟨a, r, hn, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [show (9 : Nat) = 8 + 1 from rfl, ← hr]; exact Nat.succ_le_succ (Nat.le_add_right r k))⟩

theorem cofactor9 (b N' a : Nat) (h : (b * 9 + 1) * N' = a * 9 + 8) : ∃ c, N' = c * 9 + 8 :=
  match mod9 N' with
  | ⟨c, r, hc, hr⟩ => by
    have e : (b * 9 + 1) * N' = (b * 9 * c + b * r + c) * 9 + r := by rw [hc]; lib_nat
    rw [e] at h
    exact ⟨c, by rw [hc, uniq_rem 9 _ _ r 8 hr (Nat.lt_succ_self 8) h]⟩

theorem three_zero (m : Nat) (h : three m = (ring (2 * m + 1 + 1)).zero) : 2 * m + 1 + 1 + 1 = 3 := by
  have e : three m = mk (2 * m + 1 + 1) 3 := by
    rw [show mk (2 * m + 1 + 1) 3 = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one by
      rw [show (ring (2 * m + 1 + 1)).zero = mk (2 * m + 1 + 1) 0 from rfl, TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one]]
    unfold three; lib_ring
  rw [e] at h
  have h0 : md (2 * m + 1 + 1) 3 = 0 := congrArg Subtype.val h
  match m, h0 with
  | 0, _ => rfl
  | k + 1, h0 =>
    rw [md_small _ 3 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (by
      show 4 ≤ 2 * (k + 1) + 1 + 1 + 1
      exact Nat.le_trans (Nat.le_add_left 4 (2 * k + 1)) (Nat.le_of_eq (by lib_nat))))] at h0
    exact Nat.noConfusion h0

theorem allowed9 (n N l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hN : N + (n + n + n + 1) = n * n * n) (hdv : Dv (l + 1 + 1) N) :
    (∃ a, l + 1 + 1 = a * 9 + 1) ∨ (∃ a, l + 1 + 1 = a * 9 + 8) ∨ l + 1 + 1 = 3 := by
  rcases EveryPrime.nat_even_odd l with ⟨j, hj⟩ | ⟨m, hm⟩
  · exfalso
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨j + 1, by rw [hj]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hdv
    obtain ⟨r, hr⟩ := hdv
    rw [hr] at hN
    rcases EveryPrime.nat_even_odd n with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [hi] at hN
      exact odd_not_dv2 (r + 3 * i) (4 * i * i * i) (by rw [show (4 * i * i * i) * 2 = 2 * i * (2 * i) * (2 * i) by lib_nat, ← hN]; lib_nat)
    · rw [hi] at hN
      exact odd_not_dv2 (4 * i * i * i + 6 * i * i + 3 * i) (r + 3 * i + 2) (by
        rw [show 2 * (4 * i * i * i + 6 * i * i + 3 * i) + 1 = (2 * i + 1) * (2 * i + 1) * (2 * i + 1) by lib_nat, ← hN]; lib_nat)
  · subst hm
    have hx : Nine.fr m ((ring (2 * m + 1 + 1)).neg (mk (2 * m + 1 + 1) n)) = (ring (2 * m + 1 + 1)).zero := by
      have h1 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (mk (2 * m + 1 + 1) n) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n) = mk (2 * m + 1 + 1) (n * n * n) := by
        rw [TwoPower.mk_mul, TwoPower.mk_mul]
      have h2 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (mk (2 * m + 1 + 1) n) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) (ring (2 * m + 1 + 1)).one = mk (2 * m + 1 + 1) (n + n + n + 1) := by
        rw [PrimeOneModQ.mk_add, PrimeOneModQ.mk_add, TwoPower.mk_add_one]
      have h0 : mk (2 * m + 1 + 1) N = (ring (2 * m + 1 + 1)).zero := Subtype.ext (by
        show md (2 * m + 1 + 1) N = md (2 * m + 1 + 1) 0
        rw [dv_md_zero _ N hdv]; rfl)
      have h3 : (ring (2 * m + 1 + 1)).add (mk (2 * m + 1 + 1) N) (mk (2 * m + 1 + 1) (n + n + n + 1)) = mk (2 * m + 1 + 1) (n * n * n) := by
        rw [PrimeOneModQ.mk_add, hN]
      rw [h0, ← h1, ← h2] at h3
      unfold Nine.fr
      generalize mk (2 * m + 1 + 1) n = x at h3
      calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x x) x) (ring (2 * m + 1 + 1)).one))) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x x) x) (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x x) x) (ring (2 * m + 1 + 1)).one))) := by rw [h3]
        _ = (ring (2 * m + 1 + 1)).zero := by lib_ring
    rcases root9 m hq (Fp2Sqrt.two_ne m) _ hx with ⟨a, ha⟩ | ⟨a, ha⟩ | h3
    · exact Or.inl ⟨a, by rw [← ha]⟩
    · match a, ha with
      | 0, ha => exact absurd ha (fun h' => Nat.noConfusion h')
      | a + 1, ha => exact Or.inr (Or.inl ⟨a, Nat.succ.inj (by show 2 * m + 1 + 1 + 1 + 1 = a * 9 + 8 + 1; rw [ha, Nat.succ_mul])⟩)
    · exact Or.inr (Or.inr (three_zero m h3))

/-- **A prime factor ≡ 8 (mod 9).** -/
theorem has8 (n N0 : Nat) (hN : N0 + (n + n + n + 1) = n * n * n) (h8 : ∃ c, N0 = c * 9 + 8) :
    ∀ G N, N ≤ G → Dv N N0 → (∃ a, N = a * 9 + 8) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ b, q = b * 9 + 8) ∧ Dv q N
  | 0, N, hN', _, ⟨a, ha⟩ => absurd (ha ▸ hN') (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hNG, hN0, ⟨a, ha⟩ => by
    match lp_exists (a * 9 + 6) with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl
    have hlN0 := dv_trans _ _ _ hlN hN0
    rcases allowed9 n N0 l hq hN hlN0 with ⟨b, hb⟩ | ⟨b, hb⟩ | h3
    · match hlN with
      | ⟨N', hN'⟩ =>
      match cofactor9 b N' a (by rw [← hb, ← ha, hN']; lib_nat) with
      | ⟨c, hc⟩ =>
      have hlt : N' ≤ G := by
        have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
        have h1' : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
        exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e]; exact hNG))
      have hN'0 : Dv N' N0 := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
      match has8 n N0 hN h8 G N' hlt hN'0 ⟨c, hc⟩ with
      | ⟨q, hq', hq8, hqN⟩ => exact ⟨q, hq', hq8, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩
    · exact ⟨l + 1 + 1, hq, ⟨b, hb⟩, hlN⟩
    · exfalso
      obtain ⟨c, hc⟩ := h8
      obtain ⟨r, hr⟩ := hlN0
      rw [h3] at hr
      exact absurd (uniq_rem 3 (3 * c + 2) r 2 0 (Nat.lt_succ_self 2) (Nat.zero_lt_succ 2)
        (by rw [show (3 * c + 2) * 3 + 2 = c * 9 + 8 by lib_nat, ← hc, hr]; rfl)) (fun h' => Nat.noConfusion h')

/-- **Infinitely many primes p ≡ 8 (mod 9).** -/
theorem inf_8mod9 (B : Nat) : ∃ b, (∀ d, Dv d (b * 9 + 8) → d = 1 ∨ d = b * 9 + 8) ∧ B < b * 9 + 8 := by
  match fac_pos B with
  | ⟨f, hf⟩ =>
  have hN : (9 * f + 7) * (9 * f + 7) * (9 * f + 7) + 6 * ((9 * f + 7) * (9 * f + 7)) + 9 * (9 * f + 7) + 1
      + ((9 * f + 7 + 2) + (9 * f + 7 + 2) + (9 * f + 7 + 2) + 1) = (9 * f + 7 + 2) * (9 * f + 7 + 2) * (9 * f + 7 + 2) := by
    generalize 9 * f + 7 = j; lib_nat
  have h8 : ∃ c, (9 * f + 7) * (9 * f + 7) * (9 * f + 7) + 6 * ((9 * f + 7) * (9 * f + 7)) + 9 * (9 * f + 7) + 1 = c * 9 + 8 := by
    have e1 : (9 * f + 7) * (9 * f + 7) = 9 * (9 * f * f + 14 * f + 5) + 4 := by lib_nat
    have e2 : (9 * f + 7) * (9 * f + 7) * (9 * f + 7) = 9 * (9 * (9 * f * f + 14 * f + 5) * f + 7 * (9 * f * f + 14 * f + 5) + 4 * f + 3) + 1 := by
      rw [e1]; generalize 9 * f * f + 14 * f + 5 = u; lib_nat
    rw [e2, e1]
    exact ⟨9 * (9 * f * f + 14 * f + 5) * f + 7 * (9 * f * f + 14 * f + 5) + 4 * f + 3 + 6 * (9 * f * f + 14 * f + 5) + (9 * f + 7) + 2, by
      generalize 9 * (9 * f * f + 14 * f + 5) * f + 7 * (9 * f * f + 14 * f + 5) + 4 * f + 3 = v
      generalize 9 * f * f + 14 * f + 5 = u
      generalize 9 * f + 7 = j; lib_nat⟩
  obtain ⟨N0, hN0⟩ : ∃ N0, N0 = (9 * f + 7) * (9 * f + 7) * (9 * f + 7) + 6 * ((9 * f + 7) * (9 * f + 7)) + 9 * (9 * f + 7) + 1 := ⟨_, rfl⟩
  rw [← hN0] at hN h8
  match h8 with
  | ⟨c, hc⟩ =>
  match has8 (9 * f + 7 + 2) N0 hN ⟨c, hc⟩ N0 N0 (Nat.le_refl _) (dv_refl _) ⟨c, hc⟩ with
  | ⟨q, hq, ⟨b, hb⟩, hqN⟩ =>
    refine ⟨b, by rw [← hb]; exact hq, ?_⟩
    rw [← hb]
    cases Nat.lt_or_ge B q with
    | inl h => exact h
    | inr h =>
      exfalso
      match dv_fac B q (by rw [hb]; exact Nat.le_add_left 1 _) h with
      | ⟨r, hr⟩ =>
        have hn : Dv q (9 * f + 7 + 2) := ⟨9 * r, by
          rw [show 9 * f + 7 + 2 = 9 * (f + 1) by lib_nat, ← hf, hr]; lib_nat⟩
        obtain ⟨s, hs⟩ := hn
        have hq1 : q = (b * 9 + 7) + 1 := hb
        rw [hq1] at hqN hs
        have hsum : Dv (b * 9 + 7 + 1) (N0 + ((9 * f + 7 + 2) + (9 * f + 7 + 2) + (9 * f + 7 + 2) + 1)) := by
          rw [hN, hs]; exact ⟨s * (b * 9 + 7 + 1) * s * (b * 9 + 7 + 1) * s, by generalize b * 9 + 7 + 1 = q; lib_nat⟩
        have h1 := dv_sub (b * 9 + 7) _ _ hqN hsum
        have h2 : Dv (b * 9 + 7 + 1) ((9 * f + 7 + 2) + (9 * f + 7 + 2) + (9 * f + 7 + 2)) := ⟨s + s + s, by rw [hs]; lib_nat⟩
        exact dv_one_absurd (b * 9 + 6) (dv_sub (b * 9 + 7) _ 1 h2 h1)

end Nine

#print axioms Nine.uniq_rem
#print axioms Nine.mod9
#print axioms Nine.cofactor9
#print axioms Nine.three_zero
#print axioms Nine.allowed9
#print axioms Nine.has8
#print axioms Nine.inf_8mod9
