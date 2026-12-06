/-
  lang/Inf17mod24 — T43, cycle 210: infinitely many primes p ≡ 17 (mod 24).

  m = Π_{k<B} (3k + 1)(3k + 2) (every number prime to 3 below 3B), m² ≡ 1 (mod 3), x = 2m, N = x⁴ + 1 ≡ 17 (mod 24).
  Every prime factor q of N has x⁴ = −1 ≠ 1, x⁸ = 1 in 𝔽_q, so 8 | q − 1 (CycloPow.dvd_of_pow); q ≠ 3·(8a + 3), so q ≡ 1 or 17
  (mod 24). The product is ≡ 17, so some factor is ≡ 17 (descent has_gen, written once for every class a with a factor set {1, a}).
  q = 3(8c + 5) + 2 ≤ B would divide m, hence x⁴, hence 1.
    m3, m3_sq, dv_mulr, m3_dv, cofactor_gen, has_gen, allowed17, n17, dv_pow4, inf_17mod24
  The class 17 mod 24: split in ℚ(ζ₈), inert in ℚ(√−3).

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.Inf1mod24
import W1.lang.Inf7mod24
import W1.lang.Inf13mod24

namespace Inf17mod24

open FTAChain ZMod InfSplit

/-- product of the numbers prime to 3 below 3B. -/
def m3 : Nat → Nat
  | 0 => 1
  | k + 1 => m3 k * ((3 * k + 1) * (3 * k + 2))

theorem m3_sq : ∀ B, ∃ C, m3 B * m3 B = 3 * C + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    match m3_sq k with
    | ⟨C, hC⟩ =>
      have hP : (3 * k + 1) * (3 * k + 2) = 3 * (3 * k * k + 3 * k) + 2 := by lib_nat
      have e1 : m3 (k + 1) * m3 (k + 1) = (m3 k * m3 k) * (((3 * k + 1) * (3 * k + 2)) * ((3 * k + 1) * (3 * k + 2))) := by
        show (m3 k * ((3 * k + 1) * (3 * k + 2))) * (m3 k * ((3 * k + 1) * (3 * k + 2))) = _
        lib_nat
      have sq : ∀ A : Nat, (3 * A + 2) * (3 * A + 2) = 3 * (3 * A * A + 4 * A + 1) + 1 := fun A => by lib_nat
      have pr : ∀ C E : Nat, (3 * C + 1) * (3 * E + 1) = 3 * (3 * C * E + C + E) + 1 := fun C E => by lib_nat
      rw [e1, hC, hP, sq]
      exact ⟨_, pr _ _⟩

theorem dv_mulr (d n c : Nat) (h : Dv d n) : Dv d (n * c) :=
  match h with
  | ⟨w, hw⟩ => ⟨w * c, by rw [hw]; lib_nat⟩

theorem m3_dv : ∀ B k, k < B → Dv (3 * k + 2) (m3 B)
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | B + 1, k, h => by
    show Dv (3 * k + 2) (m3 B * ((3 * B + 1) * (3 * B + 2)))
    cases Nat.lt_or_ge k B with
    | inl hk => exact dv_mulr _ _ _ (m3_dv B k hk)
    | inr hk =>
      have e : k = B := Nat.le_antisymm (Nat.le_of_succ_le_succ h) hk
      rw [e]
      exact ⟨m3 B * (3 * B + 1), by lib_nat⟩

theorem cofactor_gen (a b N' e : Nat) (ha : a < 24) (h : (b * 24 + 1) * N' = e * 24 + a) : ∃ c, N' = c * 24 + a :=
  match Inf13mod24.mod24n N' with
  | ⟨c, r, hc, hr⟩ => by
    have e' : (b * 24 + 1) * N' = (b * 24 * c + b * r + c) * 24 + r := by rw [hc]; lib_nat
    rw [e'] at h
    exact ⟨c, by rw [hc, Inf13mod24.uniq_rem24 _ _ r a hr ha h]⟩

/-- **Descent.** If every prime factor of N₀ is ≡ 1 or a (mod 24), a divisor N ≡ a has a prime factor ≡ a. -/
theorem has_gen (a' N0 : Nat) (ha : a' + 1 + 1 < 24)
    (hall : ∀ l, (∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) → Dv (l + 1 + 1) N0 →
      ∃ c t, l + 1 + 1 = c * 24 + t ∧ (t = 1 ∨ t = a' + 1 + 1)) :
    ∀ G N, N ≤ G → Dv N N0 → (∃ e, N = e * 24 + (a' + 1 + 1)) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ c, q = c * 24 + (a' + 1 + 1)) ∧ Dv q N
  | 0, N, hN, _, ⟨e, he⟩ => absurd (he ▸ hN) (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hN, hN0, ⟨e, he⟩ => by
    match lp_exists (e * 24 + a') with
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
        match cofactor_gen (a' + 1 + 1) c N' e ha (by rw [← he, hN', hc, h1]; lib_nat) with
        | ⟨d, hd⟩ =>
        have hlt : N' ≤ G := by
          have e' : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
          have h1' : 1 ≤ N' * (l + 1) := by rw [hd]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e']; exact hN))
        have hN'0 : Dv N' N0 := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
        match has_gen a' N0 ha hall G N' hlt hN'0 ⟨d, hd⟩ with
        | ⟨q, hq', hqa, hqN⟩ => exact ⟨q, hq', hqa, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩

/-- prime factors of (2m)⁴ + 1 are ≡ 1 or 17 (mod 24). -/
theorem allowed17 (m l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hdv : Dv (l + 1 + 1) ((2 * m) ^ 4 + 1)) : ∃ c t, l + 1 + 1 = c * 24 + t ∧ (t = 1 ∨ t = 17) := by
  have hodd : l + 1 + 1 ≠ 2 := fun e => by
    rw [e] at hdv
    match hdv with
    | ⟨w, hw⟩ =>
      exact odd_not_dv2 (8 * m * m * m * m) w (by rw [← hw]; show _ = 1 * (2 * m) * (2 * m) * (2 * m) * (2 * m) + 1; lib_nat)
  have hxfull : Frobenius.pw (ring (l + 1)) (mk (l + 1) (2 * m)) ((0 + 1 + 1) ^ (2 + 1)) = (ring (l + 1)).one := by
    show Frobenius.pw (ring (l + 1)) (mk (l + 1) (2 * m)) 8 = _
    rw [PrimeOneModQ.mk_pow, Inf1mod24.pow8]; exact Inf1mod24.sq_one l _ hdv
  have hX1 : Frobenius.pw (ring (l + 1)) (mk (l + 1) (2 * m)) ((0 + 1 + 1) ^ 2) ≠ (ring (l + 1)).one := by
    show Frobenius.pw (ring (l + 1)) (mk (l + 1) (2 * m)) 4 ≠ _
    rw [PrimeOneModQ.mk_pow]; exact Inf1mod24.ne_one l _ hodd hdv
  match CycloPow.dvd_of_pow l hq 0 2 StrongMult1.two_prime _ hxfull hX1 with
  | ⟨k, hk⟩ =>
  have hk8 : l + 1 + 1 = k * 8 + 1 := by rw [hk]
  match Inf7mod24.mod3 k with
  | ⟨a, r, hr, hr3⟩ =>
    match r, hr3 with
    | 0, _ => exact ⟨a, 1, by rw [hk8, hr]; lib_nat, Or.inl rfl⟩
    | 1, _ =>
      exfalso
      have e9 : l + 1 + 1 = (8 * a + 3) * 3 := by rw [hk8, hr]; lib_nat
      cases hq 3 ⟨8 * a + 3, e9⟩ with
      | inl h => exact Nat.noConfusion (Nat.succ.inj h)
      | inr h =>
        have h' : 3 = a * 24 + 9 := by rw [h, e9]; lib_nat
        exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h')))
    | 2, _ => exact ⟨a, 17, by rw [hk8, hr]; lib_nat, Or.inr rfl⟩
    | r + 3, hr3 => exact absurd hr3 (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 r) h))

/-- m² = 3C + 1 ⟹ (2m)⁴ + 1 ≡ 17 (mod 24). -/
theorem n17 (m C : Nat) (h : m * m = 3 * C + 1) : (2 * m) ^ 4 + 1 = (6 * C * C + 4 * C) * 24 + 17 := by
  have e : (2 * m) ^ 4 + 1 = 16 * (m * m) * (m * m) + 1 := by
    show 1 * (2 * m) * (2 * m) * (2 * m) * (2 * m) + 1 = _
    lib_nat
  rw [e, h]; lib_nat

/-- q = 3(8c + 5) + 2 | M ⟹ q | (2M)⁴. -/
theorem dv_pow4 (M r c : Nat) (hr : M = r * (3 * (8 * c + 5) + 2)) : Dv (c * 24 + 17) ((2 * M) ^ 4) := by
  have e1 : 3 * (8 * c + 5) + 2 = c * 24 + 17 := by lib_nat
  rw [e1] at hr
  generalize c * 24 + 17 = Q at hr ⊢
  exact ⟨16 * r * M * M * M, by
    show 1 * (2 * M) * (2 * M) * (2 * M) * (2 * M) = _
    have e2 : 1 * (2 * M) * (2 * M) * (2 * M) * (2 * M) = 16 * M * M * M * M := by lib_nat
    rw [e2]
    have e3 : 16 * M * M * M * M = 16 * (r * Q) * M * M * M := congrArg (fun t => 16 * t * M * M * M) hr
    rw [e3]; lib_nat⟩

/-- **Infinitely many primes p ≡ 17 (mod 24).** -/
theorem inf_17mod24 (B : Nat) : ∃ c, (∀ d, Dv d (c * 24 + 17) → d = 1 ∨ d = c * 24 + 17) ∧ B < c * 24 + 17 := by
  match m3_sq B with
  | ⟨C, hC⟩ =>
  match has_gen 15 ((2 * m3 B) ^ 4 + 1) (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt
      (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 17))))))) (fun l hq hdv => allowed17 (m3 B) l hq hdv)
      _ _ (Nat.le_refl _) ⟨1, (Nat.one_mul _).symm⟩ ⟨_, n17 _ _ hC⟩ with
  | ⟨q, hq, ⟨c, hc⟩, hqN⟩ =>
    rw [hc] at hq hqN
    refine ⟨c, hq, ?_⟩
    cases Nat.lt_or_ge B (c * 24 + 17) with
    | inl h => exact h
    | inr h =>
      exfalso
      have hk : 8 * c + 5 < B := Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by rw [show c * 24 + 17 = (8 * c + 5 + 1) + (16 * c + 11) by lib_nat]; exact Nat.le_add_right _ _)) h
      match m3_dv B (8 * c + 5) hk with
      | ⟨r, hr⟩ =>
        have h1 : Dv (c * 24 + 17) ((2 * m3 B) ^ 4) := dv_pow4 (m3 B) r c hr
        exact dv_one_absurd (c * 24 + 15) (dv_sub (c * 24 + 16) _ 1 h1 hqN)

end Inf17mod24

#print axioms Inf17mod24.m3
#print axioms Inf17mod24.m3_sq
#print axioms Inf17mod24.dv_mulr
#print axioms Inf17mod24.m3_dv
#print axioms Inf17mod24.cofactor_gen
#print axioms Inf17mod24.has_gen
#print axioms Inf17mod24.allowed17
#print axioms Inf17mod24.n17
#print axioms Inf17mod24.dv_pow4
#print axioms Inf17mod24.inf_17mod24
