/-
  lang/Inf7mod8 — T43, cycle 128: infinitely many primes p ≡ 7 (mod 8).

  N = 8·(B!)² − 1 ≡ 7 (mod 8). For every prime factor q of N, 2·(2·B!)² ≡ 1, so 2 ≡ (4·B!)² is a square mod q and
  q ≡ ±1 (mod 8) (TwoSupp: 2 is not a square at 8m + 3, 8m + 5). A product of primes ≡ 1 (mod 8) is ≡ 1, so some factor is
  ≡ 7; and q ∤ B! gives q > B.
    uniq_rem8, cofactor8     residues mod 8
    allowed8                 q | N ⇒ q ≡ 1 or 7 (mod 8)
    has7                     a factor ≡ 7 (mod 8) of every divisor N ≡ 7 of N₀
    inf_7mod8                ∀ B, ∃ prime p = 8b + 7 > B
  With InfCycloPow (ℓ^e = 8) both residues ±1 mod 8 of the split primes of ℚ(√2) occur infinitely often.

  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import W1.lang.InfInert3
import W1.lang.TwoSupp

namespace Inf7mod8

open FTAChain ZMod LibInt InfSplit TwoSupp

theorem uniq_rem8 (x y r c : Nat) (hr : r < 8) (hc : c < 8) (h : x * 8 + r = y * 8 + c) : r = c := by
  have big : ∀ x y r c : Nat, r < 8 → x < y → x * 8 + r = y * 8 + c → False := fun x y r c hr hxy h => by
    have h1 : x * 8 + r < (x + 1) * 8 := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
    have h2 : (x + 1) * 8 ≤ y * 8 := Nat.mul_le_mul_right 8 hxy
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
      have e' : Int.ofNat x * 8 + Int.ofNat r = Int.ofNat x * 8 + Int.ofNat c := this
      calc Int.ofNat r = (Int.ofNat x * 8 + Int.ofNat r) - Int.ofNat x * 8 := by lib_int
        _ = Int.ofNat c := by rw [e']; lib_int

/-- residue of n mod 8 as a case split. -/
theorem mod8 (n : Nat) : ∃ a r, n = a * 8 + r ∧ r < 8 :=
  match div_exists 7 n with
  | ⟨a, r, k, hn, hr⟩ => ⟨a, r, hn, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [show (8 : Nat) = 7 + 1 from rfl, ← hr]; exact Nat.succ_le_succ (Nat.le_add_right r k))⟩

theorem cofactor8 (b N' a : Nat) (h : (b * 8 + 1) * N' = a * 8 + 7) : ∃ c, N' = c * 8 + 7 :=
  match mod8 N' with
  | ⟨c, r, hc, hr⟩ => by
    have e : (b * 8 + 1) * N' = (b * 8 * c + b * r + c) * 8 + r := by rw [hc]; lib_nat
    rw [e] at h
    exact ⟨c, by rw [hc, uniq_rem8 _ _ r 7 hr (Nat.lt_succ_self 7) h]⟩

/-- Every prime factor of N₀ = 8F² + 16F + 7 = 8(F + 1)² − 1 is ≡ 1 or 7 (mod 8). -/
theorem allowed8 (F l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hdv : Dv (l + 1 + 1) (8 * F * F + 16 * F + 7)) : ∃ b r, l + 1 + 1 = b * 8 + r ∧ (r = 1 ∨ r = 7) := by
  have hPr : Pr (l + 1 + 1) := ⟨⟨l, rfl⟩, hq⟩
  -- 2 is a square mod q: (4(F+1))² = 2 + 2 N₀
  have hsq : rem (l + 1 + 1) ((4 * (F + 1)) * (4 * (F + 1))) = rem (l + 1 + 1) 2 := by
    match hdv with
    | ⟨r, hr⟩ =>
      rw [show (4 * (F + 1)) * (4 * (F + 1)) = (2 * r) * (l + 1 + 1) + 2 by rw [show (2 * r) * (l + 1 + 1) = 2 * (r * (l + 1 + 1)) by lib_nat, ← hr]; lib_nat]
      exact rem_add_mul (l + 1) 2 (2 * r)
  have hodd : ∀ c, l + 1 + 1 = 2 * c → False := fun c hc => by
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨c, by rw [hc]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hdv
    match hdv with
    | ⟨r, hr⟩ => exact odd_not_dv2 (4 * F * F + 8 * F + 3) r (by rw [← hr]; lib_nat)
  match mod8 (l + 1 + 1) with
  | ⟨b, r, hb, hr⟩ =>
    match r, hr with
    | 0, _ => exact absurd hb (fun e => hodd (4 * b) (by rw [e]; lib_nat))
    | 1, _ => exact ⟨b, 1, hb, Or.inl rfl⟩
    | 2, _ => exact absurd hb (fun e => hodd (4 * b + 1) (by rw [e]; lib_nat))
    | 3, _ =>
      exfalso
      have e : (b + b) + ((b + b) + 1) + ((b + b) + ((b + b) + 1)) + 1 = l + 1 + 1 := by rw [hb]; lib_nat
      exact two_8m3 b (by rw [e]; exact hPr) ⟨4 * (F + 1), by rw [e]; exact hsq⟩
    | 4, _ => exact absurd hb (fun e => hodd (4 * b + 2) (by rw [e]; lib_nat))
    | 5, _ =>
      exfalso
      have e : (b + b + 1) + ((b + b + 1) + 0) + ((b + b + 1) + ((b + b + 1) + 0)) + 1 = l + 1 + 1 := by rw [hb]; lib_nat
      exact two_8m5 b (by rw [e]; exact hPr) ⟨4 * (F + 1), by rw [e]; exact hsq⟩
    | 6, _ => exact absurd hb (fun e => hodd (4 * b + 3) (by rw [e]; lib_nat))
    | 7, _ => exact ⟨b, 7, hb, Or.inr rfl⟩
    | r + 8, hr => exact absurd hr (fun h => Nat.lt_irrefl 8 (Nat.lt_of_le_of_lt (Nat.le_add_left 8 r) h))

/-- **A factor ≡ 7 (mod 8).** -/
theorem has7 (F : Nat) : ∀ G N, N ≤ G → Dv N (8 * F * F + 16 * F + 7) → (∃ a, N = a * 8 + 7) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ b, q = b * 8 + 7) ∧ Dv q N
  | 0, N, hN, _, ⟨a, ha⟩ => absurd (ha ▸ hN) (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hN, hN0, ⟨a, ha⟩ => by
    match lp_exists (a * 8 + 5) with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl
    match allowed8 F l hq (dv_trans _ _ _ hlN hN0) with
    | ⟨b, r, hb, hr⟩ =>
      cases hr with
      | inr h7 => exact ⟨l + 1 + 1, hq, ⟨b, by rw [hb, h7]⟩, hlN⟩
      | inl h1 =>
        match hlN with
        | ⟨N', hN'⟩ =>
        match cofactor8 b N' a (by rw [← h1, ← hb, ← ha, hN']; lib_nat) with
        | ⟨c, hc⟩ =>
        have hlt : N' ≤ G := by
          have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
          have h1' : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e]; exact hN))
        have hN'0 : Dv N' (8 * F * F + 16 * F + 7) := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
        match has7 F G N' hlt hN'0 ⟨c, hc⟩ with
        | ⟨q, hq', hq7, hqN⟩ => exact ⟨q, hq', hq7, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩

/-- **Infinitely many primes p ≡ 7 (mod 8).** -/
theorem inf_7mod8 (B : Nat) : ∃ b, (∀ d, Dv d (b * 8 + 7) → d = 1 ∨ d = b * 8 + 7) ∧ B < b * 8 + 7 := by
  match fac_pos B with
  | ⟨f, hf⟩ =>
  match has7 f (8 * f * f + 16 * f + 7) (8 * f * f + 16 * f + 7) (Nat.le_refl _) ⟨1, by lib_nat⟩ ⟨f * f + 2 * f, by lib_nat⟩ with
  | ⟨q, hq, ⟨b, hb⟩, hqN⟩ =>
    refine ⟨b, by rw [← hb]; exact hq, ?_⟩
    rw [← hb]
    cases Nat.lt_or_ge B q with
    | inl h => exact h
    | inr h =>
      exfalso
      match dv_fac B q (by rw [hb]; exact Nat.le_add_left 1 _) h with
      | ⟨r, hr⟩ =>
        have h8 : Dv q (8 * f * f + 16 * f + 7 + 1) := ⟨8 * r * (f + 1), by
          rw [show 8 * f * f + 16 * f + 7 + 1 = 8 * (f + 1) * (f + 1) by lib_nat, ← hf, hr]; lib_nat⟩
        have hq2 : q = (b * 8 + 6) + 1 := hb
        rw [hq2] at hqN h8
        exact dv_one_absurd (b * 8 + 5) (dv_sub (b * 8 + 6) _ 1 hqN h8)

end Inf7mod8

#print axioms Inf7mod8.uniq_rem8
#print axioms Inf7mod8.mod8
#print axioms Inf7mod8.cofactor8
#print axioms Inf7mod8.allowed8
#print axioms Inf7mod8.has7
#print axioms Inf7mod8.inf_7mod8
