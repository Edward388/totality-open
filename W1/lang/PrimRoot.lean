/-
  lang/PrimRoot — T43, cycle 33: 𝔽_p^× is cyclic, and Artin reciprocity for every cyclotomic field ℚ(ζ_N).

  p = J + 2 prime, ℤ/p = ring (J + 1), orders as in lang/OrdMul (Ord x m: x^m = 1 and m divides every r with x^r = 1).
    extract          n ≥ 1, ℓ prime ⇒ n = ℓ^e n' with ℓ ∤ n'
    coprime_pow      ℓ ∤ n' (n' ≥ 1) ⇒ ℓ^(s+1) and n' are coprime
    ord_of_dvd       every n | p − 1 is the order of some element  (prime powers by OrdMul.ord_prime_pow, glued by
                     OrdMul.ord_mul_coprime, strong induction on n)
    primitive_root   some g has order p − 1: 𝔽_p^× is cyclic
    cyclo_N          for N ≥ 1: 𝔽_p has an element of order N  ⇔  N | p − 1
  So p splits completely in ℚ(ζ_N) (p ∤ N) exactly when p ≡ 1 (mod N): the Frobenius of p in
  Gal(ℚ(ζ_N)/ℚ) = (ℤ/N)^× is trivial iff p ≡ 1 — GL1 reciprocity (Kronecker–Weber side) for all cyclotomic fields.

  Lean 4 core only, proofs by hand (lib/Gcd from lib_shared), no axioms.
-/
import W1.lang.OrdMul

namespace PrimRoot

open FTAChain ZMod TwoPower Order PrimeOneModQ PrimePowerOne OrdMul

theorem dvd_of_dv {d f : Nat} (h : Dv d f) : d ∣ f := dv_to_dvd h

theorem dv_of_dvd {d f : Nat} (h : d ∣ f) : Dv d f :=
  match h with
  | ⟨c, e⟩ => ⟨c, by rw [e, nmul_comm]⟩

/-- **ℓ-part.** -/
theorem extract (l : Nat) : ∀ F n, n ≤ F → 1 ≤ n →
    ∃ e n', n = (l + 1 + 1) ^ e * n' ∧ ¬ ((l + 1 + 1) ∣ n')
  | 0, n, hF, h1 => absurd (Nat.le_trans h1 hF) (Nat.not_succ_le_zero 0)
  | F + 1, n, hF, h1 =>
    match dv_dec (l + 1) n with
    | Or.inr hnd => ⟨0, n, by rw [Nat.pow_zero, Nat.one_mul], fun h => hnd (dv_of_dvd h)⟩
    | Or.inl ⟨q, hq⟩ => by
      -- n = q ℓ, 1 ≤ q < n
      have hq1 : 1 ≤ q := by
        cases q with
        | zero => rw [hq, Nat.zero_mul] at h1; exact absurd h1 (Nat.not_succ_le_zero 0)
        | succ q' => exact Nat.succ_le_succ (Nat.zero_le _)
      have hlt : q < n := by
        rw [hq]
        have a : q * 2 ≤ q * (l + 1 + 1) := Nat.mul_le_mul_left q (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le l)))
        have b : q < q * 2 := by
          rw [Nat.mul_two]
          exact Nat.lt_add_of_pos_right hq1
        exact Nat.lt_of_lt_of_le b a
      match extract l F q (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hF)) hq1 with
      | ⟨e, n', he, hn'⟩ =>
        refine ⟨e + 1, n', ?_, hn'⟩
        rw [hq, he, Nat.pow_succ, nmul_assoc, nmul_assoc, nmul_comm n' (l + 1 + 1)]

theorem coprime_pow (l s n' : Nat) (hl : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hn1 : 1 ≤ n') (hn : ¬ ((l + 1 + 1) ∣ n')) :
    ∀ d, d ∣ (l + 1 + 1) ^ (s + 1) → d ∣ n' → d = 1
  | 0, _, h2 => by
    match h2 with
    | ⟨c, e⟩ => rw [e, Nat.zero_mul] at hn1; exact absurd hn1 (Nat.not_succ_le_zero 0)
  | 1, _, _ => rfl
  | k + 2, h1, h2 => by
    exfalso
    match lp_exists k with
    | ⟨r, hr, hmin⟩ =>
      have hrp := lp_prime _ r hr hmin
      have hr1 : Dv (r + 1 + 1) ((l + 1 + 1) ^ (s + 1)) := dv_trans _ _ _ hr (dv_of_dvd h1)
      have := prime_dvd_pow r l hrp hl (s + 1) hr1
      apply hn
      rw [← this]
      exact LibGcd.dvd_trans' (dvd_of_dv hr) h2

variable (J : Nat)

theorem ord_one : Ord (ring (J + 1)) (ring (J + 1)).one 1 :=
  ⟨pwone (ring (J + 1)) 1, fun r _ => LibGcd.one_dvd' r⟩

/-- **Every divisor of p − 1 is an order.** -/
theorem ord_of_dvd (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) :
    ∀ F n, n ≤ F → n ∣ J + 1 → ∃ g : Zp (J + 1), Ord (ring (J + 1)) g n
  | _, 0, _, h => by
    match h with
    | ⟨c, e⟩ => exact absurd (e.trans (Nat.zero_mul c)) (fun e' => Nat.noConfusion e')
  | _, 1, _, _ => ⟨(ring (J + 1)).one, ord_one J⟩
  | 0, k + 2, hF, _ => absurd hF (Nat.not_succ_le_zero _)
  | F + 1, k + 2, hF, hd => by
    match lp_exists k with
    | ⟨l, hl, hmin⟩ =>
      have hlp := lp_prime _ l hl hmin
      match extract l (k + 2) (k + 2) (Nat.le_refl _) (Nat.succ_le_succ (Nat.zero_le _)) with
      | ⟨0, n', he, hn'⟩ =>
        exfalso; apply hn'
        rw [Nat.pow_zero, Nat.one_mul] at he
        rw [← he]; exact dvd_of_dv hl
      | ⟨s + 1, n', he, hn'⟩ =>
        have hn1 : 1 ≤ n' := by
          cases n' with
          | zero => rw [Nat.mul_zero] at he; exact absurd he (fun e => Nat.noConfusion e)
          | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hP2 : 2 ≤ (l + 1 + 1) ^ (s + 1) := by
          rw [Nat.pow_succ]
          have hp1 : 1 ≤ (l + 1 + 1) ^ s := match pow_succ_form (l + 1) s with
            | ⟨r, hr⟩ => by rw [hr]; exact Nat.succ_le_succ (Nat.zero_le r)
          have := Nat.mul_le_mul hp1
            (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le l)))
          rw [Nat.one_mul] at this
          exact this
        have hlt : n' < k + 2 := by
          rw [he]
          have a : 2 * n' ≤ (l + 1 + 1) ^ (s + 1) * n' := Nat.mul_le_mul_right n' hP2
          have b : n' < 2 * n' := by
            rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hn1
          exact Nat.lt_of_lt_of_le b a
        have hPd : (l + 1 + 1) ^ (s + 1) ∣ J + 1 := LibGcd.dvd_trans' ⟨n', he⟩ hd
        have hnd : n' ∣ J + 1 :=
          LibGcd.dvd_trans' ⟨(l + 1 + 1) ^ (s + 1), by rw [he, Nat.mul_comm]⟩ hd
        match ord_prime_pow J hpr l s hlp (dv_of_dvd hPd),
          ord_of_dvd hpr F n' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hF)) hnd with
        | ⟨y, hy⟩, ⟨z, hz⟩ =>
          refine ⟨(ring (J + 1)).mul y z, ?_⟩
          rw [he]
          exact ord_mul_coprime (ring (J + 1)) y z _ _ hy hz (coprime_pow l s n' hlp hn1 hn')

/-- **𝔽_p^× is cyclic.** -/
theorem primitive_root (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) :
    ∃ g : Zp (J + 1), Ord (ring (J + 1)) g (J + 1) :=
  ord_of_dvd J hpr (J + 1) (J + 1) (Nat.le_refl _) (LibGcd.dvd_refl' _)

/-- **Reciprocity for ℚ(ζ_N)**: an element of order N exists iff N | p − 1. -/
theorem cyclo_N (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (N : Nat) :
    (∃ y : Zp (J + 1), Ord (ring (J + 1)) y (N + 1)) ↔ (N + 1) ∣ J + 1 :=
  ⟨fun ⟨y, hy⟩ => by
    have hy0 : y ≠ (ring (J + 1)).zero := fun e => by
      have h := hy.1
      rw [e] at h
      exact PowerSum.one_ne_zero' J (h.symm.trans (HasseCM.pw_zero_succ (ring (J + 1)) N))
    exact hy.2 _ (unit_pow J hpr y hy0),
   fun hd => ord_of_dvd J hpr (N + 1) (N + 1) (Nat.le_refl _) hd⟩

end PrimRoot

#print axioms PrimRoot.dvd_of_dv
#print axioms PrimRoot.dv_of_dvd
#print axioms PrimRoot.extract
#print axioms PrimRoot.coprime_pow
#print axioms PrimRoot.ord_one
#print axioms PrimRoot.ord_of_dvd
#print axioms PrimRoot.primitive_root
#print axioms PrimRoot.cyclo_N
