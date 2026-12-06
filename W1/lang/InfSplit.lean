/-
  lang/InfSplit — T43, cycle 123: infinitely many primes split in ℚ(i) (p ≡ 1 mod 4).

  For every bound B there is a prime p = 4k + 5 > B: a prime factor q of (2·B!)² + 1 has −1 = (2·B!)² a square mod q, so
  q ≡ 1 (mod 4) (GaussSplit.inert_three_mod_four), q is odd, and q > B (q ∤ B!).
    fac, dv_fac, fac_pos     B! and its divisors
    inf_split                ∀ B, ∃ k, 4k + 5 is prime and B < 4k + 5
  A special case of Dirichlet's theorem — the existence of the Chebotarev section (Recip1/Frobenius shell) for the split
  class of ℚ(i)/ℚ, so `read` is defined on it (the R8-gap of LANGLANDS_MAP for N = 4, split class).

  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import W1.lang.EveryPrime

namespace InfSplit

open FTAChain ZMod YMChain LibInt

def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

theorem fac_pos : ∀ B, ∃ f, fac B = f + 1
  | 0 => ⟨0, rfl⟩
  | B + 1 => match fac_pos B with
    | ⟨f, hf⟩ => ⟨B * f + B + f, by show (B + 1) * fac B = _; rw [hf]; lib_nat⟩

theorem dv_fac : ∀ B d, 1 ≤ d → d ≤ B → Dv d (fac B)
  | 0, _, h1, h2 => absurd (Nat.le_trans h1 h2) (Nat.not_succ_le_zero 0)
  | B + 1, d, h1, h2 => by
    cases Nat.lt_or_ge d (B + 1) with
    | inl h =>
      match dv_fac B d h1 (Nat.le_of_lt_succ h) with
      | ⟨q, hq⟩ => exact ⟨(B + 1) * q, by show (B + 1) * fac B = _; rw [hq]; lib_nat⟩
    | inr h =>
      have e : d = B + 1 := Nat.le_antisymm h2 h
      exact ⟨fac B, by rw [e]; show (B + 1) * fac B = fac B * (B + 1); lib_nat⟩

theorem odd_not_dv2 (x r : Nat) (h : 2 * x + 1 = r * 2) : False :=
  GaussInt.int_odd_ne_even (Int.ofNat x) (Int.ofNat r) (by
    have := congrArg Int.ofNat h
    show 2 * Int.ofNat x + 1 = 2 * Int.ofNat r
    rw [show (2 : Int) * Int.ofNat r = Int.ofNat r * 2 by lib_int]; exact this)

/-- **Infinitely many primes p ≡ 1 (mod 4).** -/
theorem inf_split (B : Nat) : ∃ k, (∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k + 1) + 1 + 1 + 1)
    ∧ B < 2 * (2 * k + 1) + 1 + 1 + 1 := by
  match fac_pos B with
  | ⟨f, hf⟩ =>
  have hn : (2 * fac B) * (2 * fac B) + 1 = (4 * f * f + 8 * f + 3) + 1 + 1 := by rw [hf]; lib_nat
  match lp_exists (4 * f * f + 8 * f + 3) with
  | ⟨l, hl, hmin⟩ =>
  have hq := lp_prime _ l hl hmin
  have hdiv : Dv (l + 1 + 1) ((2 * fac B) * (2 * fac B) + 1) := by rw [hn]; exact hl
  -- y² = −1 in ℤ/q
  have hy : (ring (l + 1)).mul (mk (l + 1) (2 * fac B)) (mk (l + 1) (2 * fac B)) = (ring (l + 1)).neg (ring (l + 1)).one := by
    apply DetChain.neg_unique
    rw [TwoPower.mk_mul, show (ring (l + 1)).one = mk (l + 1) 1 from rfl, PrimeOneModQ.mk_add]
    exact Subtype.ext (dv_md_zero (l + 1) _ hdiv)
  -- q > B
  have hbig : B < l + 1 + 1 := by
    cases Nat.lt_or_ge B (l + 1 + 1) with
    | inl h => exact h
    | inr h =>
      exfalso
      match dv_fac B (l + 1 + 1) (Nat.le_add_left 1 _) h with
      | ⟨r, hr⟩ =>
        have h0 : mk (l + 1) (2 * fac B) = (ring (l + 1)).zero :=
          Subtype.ext (dv_md_zero (l + 1) _ ⟨2 * r, by rw [hr]; lib_nat⟩)
        rw [h0, DetChain.mul_zero] at hy
        apply PowerSum.one_ne_zero' l
        rw [← DetChain.neg_neg' (ring (l + 1)) (ring (l + 1)).one, ← hy]
        exact (DetChain.neg_unique (ring (l + 1)) _ _ ((ring (l + 1)).zero_add _)).symm
  cases EveryPrime.nat_even_odd l with
  | inl h =>
    exfalso
    match h with
    | ⟨c, hc⟩ =>
      cases hq 2 ⟨c + 1, by rw [hc]; lib_nat⟩ with
      | inl e => exact Nat.noConfusion (Nat.succ.inj e)
      | inr e =>
        have e' : (0 : Nat) + 1 + 1 = 2 * c + 1 + 1 := by rw [← hc]; exact e
        have e0 : 0 = 2 * c := Nat.succ.inj (Nat.succ.inj e')
        have hc0 : c = 0 := by
          cases c with
          | zero => rfl
          | succ c' => exact absurd e0 (fun h => Nat.noConfusion (show 0 = Nat.succ (2 * c' + 1) from h))
        rw [hc, hc0] at hdiv
        match hdiv with
        | ⟨r, hr⟩ => exact odd_not_dv2 (2 * fac B * fac B) r (by rw [← hr]; lib_nat)
  | inr h =>
    match h with
    | ⟨c, hc⟩ =>
      cases EveryPrime.nat_even_odd c with
      | inl h' =>
        exfalso
        match h' with
        | ⟨k, hk⟩ =>
          subst hc; subst hk
          exact GaussSplit.inert_three_mod_four k hq _ hy
      | inr h' =>
        match h' with
        | ⟨k, hk⟩ =>
          subst hc; subst hk
          exact ⟨k, hq, hbig⟩

end InfSplit

#print axioms InfSplit.fac_pos
#print axioms InfSplit.dv_fac
#print axioms InfSplit.odd_not_dv2
#print axioms InfSplit.inf_split
