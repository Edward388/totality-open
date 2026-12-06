/-
  lang/Inf5mod8 — T43, cycle 129: infinitely many primes p ≡ 5 (mod 8).

  x = product of the odd numbers ≤ B (odd, divisible by every odd d ≤ B), N = 4x² + 1 ≡ 5 (mod 8). Every prime factor q of
  N has −1 ≡ (2x)² a square, so q ≡ 1 (mod 4) (GaussSplit), i.e. q ≡ 1 or 5 (mod 8); the product is ≡ 5, so some factor is
  ≡ 5; odd q ≤ B divides x and cannot divide N.
    ofac, ofac_odd, dv_ofac     the odd factorial
    allowed5, has5, inf_5mod8
  The residue 5 mod 8 is the class of the inert primes of ℚ(√2) that split in ℚ(i).

  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import W1.lang.Inf7mod8

namespace Inf5mod8

open FTAChain ZMod LibInt InfSplit Inf7mod8 QRChain

def ofac : Nat → Nat
  | 0 => 1
  | n + 1 => if par (n + 1) = true then (n + 1) * ofac n else ofac n

theorem par_odd (c : Nat) : par (2 * c + 1) = true := by
  show (!par (2 * c)) = true
  rw [show 2 * c = c + c by lib_nat, par_double]; rfl

theorem par_even (c : Nat) : par (2 * c) = false := by rw [show 2 * c = c + c by lib_nat, par_double]

theorem ofac_odd : ∀ n, ∃ y, ofac n = 2 * y + 1
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    match ofac_odd n with
    | ⟨y, hy⟩ =>
    cases EveryPrime.nat_even_odd (n + 1) with
    | inl h =>
      match h with
      | ⟨c, hc⟩ =>
        exact ⟨y, by show (if par (n + 1) = true then (n + 1) * ofac n else ofac n) = _; rw [hc, par_even]; exact hy⟩
    | inr h =>
      match h with
      | ⟨c, hc⟩ =>
        refine ⟨2 * c * y + c + y, ?_⟩
        show (if par (n + 1) = true then (n + 1) * ofac n else ofac n) = _
        rw [hc, par_odd, FiniteRecChain.ite_pos' _ _ rfl, hy]; lib_nat

theorem dv_ofac : ∀ n c, 2 * c + 1 ≤ n → Dv (2 * c + 1) (ofac n)
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, c, h => by
    show Dv (2 * c + 1) (if par (n + 1) = true then (n + 1) * ofac n else ofac n)
    cases Nat.lt_or_ge (2 * c + 1) (n + 1) with
    | inl hlt =>
      have ih := dv_ofac n c (Nat.le_of_lt_succ hlt)
      cases EveryPrime.nat_even_odd (n + 1) with
      | inl he => match he with
        | ⟨e, he⟩ => rw [he, par_even, FiniteRecChain.ite_neg' _ _ (fun h => Bool.noConfusion h)]; exact ih
      | inr ho => match ho with
        | ⟨e, he⟩ =>
          rw [he, par_odd, FiniteRecChain.ite_pos' _ _ rfl]
          match ih with
          | ⟨q, hq⟩ => exact ⟨(2 * e + 1) * q, by rw [hq]; lib_nat⟩
    | inr hge =>
      have e : 2 * c + 1 = n + 1 := Nat.le_antisymm h hge
      rw [← e, par_odd, FiniteRecChain.ite_pos' _ _ rfl]
      exact ⟨ofac n, by lib_nat⟩

theorem cofactor5 (b N' a : Nat) (h : (b * 8 + 1) * N' = a * 8 + 5) : ∃ c, N' = c * 8 + 5 :=
  match mod8 N' with
  | ⟨c, r, hc, hr⟩ => by
    have e : (b * 8 + 1) * N' = (b * 8 * c + b * r + c) * 8 + r := by rw [hc]; lib_nat
    rw [e] at h
    exact ⟨c, by rw [hc, uniq_rem8 _ _ r 5 hr (by exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 5) (Nat.le_succ_of_le (Nat.le_succ 6))) h]⟩

/-- prime factors of 4x² + 1 are ≡ 1 or 5 (mod 8). -/
theorem allowed5 (x l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hdv : Dv (l + 1 + 1) (4 * x * x + 1)) : ∃ b r, l + 1 + 1 = b * 8 + r ∧ (r = 1 ∨ r = 5) := by
  have hy : (ring (l + 1)).mul (mk (l + 1) (2 * x)) (mk (l + 1) (2 * x)) = (ring (l + 1)).neg (ring (l + 1)).one := by
    apply DetChain.neg_unique
    rw [TwoPower.mk_mul, show (ring (l + 1)).one = mk (l + 1) 1 from rfl, PrimeOneModQ.mk_add,
      show 2 * x * (2 * x) + 1 = 4 * x * x + 1 by lib_nat]
    exact Subtype.ext (dv_md_zero (l + 1) _ hdv)
  have hodd : ∀ c, l + 1 + 1 = 2 * c → False := fun c hc => by
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨c, by rw [hc]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hdv
    match hdv with
    | ⟨r, hr⟩ => exact odd_not_dv2 (2 * x * x) r (by rw [← hr]; lib_nat)
  have h34 : ∀ k, l + 1 + 1 = 2 * (2 * k) + 1 + 1 + 1 → False := fun k hk => by
    have hl : l = 2 * (2 * k) + 1 := Nat.succ.inj (Nat.succ.inj (hk.trans (by lib_nat)))
    subst hl
    exact GaussSplit.inert_three_mod_four k hq _ hy
  match mod8 (l + 1 + 1) with
  | ⟨b, r, hb, hr⟩ =>
    match r, hr with
    | 0, _ => exact absurd hb (fun e => hodd (4 * b) (by rw [e]; lib_nat))
    | 1, _ => exact ⟨b, 1, hb, Or.inl rfl⟩
    | 2, _ => exact absurd hb (fun e => hodd (4 * b + 1) (by rw [e]; lib_nat))
    | 3, _ => exact absurd hb (fun e => h34 (2 * b) (by rw [e]; lib_nat))
    | 4, _ => exact absurd hb (fun e => hodd (4 * b + 2) (by rw [e]; lib_nat))
    | 5, _ => exact ⟨b, 5, hb, Or.inr rfl⟩
    | 6, _ => exact absurd hb (fun e => hodd (4 * b + 3) (by rw [e]; lib_nat))
    | 7, _ => exact absurd hb (fun e => h34 (2 * b + 1) (by rw [e]; lib_nat))
    | r + 8, hr => exact absurd hr (fun h => Nat.lt_irrefl 8 (Nat.lt_of_le_of_lt (Nat.le_add_left 8 r) h))

theorem has5 (x : Nat) : ∀ G N, N ≤ G → Dv N (4 * x * x + 1) → (∃ a, N = a * 8 + 5) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ b, q = b * 8 + 5) ∧ Dv q N
  | 0, N, hN, _, ⟨a, ha⟩ => absurd (ha ▸ hN) (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hN, hN0, ⟨a, ha⟩ => by
    match lp_exists (a * 8 + 3) with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl
    match allowed5 x l hq (dv_trans _ _ _ hlN hN0) with
    | ⟨b, r, hb, hr⟩ =>
      cases hr with
      | inr h5 => exact ⟨l + 1 + 1, hq, ⟨b, by rw [hb, h5]⟩, hlN⟩
      | inl h1 =>
        match hlN with
        | ⟨N', hN'⟩ =>
        match cofactor5 b N' a (by rw [← h1, ← hb, ← ha, hN']; lib_nat) with
        | ⟨c, hc⟩ =>
        have hlt : N' ≤ G := by
          have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
          have h1' : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e]; exact hN))
        have hN'0 : Dv N' (4 * x * x + 1) := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
        match has5 x G N' hlt hN'0 ⟨c, hc⟩ with
        | ⟨q, hq', hq5, hqN⟩ => exact ⟨q, hq', hq5, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩

/-- **Infinitely many primes p ≡ 5 (mod 8).** -/
theorem inf_5mod8 (B : Nat) : ∃ b, (∀ d, Dv d (b * 8 + 5) → d = 1 ∨ d = b * 8 + 5) ∧ B < b * 8 + 5 := by
  match ofac_odd B with
  | ⟨y, hy⟩ =>
  have hN : 4 * ofac B * ofac B + 1 = (2 * y * y + 2 * y) * 8 + 5 := by rw [hy]; lib_nat
  match has5 (ofac B) _ _ (Nat.le_refl _) ⟨1, by lib_nat⟩ ⟨2 * y * y + 2 * y, hN⟩ with
  | ⟨q, hq, ⟨b, hb⟩, hqN⟩ =>
    refine ⟨b, by rw [← hb]; exact hq, ?_⟩
    rw [← hb]
    cases Nat.lt_or_ge B q with
    | inl h => exact h
    | inr h =>
      exfalso
      -- q is odd: q = 2(4b + 2) + 1
      match dv_ofac B (4 * b + 2) (by rw [show 2 * (4 * b + 2) + 1 = b * 8 + 5 by lib_nat, ← hb]; exact h) with
      | ⟨r, hr⟩ =>
        have hr' : ofac B = r * q := by rw [hr, hb]; lib_nat
        have h1 : Dv q (4 * ofac B * ofac B) := ⟨4 * r * ofac B, by rw [hr']; lib_nat⟩
        have hq2 : q = (b * 8 + 4) + 1 := hb
        rw [hq2] at hqN h1
        exact dv_one_absurd (b * 8 + 3) (dv_sub (b * 8 + 4) _ 1 h1 hqN)

end Inf5mod8

#print axioms Inf5mod8.par_odd
#print axioms Inf5mod8.par_even
#print axioms Inf5mod8.ofac_odd
#print axioms Inf5mod8.dv_ofac
#print axioms Inf5mod8.cofactor5
#print axioms Inf5mod8.allowed5
#print axioms Inf5mod8.has5
#print axioms Inf5mod8.inf_5mod8
