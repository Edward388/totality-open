/-
  lang/Inf3mod8 — T43, cycle 130: infinitely many primes p ≡ 3 (mod 8); with cycles 125–129, Dirichlet for every class mod 8.

  x the odd factorial of B, N = x² + 2 ≡ 3 (mod 8). Every prime factor q of N has −2 ≡ x² a square, so q ≢ 5, 7 (mod 8):
  at q ≡ 7, 2 = w² (TwoSupp) gives −1 = (x/w)², impossible for q ≡ 3 (mod 4); at q ≡ 5, −1 = z² gives 2 = (zx)², impossible
  (TwoSupp). So q ≡ 1 or 3 (mod 8), and some factor is ≡ 3.
    uniq_rem, md_rem         the ZMod residue equals the FTAChain remainder
    allowed3, has3m8, inf_3mod8
  So every class a ∈ (ℤ/8)^× contains infinitely many primes: the Chebotarev section exists for ℚ(ζ₈)/ℚ.

  Lean 4 core only, proofs by hand (lib_ring, lib_nat, lib_int), no axioms.
-/
import W1.lang.Inf5mod8

namespace Inf3mod8

open FTAChain ZMod LibInt InfSplit Inf7mod8 Inf5mod8 TwoSupp

theorem uniq_rem (m' x y r c : Nat) (hr : r < m' + 1) (hc : c < m' + 1) (h : x * (m' + 1) + r = y * (m' + 1) + c) : r = c := by
  have big : ∀ x y r c : Nat, r < m' + 1 → x < y → x * (m' + 1) + r = y * (m' + 1) + c → False := fun x y r c hr hxy h => by
    have h1 : x * (m' + 1) + r < (x + 1) * (m' + 1) := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
    have h2 : (x + 1) * (m' + 1) ≤ y * (m' + 1) := Nat.mul_le_mul_right (m' + 1) hxy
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
      have e' : Int.ofNat x * Int.ofNat (m' + 1) + Int.ofNat r = Int.ofNat x * Int.ofNat (m' + 1) + Int.ofNat c := congrArg Int.ofNat h
      calc Int.ofNat r = (Int.ofNat x * Int.ofNat (m' + 1) + Int.ofNat r) - Int.ofNat x * Int.ofNat (m' + 1) := by lib_int
        _ = Int.ofNat c := by rw [e']; lib_int

theorem md_rem (m' a : Nat) : md m' a = rem (m' + 1) a :=
  match md_spec m' a, rem_spec m' a with
  | ⟨q, hq⟩, ⟨q', r, k, ha, hr, hrem⟩ => by
    rw [hrem]
    apply uniq_rem m' q q' _ _ (md_lt m' a) (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [← hr]; exact Nat.succ_le_succ (Nat.le_add_right r k)))
    exact (show q * (m' + 1) + md m' a = md m' a + q * (m' + 1) by lib_nat).trans (hq.symm.trans ha)

/-- squares: ZMod ↔ remainders. -/
theorem sq_rem (l y : Nat) (h : (ring (l + 1)).mul (mk (l + 1) y) (mk (l + 1) y) = mk (l + 1) 2) :
    rem (l + 1 + 1) (y * y) = rem (l + 1 + 1) 2 := by
  rw [TwoPower.mk_mul] at h
  rw [← md_rem, ← md_rem]; exact congrArg Subtype.val h

theorem rem_sq (l y : Nat) (h : rem (l + 1 + 1) (y * y) = rem (l + 1 + 1) 2) :
    (ring (l + 1)).mul (mk (l + 1) y) (mk (l + 1) y) = mk (l + 1) 2 := by
  rw [TwoPower.mk_mul]; apply Subtype.ext; show md (l + 1) (y * y) = md (l + 1) 2; rw [md_rem, md_rem]; exact h

theorem two_eq (l : Nat) : mk (l + 1) 2 = (ring (l + 1)).add (ring (l + 1)).one (ring (l + 1)).one :=
  (PrimeOneModQ.mk_add (l + 1) 1 1).symm

theorem cofactor3 (b N' a : Nat) (h : (b * 8 + 1) * N' = a * 8 + 3) : ∃ c, N' = c * 8 + 3 :=
  match mod8 N' with
  | ⟨c, r, hc, hr⟩ => by
    have e : (b * 8 + 1) * N' = (b * 8 * c + b * r + c) * 8 + r := by rw [hc]; lib_nat
    rw [e] at h
    exact ⟨c, by rw [hc, uniq_rem8 _ _ r 3 hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_right 4 4)) h]⟩

/-- prime factors of x² + 2 (x odd) are ≡ 1 or 3 (mod 8). -/
theorem allowed3 (x l : Nat) (hxo : ∃ y, x = 2 * y + 1) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hdv : Dv (l + 1 + 1) (x * x + 2)) : ∃ b r, l + 1 + 1 = b * 8 + r ∧ (r = 1 ∨ r = 3) := by
  have hPr : Pr (l + 1 + 1) := ⟨⟨l, rfl⟩, hq⟩
  have hx : (ring (l + 1)).mul (mk (l + 1) x) (mk (l + 1) x) = (ring (l + 1)).neg ((ring (l + 1)).add (ring (l + 1)).one (ring (l + 1)).one) := by
    apply DetChain.neg_unique
    rw [TwoPower.mk_mul, ← two_eq, PrimeOneModQ.mk_add]
    exact Subtype.ext (dv_md_zero (l + 1) _ hdv)
  have hodd : ∀ c, l + 1 + 1 = 2 * c → False := fun c hc => by
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨c, by rw [hc]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hdv
    match hdv, hxo with
    | ⟨r, hr⟩, ⟨y, hy⟩ => exact odd_not_dv2 (2 * y * y + 2 * y + 1) r (by rw [← hr, hy]; lib_nat)
  match mod8 (l + 1 + 1) with
  | ⟨b, r, hb, hr⟩ =>
    match r, hr with
    | 0, _ => exact absurd hb (fun e => hodd (4 * b) (by rw [e]; lib_nat))
    | 1, _ => exact ⟨b, 1, hb, Or.inl rfl⟩
    | 2, _ => exact absurd hb (fun e => hodd (4 * b + 1) (by rw [e]; lib_nat))
    | 3, _ => exact ⟨b, 3, hb, Or.inr rfl⟩
    | 4, _ => exact absurd hb (fun e => hodd (4 * b + 2) (by rw [e]; lib_nat))
    | 5, _ =>
      exfalso
      have hl : l = 2 * (2 * (2 * b) + 1) + 1 := Nat.succ.inj (Nat.succ.inj (hb.trans (by lib_nat)))
      subst hl
      match GaussSplit.split_one_mod_four (2 * b) hq with
      | ⟨z, hz⟩ =>
        have h2 : (ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul (mk _ ((ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul z (mk _ x)).val)
            (mk _ ((ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul z (mk _ x)).val) = mk _ 2 := by
          rw [mk_val, two_eq]
          rw [show (ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul z (mk _ x)) ((ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul z (mk _ x))
              = (ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul z z) ((ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul (mk _ x) (mk _ x)) by lib_ring,
            hz, hx]
          lib_ring
        have e : (b + b + 1) + ((b + b + 1) + 0) + ((b + b + 1) + ((b + b + 1) + 0)) + 1 = 2 * (2 * (2 * b) + 1) + 1 + 1 + 1 := by lib_nat
        exact two_8m5 b (by rw [e]; exact hPr) ⟨_, by rw [e]; exact sq_rem _ _ h2⟩
    | 6, _ => exact absurd hb (fun e => hodd (4 * b + 3) (by rw [e]; lib_nat))
    | 7, _ =>
      exfalso
      have e : (b + b + 1) + ((b + b + 1) + 1) + ((b + b + 1) + ((b + b + 1) + 1)) + 1 = l + 1 + 1 := by rw [hb]; lib_nat
      match two_8m7 b (by rw [e]; exact hPr) with
      | ⟨w0, hw0⟩ =>
        rw [e] at hw0
        have hw := rem_sq l w0 hw0
        rw [two_eq] at hw
        have hwn : mk (l + 1) w0 ≠ (ring (l + 1)).zero := fun e0 => by
          rw [e0, DetChain.mul_zero] at hw
          have h2 : Dv (l + 1 + 1) (1 + 1) := md_zero_dv (l + 1) 2 (by
            have := congrArg Subtype.val hw.symm
            rw [← two_eq] at this; exact this)
          match dv_le (l + 1 + 1) 1 h2 with
          | ⟨k, hk⟩ =>
            have h0 : l + k = 0 := Nat.succ.inj (Nat.succ.inj ((show l + k + 1 + 1 = l + 1 + 1 + k by lib_nat).trans hk))
            exact hodd 1 (by rw [(HasseDavenport.nat_sum_zero _ _ h0).1])
        have hinv := ZMod.inv_exists l hq _ hwn
        have hl : l = 2 * (2 * (2 * b + 1)) + 1 := Nat.succ.inj (Nat.succ.inj (hb.trans (by lib_nat)))
        subst hl
        apply GaussSplit.inert_three_mod_four (2 * b + 1) hq
          ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul (mk _ x) (Frobenius.pw (ring (2 * (2 * (2 * b + 1)) + 1 + 1)) (mk _ w0) (2 * (2 * (2 * b + 1)) + 1)))
        generalize Frobenius.pw (ring (2 * (2 * (2 * b + 1)) + 1 + 1)) (mk _ w0) (2 * (2 * (2 * b + 1)) + 1) = v at hinv ⊢
        rw [show (ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul (mk _ x) v) ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul (mk _ x) v)
            = (ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul (mk _ x) (mk _ x)) ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul v v) by lib_ring,
          hx, ← hw]
        rw [show (ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).neg ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul (mk _ w0) (mk _ w0))) ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul v v)
            = (ring (2 * (2 * (2 * b + 1)) + 1 + 1)).neg ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul v (mk _ w0)) ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul v (mk _ w0))) by lib_ring,
          hinv, (ring (2 * (2 * (2 * b + 1)) + 1 + 1)).one_mul]
    | r + 8, hr => exact absurd hr (fun h => Nat.lt_irrefl 8 (Nat.lt_of_le_of_lt (Nat.le_add_left 8 r) h))

theorem has3m8 (x : Nat) (hxo : ∃ y, x = 2 * y + 1) : ∀ G N, N ≤ G → Dv N (x * x + 2) → (∃ a, N = a * 8 + 3) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ b, q = b * 8 + 3) ∧ Dv q N
  | 0, N, hN, _, ⟨a, ha⟩ => absurd (ha ▸ hN) (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hN, hN0, ⟨a, ha⟩ => by
    match lp_exists (a * 8 + 1) with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl
    match allowed3 x l hxo hq (dv_trans _ _ _ hlN hN0) with
    | ⟨b, r, hb, hr⟩ =>
      cases hr with
      | inr h3 => exact ⟨l + 1 + 1, hq, ⟨b, by rw [hb, h3]⟩, hlN⟩
      | inl h1 =>
        match hlN with
        | ⟨N', hN'⟩ =>
        match cofactor3 b N' a (by rw [← h1, ← hb, ← ha, hN']; lib_nat) with
        | ⟨c, hc⟩ =>
        have hlt : N' ≤ G := by
          have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
          have h1' : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e]; exact hN))
        have hN'0 : Dv N' (x * x + 2) := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
        match has3m8 x hxo G N' hlt hN'0 ⟨c, hc⟩ with
        | ⟨q, hq', hq3, hqN⟩ => exact ⟨q, hq', hq3, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩

/-- **Infinitely many primes p ≡ 3 (mod 8).** -/
theorem inf_3mod8 (B : Nat) : ∃ b, (∀ d, Dv d (b * 8 + 3) → d = 1 ∨ d = b * 8 + 3) ∧ B < b * 8 + 3 := by
  match ofac_odd B with
  | ⟨y, hy⟩ =>
  have hN : ∃ a, ofac B * ofac B + 2 = a * 8 + 3 := by
    cases EveryPrime.nat_even_odd y with
    | inl h => match h with | ⟨c, hc⟩ => exact ⟨c * (2 * c + 1), by rw [hy, hc]; lib_nat⟩
    | inr h => match h with | ⟨c, hc⟩ => exact ⟨(2 * c + 1) * (c + 1), by rw [hy, hc]; lib_nat⟩
  match has3m8 (ofac B) ⟨y, hy⟩ _ _ (Nat.le_refl _) ⟨1, by lib_nat⟩ hN with
  | ⟨q, hq, ⟨b, hb⟩, hqN⟩ =>
    refine ⟨b, by rw [← hb]; exact hq, ?_⟩
    rw [← hb]
    cases Nat.lt_or_ge B q with
    | inl h => exact h
    | inr h =>
      exfalso
      match dv_ofac B (4 * b + 1) (by rw [show 2 * (4 * b + 1) + 1 = b * 8 + 3 by lib_nat, ← hb]; exact h) with
      | ⟨r, hr⟩ =>
        have hr' : ofac B = r * q := by rw [hr, hb]; lib_nat
        have h1 : Dv q (ofac B * ofac B) := ⟨r * ofac B, by rw [hr']; lib_nat⟩
        have hq2 : q = (b * 8 + 2) + 1 := hb
        rw [hq2] at hqN h1
        have h2 := dv_sub (b * 8 + 2) _ 2 h1 hqN
        match dv_le (b * 8 + 2 + 1) 1 h2 with
        | ⟨k, hk⟩ =>
          have e : b * 8 + 1 + k + 1 + 1 = 0 + 1 + 1 := (show b * 8 + 1 + k + 1 + 1 = b * 8 + 2 + 1 + k by lib_nat).trans hk
          exact Nat.noConfusion ((show b * 8 + k + 1 = b * 8 + 1 + k by lib_nat).trans (Nat.succ.inj (Nat.succ.inj e)))

end Inf3mod8

#print axioms Inf3mod8.uniq_rem
#print axioms Inf3mod8.md_rem
#print axioms Inf3mod8.sq_rem
#print axioms Inf3mod8.rem_sq
#print axioms Inf3mod8.two_eq
#print axioms Inf3mod8.cofactor3
#print axioms Inf3mod8.allowed3
#print axioms Inf3mod8.has3m8
#print axioms Inf3mod8.inf_3mod8
