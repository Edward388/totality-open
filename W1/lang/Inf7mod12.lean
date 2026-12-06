/-
  lang/Inf7mod12 — T43, cycle 202: infinitely many primes p ≡ 7 (mod 12).

  x = odd factorial of B, N = 3x² + 4 ≡ 7 (mod 12). Every prime factor q has −3 ≡ (3x(q+1)/2)², so q ≡ 1 (mod 3) (Eisen.inert_neg3),
  q ≡ 1 or 7 (mod 12); the product is ≡ 7, so some factor is ≡ 7; an odd q ≤ B divides x and would divide 4.
    uniq_r12, mod12m, cofactor7, allowed7, has7, dv4_absurd, inf_7mod12
  The class 7 mod 12: split in ℚ(√−3), inert in ℚ(i).

  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import W1.lang.Inf11mod12
import W1.lang.Inf5mod8

namespace Inf7mod12

open FTAChain ZMod LibInt InfSplit
open LibRing (castZ castN)

theorem uniq_r12 (x y r c : Nat) (hr : r < 12) (hc : c < 12) (h : x * 12 + r = y * 12 + c) : r = c := by
  have big : ∀ x y r c : Nat, r < 12 → x < y → x * 12 + r = y * 12 + c → False := fun x y r c hr hxy h => by
    have h1 : x * 12 + r < (x + 1) * 12 := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
    have h2 : (x + 1) * 12 ≤ y * 12 := Nat.mul_le_mul_right 12 hxy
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
      have e' : Int.ofNat x * 12 + Int.ofNat r = Int.ofNat x * 12 + Int.ofNat c := this
      calc Int.ofNat r = (Int.ofNat x * 12 + Int.ofNat r) - Int.ofNat x * 12 := by lib_int
        _ = Int.ofNat c := by rw [e']; lib_int

/-- residue of n mod 8 as a case split. -/
theorem mod12m (n : Nat) : ∃ a r, n = a * 12 + r ∧ r < 12 :=
  match div_exists 11 n with
  | ⟨a, r, k, hn, hr⟩ => ⟨a, r, hn, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [show (12 : Nat) = 11 + 1 from rfl, ← hr]; exact Nat.succ_le_succ (Nat.le_add_right r k))⟩

theorem cofactor7 (b N' a : Nat) (h : (b * 12 + 1) * N' = a * 12 + 7) : ∃ c, N' = c * 12 + 7 :=
  match mod12m N' with
  | ⟨c, r, hc, hr⟩ => by
    have e : (b * 12 + 1) * N' = (b * 12 * c + b * r + c) * 12 + r := by rw [hc]; lib_nat
    rw [e] at h
    exact ⟨c, by rw [hc, uniq_r12 _ _ r 7 hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 7) (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 8))))) h]⟩




/-- prime factors of 3x² + 4 (x odd) are ≡ 1 or 7 (mod 12). -/
theorem allowed7 (x l : Nat) (hx : ∃ y, x = 2 * y + 1) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hdv : Dv (l + 1 + 1) (3 * x * x + 4)) : ∃ b t, l + 1 + 1 = b * 12 + t ∧ (t = 1 ∨ t = 7) := by
  match hx with
  | ⟨y, hy⟩ =>
  have hodd : ∀ c, l + 1 + 1 = 2 * c → False := fun c hc => by
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨c, by rw [hc]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hdv
    match hdv with
    | ⟨w, hw⟩ => exact InfSplit.odd_not_dv2 (6 * y * y + 6 * y + 3) w (by rw [← hw, hy]; lib_nat)
  have h3 : l + 1 + 1 ≠ 3 := fun e => by
    rw [e] at hdv
    match hdv with
    | ⟨w, hw⟩ =>
      have hI : Int.ofNat w * 3 = 3 * Int.ofNat (x * x + 1) + 1 :=
        (congrArg Int.ofNat hw).symm.trans (congrArg Int.ofNat (by lib_nat : (3 * x * x + 4) = 3 * (x * x + 1) + 1))
      exact EisenAp.three_ne_r (Int.ofNat w - Int.ofNat (x * x + 1)) 1 (fun e => Nat.noConfusion e) (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
        (by show _ = 1; rw [show 3 * (Int.ofNat w - Int.ofNat (x * x + 1)) = Int.ofNat w * 3 - 3 * Int.ofNat (x * x + 1) by lib_int, hI]; lib_int)
  match EveryPrime.nat_even_odd l with
  | Or.inl ⟨c, hc⟩ => exact absurd (by rw [hc]; lib_nat : l + 1 + 1 = 2 * (c + 1)) (fun e => hodd (c + 1) e)
  | Or.inr ⟨r, hr⟩ =>
    subst hr
    have hr1 : 1 ≤ r := by
      cases r with
      | zero => exact absurd rfl h3
      | succ r => exact Nat.succ_le_succ (Nat.zero_le r)
    have hz : (ring (2 * r + 1 + 1)).mul (castZ (ring (2 * r + 1 + 1)) (Int.ofNat (3 * x * (r + 2)))) (castZ (ring (2 * r + 1 + 1)) (Int.ofNat (3 * x * (r + 2)))) = (ring (2 * r + 1 + 1)).neg (Eisen.three (2 * r + 1)) := by
      match hdv with
      | ⟨w, hw⟩ =>
        apply DetChain.neg_unique
        rw [← Inf11mod12.castZ3, ← HasseDavenport.castZ_mul, ← IntCast.castZ_add,
          show Int.ofNat (3 * x * (r + 2)) * Int.ofNat (3 * x * (r + 2)) + 3 = Int.ofNat (2 * r + 1 + 1 + 1) * (3 * Int.ofNat ((r + 2) * (r + 2) * w) - 3 * Int.ofNat (2 * r + 5)) from by
            have hwI : Int.ofNat (3 * x * x + 4) = Int.ofNat w * Int.ofNat (2 * r + 1 + 1 + 1) := congrArg Int.ofNat hw
            have e1 : Int.ofNat (3 * x * x + 4) = 3 * Int.ofNat x * Int.ofNat x + 4 := rfl
            show Int.ofNat (3 * x * (r + 2)) * Int.ofNat (3 * x * (r + 2)) + 3 = Int.ofNat (2 * r + 1 + 1 + 1) * (3 * (Int.ofNat ((r + 2) * (r + 2)) * Int.ofNat w) - 3 * Int.ofNat (2 * r + 5))
            have e2 : Int.ofNat (3 * x * (r + 2)) = 3 * Int.ofNat x * (Int.ofNat r + 2) := rfl
            have e3 : Int.ofNat ((r + 2) * (r + 2)) = (Int.ofNat r + 2) * (Int.ofNat r + 2) := rfl
            have e4 : Int.ofNat (2 * r + 5) = 2 * Int.ofNat r + 5 := rfl
            have e5 : Int.ofNat (2 * r + 1 + 1 + 1) = 2 * Int.ofNat r + 3 := rfl
            rw [e2, e3, e4, e5]
            rw [e1, e5] at hwI
            rw [show (3 : Int) * Int.ofNat x * (Int.ofNat r + 2) * (3 * Int.ofNat x * (Int.ofNat r + 2)) + 3
              = 3 * (Int.ofNat r + 2) * (Int.ofNat r + 2) * (3 * Int.ofNat x * Int.ofNat x + 4) - 3 * (2 * Int.ofNat r + 3) * (2 * Int.ofNat r + 5) by lib_int, hwI]
            lib_int,
          HasseDavenport.castZ_mul, CubeAp.castP, DetChain.zero_mul']
    have hJ : 2 ≤ 2 * r + 1 := by
      match r, hr1 with
      | r + 1, _ => exact Nat.le_trans (Nat.le_add_left 2 (2 * r + 1)) (Nat.le_of_eq (by lib_nat))
    match Eisen.inert_neg3 (2 * r + 1) hq hJ _ hz with
    | ⟨c, hc⟩ =>
      match EveryPrime.nat_even_odd c with
      | Or.inr ⟨d, hd⟩ =>
        exfalso; apply hodd (3 * d + 2)
        rw [show 2 * r + 1 + 1 + 1 = (2 * r + 1 + 1) + 1 by lib_nat, hc, hd]; lib_nat
      | Or.inl ⟨d, hd⟩ =>
        match EveryPrime.nat_even_odd d with
        | Or.inl ⟨e, he⟩ => exact ⟨e, 1, by rw [show 2 * r + 1 + 1 + 1 = (2 * r + 1 + 1) + 1 by lib_nat, hc, hd, he]; lib_nat, Or.inl rfl⟩
        | Or.inr ⟨e, he⟩ => exact ⟨e, 7, by rw [show 2 * r + 1 + 1 + 1 = (2 * r + 1 + 1) + 1 by lib_nat, hc, hd, he]; lib_nat, Or.inr rfl⟩

/-- **A factor ≡ 7 (mod 12).** -/
theorem has7 (x : Nat) (hx : ∃ y, x = 2 * y + 1) : ∀ G N, N ≤ G → Dv N (3 * x * x + 4) → (∃ a, N = a * 12 + 7) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ b, q = b * 12 + 7) ∧ Dv q N
  | 0, N, hN, _, ⟨a, ha⟩ => absurd (ha ▸ hN) (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hN, hN0, ⟨a, ha⟩ => by
    match lp_exists (a * 12 + 5) with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl
    match allowed7 x l hx hq (dv_trans _ _ _ hlN hN0) with
    | ⟨b, t, hb, ht⟩ =>
      cases ht with
      | inr h7 => exact ⟨l + 1 + 1, hq, ⟨b, by rw [hb, h7]⟩, hlN⟩
      | inl h1 =>
        match hlN with
        | ⟨N', hN'⟩ =>
        match cofactor7 b N' a (by rw [← h1, ← hb, ← ha, hN']; lib_nat) with
        | ⟨c, hc⟩ =>
        have hlt : N' ≤ G := by
          have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
          have h1' : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e]; exact hN))
        have hN'0 : Dv N' (3 * x * x + 4) := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
        match has7 x hx G N' hlt hN'0 ⟨c, hc⟩ with
        | ⟨q, hq', hq7, hqN⟩ => exact ⟨q, hq', hq7, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩

theorem dv4_absurd (b : Nat) (h : Dv (b * 12 + 7) 4) : False := by
  match h with
  | ⟨w, hw⟩ =>
    cases w with
    | zero => exact Nat.noConfusion (hw.trans (Nat.zero_mul _))
    | succ w => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (hw.trans (show (w + 1) * (b * 12 + 7) = (w * (b * 12 + 7) + b * 12 + 2) + 1 + 1 + 1 + 1 + 1 by lib_nat))))))

/-- **Infinitely many primes p ≡ 7 (mod 12).** -/
theorem inf_7mod12 (B : Nat) : ∃ b, (∀ d, Dv d (b * 12 + 7) → d = 1 ∨ d = b * 12 + 7) ∧ B < b * 12 + 7 := by
  match Inf5mod8.ofac_odd B with
  | ⟨y, hy⟩ =>
  have hN : 3 * Inf5mod8.ofac B * Inf5mod8.ofac B + 4 = (y * y + y) * 12 + 7 := by rw [hy]; lib_nat
  match has7 (Inf5mod8.ofac B) ⟨y, hy⟩ _ _ (Nat.le_refl _) ⟨1, by lib_nat⟩ ⟨y * y + y, hN⟩ with
  | ⟨q, hq, ⟨b, hb⟩, hqN⟩ =>
    refine ⟨b, by rw [← hb]; exact hq, ?_⟩
    rw [← hb]
    cases Nat.lt_or_ge B q with
    | inl h => exact h
    | inr h =>
      exfalso
      match Inf5mod8.dv_ofac B (6 * b + 3) (by rw [show 2 * (6 * b + 3) + 1 = b * 12 + 7 by lib_nat, ← hb]; exact h) with
      | ⟨r, hr⟩ =>
        have hr' : Inf5mod8.ofac B = r * q := by rw [hr, hb]; lib_nat
        have h1 : Dv q (3 * Inf5mod8.ofac B * Inf5mod8.ofac B) := ⟨3 * r * Inf5mod8.ofac B, by rw [hr']; lib_nat⟩
        have hq2 : q = (b * 12 + 6) + 1 := hb
        rw [hq2] at hqN h1
        exact dv4_absurd b (by rw [show b * 12 + 7 = (b * 12 + 6) + 1 from rfl]; exact dv_sub (b * 12 + 6) _ 4 h1 hqN)

end Inf7mod12

#print axioms Inf7mod12.uniq_r12
#print axioms Inf7mod12.mod12m
#print axioms Inf7mod12.cofactor7
#print axioms Inf7mod12.allowed7
#print axioms Inf7mod12.has7
#print axioms Inf7mod12.dv4_absurd
#print axioms Inf7mod12.inf_7mod12
