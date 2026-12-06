/-
  lang/Inf7mod24 — T43, cycle 209: infinitely many primes p ≡ 7 (mod 24).

  y = odd factorial of B, X = y² = 4V + 1, F + 1 = y·X, N = 4X² + 2X + 1 ≡ 7 (mod 8).
  8F² + 16F + 7 = 8X³ − 1 = (2X − 1)·N, so N has a prime factor q ≡ 7 (mod 8) (Inf7mod8.has7);
  4N = (4X + 1)² + 3, so −3 is a square mod q and q ≡ 1 (mod 3) (Eisen.inert_neg3); hence q ≡ 7 (mod 24).
  An odd q ≤ B divides y, hence X, hence N − X(4X + 2) = 1.
    castZ3', allowed3, uniq_rem3, mod3, class24, cube_gen, dv_main, main_gen, inf_7mod24
  The class 7 mod 24: split in ℚ(√−3) and ℚ(√2), inert in ℚ(i).

  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import W1.lang.Inf7mod12
import W1.lang.Inf7mod8

namespace Inf7mod24

open FTAChain ZMod LibInt InfSplit
open LibRing (castZ castN)

theorem castZ3' (J : Nat) : castZ (ring (J + 1)) 3 = Eisen.three J := by
  show (ring (J + 1)).add (ring (J + 1)).one ((ring (J + 1)).add (ring (J + 1)).one ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).zero)) = _
  rw [DetChain.add_zero']; rfl

/-- a prime q = J + 2 dividing N with z² + 3 = 4N is ≡ 1 (mod 3). -/
theorem allowed3 (J N z : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (h3 : 2 ≤ J)
    (hdv : Dv (J + 1 + 1) N) (hz : z * z + 3 = 4 * N) : Dv (1 + 2) (J + 1) := by
  have hzz : (ring (J + 1)).mul (castZ (ring (J + 1)) (Int.ofNat z)) (castZ (ring (J + 1)) (Int.ofNat z)) = (ring (J + 1)).neg (Eisen.three J) := by
    match hdv with
    | ⟨w, hw⟩ =>
      apply DetChain.neg_unique
      have hn : z * z + 3 = (J + 1 + 1) * (4 * w) := by rw [hz, hw]; lib_nat
      have hI : Int.ofNat z * Int.ofNat z + 3 = Int.ofNat (J + 1 + 1) * Int.ofNat (4 * w) := congrArg Int.ofNat hn
      rw [← castZ3' J, ← HasseDavenport.castZ_mul, ← IntCast.castZ_add, hI, HasseDavenport.castZ_mul, CubeAp.castP, DetChain.zero_mul']
  exact Eisen.inert_neg3 J hpr h3 _ hzz

theorem uniq_rem3 (x y r c : Nat) (hr : r < 3) (hc : c < 3) (h : x * 3 + r = y * 3 + c) : r = c := by
  have big : ∀ x y r c : Nat, r < 3 → x < y → x * 3 + r = y * 3 + c → False := fun x y r c hr hxy h => by
    have h1 : x * 3 + r < (x + 1) * 3 := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
    have h2 : (x + 1) * 3 ≤ y * 3 := Nat.mul_le_mul_right 3 hxy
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
      have e' : Int.ofNat x * 3 + Int.ofNat r = Int.ofNat x * 3 + Int.ofNat c := this
      calc Int.ofNat r = (Int.ofNat x * 3 + Int.ofNat r) - Int.ofNat x * 3 := by lib_int
        _ = Int.ofNat c := by rw [e']; lib_int

theorem mod3 (n : Nat) : ∃ a r, n = a * 3 + r ∧ r < 3 :=
  match div_exists 2 n with
  | ⟨a, r, k, hn, hr⟩ => ⟨a, r, hn, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [show (3 : Nat) = 2 + 1 from rfl, ← hr]; exact Nat.succ_le_succ (Nat.le_add_right r k))⟩

/-- q = 8b + 7 with 3 | q − 1 is ≡ 7 (mod 24). -/
theorem class24 (b : Nat) (h : Dv (1 + 2) (b * 8 + 5 + 1)) : ∃ e, b * 8 + 7 = e * 24 + 7 := by
  match h, mod3 b with
  | ⟨c, hc⟩, ⟨a, r, hb, hr⟩ =>
    match r, hr with
    | 0, _ => exact ⟨a, by rw [hb]; lib_nat⟩
    | 1, _ =>
      exfalso
      have e := uniq_rem3 (a * 8 + 4) c 2 0 (Nat.lt_succ_self 2) (Nat.zero_lt_succ 2)
        (by rw [show (a * 8 + 4) * 3 + 2 = (a * 3 + 1) * 8 + 5 + 1 by lib_nat, ← hb, hc]; lib_nat)
      exact Nat.noConfusion e
    | 2, _ =>
      exfalso
      have e := uniq_rem3 (a * 8 + 7) c 1 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (Nat.zero_lt_succ 2)
        (by rw [show (a * 8 + 7) * 3 + 1 = (a * 3 + 2) * 8 + 5 + 1 by lib_nat, ← hb, hc]; lib_nat)
      exact Nat.noConfusion e
    | r + 3, hr => exact absurd hr (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 r) h))

/-- P + 1 = 2X ⟹ P(4X² + 2X + 1) + 1 = 8X³. -/
theorem cube_gen (X P : Nat) (h : P + 1 = 2 * X) : P * (4 * X * X + 2 * X + 1) + 1 = 8 * X * X * X := by
  apply LibInt.nadd_right_cancel (4 * X * X + 2 * X)
  calc P * (4 * X * X + 2 * X + 1) + 1 + (4 * X * X + 2 * X) = (P + 1) * (4 * X * X + 2 * X + 1) := by lib_nat
    _ = 2 * X * (4 * X * X + 2 * X + 1) := by rw [h]
    _ = 8 * X * X * X + (4 * X * X + 2 * X) := by lib_nat

/-- 8F² + 16F + 7 = (2X − 1)(4X² + 2X + 1) when F + 1 = yX, y² = X = 4V + 1. -/
theorem dv_main (y X V F : Nat) (hyy : y * y = X) (hX : X = 4 * V + 1) (hF : F + 1 = y * X) :
    8 * F * F + 16 * F + 7 = (8 * V + 1) * (4 * X * X + 2 * X + 1) := by
  apply LibInt.nadd_right_cancel 1
  calc 8 * F * F + 16 * F + 7 + 1 = 8 * (F + 1) * (F + 1) := by lib_nat
    _ = 8 * (y * X) * (y * X) := by rw [hF]
    _ = 8 * (y * y) * X * X := by lib_nat
    _ = 8 * X * X * X := by rw [hyy]
    _ = (8 * V + 1) * (4 * X * X + 2 * X + 1) + 1 := (cube_gen X (8 * V + 1) (by rw [hX]; lib_nat)).symm

theorem main_gen (B y u V X : Nat) (hy : y = 2 * u + 1) (hyy : y * y = X) (hX : X = 4 * V + 1)
    (hyB : ∀ c, 2 * c + 1 ≤ B → Dv (2 * c + 1) y) :
    ∃ e, (∀ d, Dv d (e * 24 + 7) → d = 1 ∨ d = e * 24 + 7) ∧ B < e * 24 + 7 := by
  have hF : 2 * u * X + 4 * V + 1 = y * X := by rw [hy, hX]; lib_nat
  have hdiv : Dv (4 * X * X + 2 * X + 1) (8 * (2 * u * X + 4 * V) * (2 * u * X + 4 * V) + 16 * (2 * u * X + 4 * V) + 7) :=
    ⟨8 * V + 1, dv_main y X V _ hyy hX hF⟩
  have hN8 : 4 * X * X + 2 * X + 1 = (8 * V * V + 5 * V) * 8 + 7 := by rw [hX]; lib_nat
  match Inf7mod8.has7 _ _ _ (Nat.le_refl _) hdiv ⟨_, hN8⟩ with
  | ⟨q, hq, ⟨b, hb⟩, hqN⟩ =>
    rw [hb] at hq hqN
    have h3 : 2 ≤ b * 8 + 5 := Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 2)))) (Nat.le_add_left 5 _)
    match class24 b (allowed3 (b * 8 + 5) _ (4 * X + 1) hq h3 hqN (by lib_nat)) with
    | ⟨e, he⟩ =>
      rw [he] at hq hqN
      refine ⟨e, hq, ?_⟩
      cases Nat.lt_or_ge B (e * 24 + 7) with
      | inl h => exact h
      | inr h =>
        exfalso
        match hyB (12 * e + 3) (by rw [show 2 * (12 * e + 3) + 1 = e * 24 + 7 by lib_nat]; exact h) with
        | ⟨r, hr⟩ =>
          have h1 : Dv (e * 24 + 7) (X * (4 * X + 2)) := ⟨r * y * (4 * X + 2), by
            rw [← hyy]
            have e1 : y * y * (4 * (y * y) + 2) = r * (2 * (12 * e + 3) + 1) * y * (4 * (y * y) + 2) :=
              congrArg (fun t => t * y * (4 * (y * y) + 2)) hr
            rw [e1]; lib_nat⟩
          have hN1 : 4 * X * X + 2 * X + 1 = X * (4 * X + 2) + 1 := by lib_nat
          rw [hN1] at hqN
          exact dv_one_absurd (e * 24 + 5) (dv_sub (e * 24 + 6) _ 1 h1 hqN)

/-- **Infinitely many primes p ≡ 7 (mod 24).** -/
theorem inf_7mod24 (B : Nat) : ∃ e, (∀ d, Dv d (e * 24 + 7) → d = 1 ∨ d = e * 24 + 7) ∧ B < e * 24 + 7 :=
  match Inf5mod8.ofac_odd B with
  | ⟨u, hu⟩ =>
    main_gen B (Inf5mod8.ofac B) u (u * u + u) (Inf5mod8.ofac B * Inf5mod8.ofac B) hu rfl (by rw [hu]; lib_nat)
      (fun c h => Inf5mod8.dv_ofac B c h)

end Inf7mod24

#print axioms Inf7mod24.castZ3'
#print axioms Inf7mod24.allowed3
#print axioms Inf7mod24.uniq_rem3
#print axioms Inf7mod24.mod3
#print axioms Inf7mod24.class24
#print axioms Inf7mod24.cube_gen
#print axioms Inf7mod24.dv_main
#print axioms Inf7mod24.main_gen
#print axioms Inf7mod24.inf_7mod24
