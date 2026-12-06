/-
  lang/Inf1mod12 — T43, cycle 203: infinitely many primes p ≡ 1 (mod 12).

  a = 2·B!, N = a⁴ − a² + 1 = a²(a² − 1) + 1 = Φ₁₂(a). For a prime factor q (q ∤ a since N ≡ 1 mod a):
    (a² − 1)² + a² = N ≡ 0  ⇒  −1 = ((a² − 1)/a)² is a square  ⇒  q ≡ 1 (mod 4)        (GaussSplit)
    (a² + 1)² − 3a² = N ≡ 0  ⇒  3 = ((a² + 1)/a)² is a square   ⇒  q ≡ 1 (mod 12)      (Sq3.sq3_split)
  and q ≤ B would divide a, hence 1.
    sq_of_div, allowed1, inf_1mod12

  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Inf7mod12

namespace Inf1mod12

open FTAChain ZMod LibInt InfSplit
open LibRing (castZ castN)

/-- in 𝔽_q: X² + c·A² = 0, A ≠ 0 ⇒ (X/A)² = −c. -/
theorem sq_of_div (r : Nat) (hpr : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = 2 * r + 1 + 1 + 1) (X A c : Zp (2 * r + 1 + 1))
    (hA : A ≠ (ring (2 * r + 1 + 1)).zero) (h : (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul X X) ((ring (2 * r + 1 + 1)).mul c ((ring (2 * r + 1 + 1)).mul A A)) = (ring (2 * r + 1 + 1)).zero) :
    ∃ y, (ring (2 * r + 1 + 1)).mul y y = (ring (2 * r + 1 + 1)).neg c := by
  have hw := ZMod.inv_exists (2 * r + 1) hpr A hA
  generalize Frobenius.pw (ring (2 * r + 1 + 1)) A (2 * r + 1) = w at hw
  refine ⟨(ring (2 * r + 1 + 1)).mul X w, ?_⟩
  have hX : (ring (2 * r + 1 + 1)).mul X X = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).mul c ((ring (2 * r + 1 + 1)).mul A A)) := DetChain.neg_unique (ring (2 * r + 1 + 1)) _ _ h
  rw [show (ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).mul X w) ((ring (2 * r + 1 + 1)).mul X w) = (ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).mul X X) ((ring (2 * r + 1 + 1)).mul w w) by lib_ring, hX,
    show (ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).mul c ((ring (2 * r + 1 + 1)).mul A A))) ((ring (2 * r + 1 + 1)).mul w w) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).mul c ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).mul w A) ((ring (2 * r + 1 + 1)).mul w A))) by lib_ring,
    hw, (ring (2 * r + 1 + 1)).one_mul, (ring (2 * r + 1 + 1)).mul_comm, (ring (2 * r + 1 + 1)).one_mul]

theorem one_ne_zeroZ (r : Nat) : (ring (2 * r + 1 + 1)).one ≠ (ring (2 * r + 1 + 1)).zero := fun e => by
  apply QChar.ne_pm r
  rw [e]; exact (DetChain.neg_unique (ring (2 * r + 1 + 1)) _ _ ((ring (2 * r + 1 + 1)).zero_add _)).symm

/-- every prime factor of N = a(aM) + 1 = Φ₁₂(a) (a² = M + 1, a even) is ≡ 1 (mod 12). -/
theorem allowed1 (a M b l : Nat) (hM : a * a = M + 1) (hb : a = 2 * b) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hdv : Dv (l + 1 + 1) (a * (a * M) + 1)) : ∃ s, l + 1 + 1 = s * 12 + 1 := by
  have hodd : ∀ c, l + 1 + 1 = 2 * c → False := fun c hc => by
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨c, by rw [hc]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hdv
    match hdv with
    | ⟨w, hw⟩ => exact InfSplit.odd_not_dv2 (b * (a * M)) w (by rw [← hw, hb]; lib_nat)
  match EveryPrime.nat_even_odd l with
  | Or.inl ⟨c, hc⟩ => exact absurd (by rw [hc]; lib_nat : l + 1 + 1 = 2 * (c + 1)) (fun e => hodd (c + 1) e)
  | Or.inr ⟨r, hr⟩ =>
    subst hr
    have hMI : Int.ofNat a * Int.ofNat a = Int.ofNat M + 1 := congrArg Int.ofNat hM
    have hN0 : castZ (ring (2 * r + 1 + 1)) (Int.ofNat (a * (a * M) + 1)) = (ring (2 * r + 1 + 1)).zero := by
      match hdv with
      | ⟨w, hw⟩ => rw [hw, show Int.ofNat (w * (2 * r + 1 + 1 + 1)) = Int.ofNat w * Int.ofNat (2 * r + 1 + 1 + 1) from rfl,
          HasseDavenport.castZ_mul, CubeAp.castP, DetChain.mul_zero]
    have hNa : Int.ofNat (a * (a * M) + 1) = Int.ofNat a * (Int.ofNat a * Int.ofNat M) + 1 := rfl
    have hA : castZ (ring (2 * r + 1 + 1)) (Int.ofNat a) ≠ (ring (2 * r + 1 + 1)).zero := fun e => by
      rw [hNa, IntCast.castZ_add, HasseDavenport.castZ_mul, e, DetChain.zero_mul'] at hN0
      apply one_ne_zeroZ r
      rw [← hN0]; show _ = (ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).zero ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one (ring (2 * r + 1 + 1)).zero); rw [(ring (2 * r + 1 + 1)).zero_add, DetChain.add_zero']
    have hm1 : ∃ y, (ring (2 * r + 1 + 1)).mul y y = (ring (2 * r + 1 + 1)).neg (ring (2 * r + 1 + 1)).one := by
      apply sq_of_div r hq (castZ (ring (2 * r + 1 + 1)) (Int.ofNat M)) (castZ (ring (2 * r + 1 + 1)) (Int.ofNat a)) (ring (2 * r + 1 + 1)).one hA
      rw [(ring (2 * r + 1 + 1)).one_mul, ← HasseDavenport.castZ_mul, ← HasseDavenport.castZ_mul, ← IntCast.castZ_add,
        show Int.ofNat M * Int.ofNat M + Int.ofNat a * Int.ofNat a = Int.ofNat (a * (a * M) + 1) by
          rw [hNa, show Int.ofNat a * (Int.ofNat a * Int.ofNat M) = (Int.ofNat a * Int.ofNat a) * Int.ofNat M by lib_int, hMI]; lib_int]
      exact hN0
    have h3sq : ∃ y, (ring (2 * r + 1 + 1)).mul y y = Eisen.three (2 * r + 1) := by
      match sq_of_div r hq (castZ (ring (2 * r + 1 + 1)) (Int.ofNat a * Int.ofNat a + 1)) (castZ (ring (2 * r + 1 + 1)) (Int.ofNat a)) ((ring (2 * r + 1 + 1)).neg (Eisen.three (2 * r + 1))) hA (by
        rw [← Inf11mod12.castZ3, ← HasseDavenport.castZ_neg, ← HasseDavenport.castZ_mul, ← HasseDavenport.castZ_mul, ← HasseDavenport.castZ_mul,
          ← IntCast.castZ_add,
          show (Int.ofNat a * Int.ofNat a + 1) * (Int.ofNat a * Int.ofNat a + 1) + -3 * (Int.ofNat a * Int.ofNat a) = Int.ofNat (a * (a * M) + 1) by
            rw [hNa, show Int.ofNat a * (Int.ofNat a * Int.ofNat M) = (Int.ofNat a * Int.ofNat a) * Int.ofNat M by lib_int, hMI]; lib_int]
        exact hN0) with
      | ⟨y, hy⟩ => exact ⟨y, by rw [hy, DetChain.neg_neg']⟩
    match EveryPrime.nat_even_odd r, hm1, h3sq with
    | Or.inl ⟨k, hk⟩, ⟨y, hy⟩, _ => subst hk; exact absurd hy (GaussSplit.inert_three_mod_four k hq y)
    | Or.inr ⟨k, hk⟩, _, ⟨u, hu⟩ => subst hk; exact Sq3.sq3_split k hq u hu

theorem two_le (n : Nat) (h : 2 ≤ n) : ∃ i, n = i + 1 + 1 :=
  match n, h with
  | i + 2, _ => ⟨i, rfl⟩

/-- **Infinitely many primes p ≡ 1 (mod 12).** -/
theorem inf_1mod12 (B : Nat) : ∃ s, (∀ d, Dv d (s * 12 + 1) → d = 1 ∨ d = s * 12 + 1) ∧ B < s * 12 + 1 := by
  match fac_pos B with
  | ⟨f, hf⟩ =>
  have hM : (2 * (f + 1)) * (2 * (f + 1)) = (4 * f * f + 8 * f + 3) + 1 := by lib_nat
  have ha1 : 1 ≤ 2 * (f + 1) := by rw [show 2 * (f + 1) = (2 * f + 1) + 1 by lib_nat]; exact Nat.le_add_left 1 _
  have hM1 : 1 ≤ 4 * f * f + 8 * f + 3 := by rw [show 4 * f * f + 8 * f + 3 = (4 * f * f + 8 * f + 2) + 1 by lib_nat]; exact Nat.le_add_left 1 _
  have hN2 : 2 ≤ (2 * (f + 1)) * ((2 * (f + 1)) * (4 * f * f + 8 * f + 3)) + 1 :=
    Nat.succ_le_succ (Nat.mul_le_mul ha1 (Nat.mul_le_mul ha1 hM1))
  match two_le _ hN2 with
  | ⟨i, hi⟩ =>
  match lp_exists i with
  | ⟨l, hl, hmin⟩ =>
    have hl' : Dv (l + 1 + 1) ((2 * (f + 1)) * ((2 * (f + 1)) * (4 * f * f + 8 * f + 3)) + 1) := by rw [hi]; exact hl
    have hq := lp_prime _ l hl hmin
    match allowed1 _ _ (f + 1) l hM rfl hq hl' with
    | ⟨s, hs⟩ =>
      refine ⟨s, by rw [← hs]; exact hq, ?_⟩
      rw [← hs]
      cases Nat.lt_or_ge B (l + 1 + 1) with
      | inl h => exact h
      | inr h =>
        exfalso
        match dv_fac B (l + 1 + 1) (Nat.le_add_left 1 _) h with
        | ⟨w, hw⟩ =>
          have h1 : Dv (l + 1 + 1) ((2 * (f + 1)) * ((2 * (f + 1)) * (4 * f * f + 8 * f + 3))) :=
            ⟨2 * w * ((2 * (f + 1)) * (4 * f * f + 8 * f + 3)), by rw [← hf, hw]; lib_nat⟩
          exact dv_one_absurd l (dv_sub (l + 1) _ 1 h1 hl')

end Inf1mod12

#print axioms Inf1mod12.sq_of_div
#print axioms Inf1mod12.one_ne_zeroZ
#print axioms Inf1mod12.allowed1
#print axioms Inf1mod12.two_le
#print axioms Inf1mod12.inf_1mod12
