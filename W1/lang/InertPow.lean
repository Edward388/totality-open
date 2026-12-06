/-
  lang/InertPow — T43, cycle 178: y² = x³ − x over every field of order p^(2M) ∋ i at inert p ≡ 3 (mod 4): a = 2(−p)^M.

    inert_div      p | c² + d² ⇒ p | c and p | d        (−1 is not a square mod p: Euler, (p − 1)/2 odd)
    inert_desc     c² + d² = p^(2M) ⇒ c + di = p^M · unit
    inert_pow      over F with |F| = p^(2M), i ∈ F: −Σ χ(z³ − z) = 2(−p)^M      (FinPrimary: the primary unit is (−1)^M)
  α = i√p, β = −i√p: α^(2M) + β^(2M) = 2(−p)^M — the Hecke L-factor 1 + pT² at inert p governs every even-degree field.

  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import W1.lang.FinPow2

namespace InertPow

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor
open LibRing (castZ castN)

theorem inert_div (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j) + 1 + 1 + 1)) (c d n : Int)
    (h : c * c + d * d = Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * n) : (∃ u, c = Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * u) ∧ (∃ v, d = Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * v) := by
  have h0 : (ring (2 * (2 * j) + 1 + 1)).add ((ring (2 * (2 * j) + 1 + 1)).mul (castZ (ring (2 * (2 * j) + 1 + 1)) c) (castZ (ring (2 * (2 * j) + 1 + 1)) c)) ((ring (2 * (2 * j) + 1 + 1)).mul (castZ (ring (2 * (2 * j) + 1 + 1)) d) (castZ (ring (2 * (2 * j) + 1 + 1)) d)) = (ring (2 * (2 * j) + 1 + 1)).zero := by
    rw [← HasseDavenport.castZ_mul, ← HasseDavenport.castZ_mul, ← IntCast.castZ_add, h, HasseDavenport.castZ_mul,
      CubeAp.castP, DetChain.zero_mul']
  generalize hCd : castZ (ring (2 * (2 * j) + 1 + 1)) c = C at h0
  generalize hDd : castZ (ring (2 * (2 * j) + 1 + 1)) d = D at h0
  have hCC : (ring (2 * (2 * j) + 1 + 1)).mul C C = (ring (2 * (2 * j) + 1 + 1)).mul ((ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one) ((ring (2 * (2 * j) + 1 + 1)).mul D D) := by
    rw [DetChain.neg_mul_left, (ring (2 * (2 * j) + 1 + 1)).one_mul]
    exact DetChain.neg_unique (ring (2 * (2 * j) + 1 + 1)) _ _ h0
  have hD : D = (ring (2 * (2 * j) + 1 + 1)).zero := by
    by_cases hD : D = (ring (2 * (2 * j) + 1 + 1)).zero
    · exact hD
    · exfalso
      have e1 := Euler.euler_square (2 * j) hpr D hD
      by_cases hC : C = (ring (2 * (2 * j) + 1 + 1)).zero
      · apply hD
        have h1 : (ring (2 * (2 * j) + 1 + 1)).mul D D = (ring (2 * (2 * j) + 1 + 1)).zero := by
          have h2 := h0
          rw [hC, DetChain.mul_zero, (ring (2 * (2 * j) + 1 + 1)).zero_add] at h2
          exact h2
        cases ZMod.nozd (2 * (2 * j) + 1) hpr _ _ h1 with
        | inl h => exact h
        | inr h => exact h
      · have e2 := Euler.euler_square (2 * j) hpr C hC
        rw [hCC, Frobenius.pw_mul, e1, TwoPower.negone_odd' (2 * (2 * j) + 1) j, (ring (2 * (2 * j) + 1 + 1)).mul_comm, (ring (2 * (2 * j) + 1 + 1)).one_mul] at e2
        exact QChar.ne_pm (2 * j) e2
  have hC : C = (ring (2 * (2 * j) + 1 + 1)).zero := by
    rw [hD, DetChain.mul_zero, DetChain.mul_zero] at hCC
    cases ZMod.nozd (2 * (2 * j) + 1) hpr _ _ hCC with
    | inl h => exact h
    | inr h => exact h
  exact ⟨HasseDavenport.castZ_zero_dvd (2 * (2 * j) + 1 + 1) c (hCd.trans hC), HasseDavenport.castZ_zero_dvd (2 * (2 * j) + 1 + 1) d (hDd.trans hD)⟩

theorem inert_desc (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j) + 1 + 1 + 1)) : ∀ (M : Nat) (c d : Int),
    c * c + d * d = ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (2 * M) →
    ∃ c0 d0 : Int, c = ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) M * c0 ∧ d = ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) M * d0 ∧ c0 * c0 + d0 * d0 = 1
  | 0, c, d, h => ⟨c, d, by show c = 1 * c; lib_int, by show d = 1 * d; lib_int, h⟩
  | M + 1, c, d, h => by
    have h1 : c * c + d * d = Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * (ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (2 * M) * Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) := by
      rw [h]; show ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (2 * M) * Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * Int.ofNat (2 * (2 * j) + 1 + 1 + 1) = _; lib_int
    match inert_div j hpr c d _ h1 with
    | ⟨⟨c1, hc1⟩, ⟨d1, hd1⟩⟩ =>
      have h2 : c1 * c1 + d1 * d1 = ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (2 * M) := by
        apply FermatUnique.cancelP (2 * (2 * j) + 1)
        apply FermatUnique.cancelP (2 * (2 * j) + 1)
        rw [show Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * (Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * (c1 * c1 + d1 * d1)) = Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * c1 * (Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * c1) + Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * d1 * (Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * d1) by lib_int,
          ← hc1, ← hd1, h]
        show ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (2 * M) * Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * Int.ofNat (2 * (2 * j) + 1 + 1 + 1) = _; lib_int
      match inert_desc j hpr M c1 d1 h2 with
      | ⟨c0, d0, e1, e2, e3⟩ =>
        refine ⟨c0, d0, ?_, ?_, e3⟩
        · rw [hc1, e1]; show _ = ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) M * Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * c0; lib_int
        · rw [hd1, e2]; show _ = ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) M * Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * d0; lib_int

theorem odd_pow (P : Int) (e : Int) (hP : P = 2 * e + 1) : ∀ M, ∃ f, ipow P M = 2 * f + 1
  | 0 => ⟨0, rfl⟩
  | M + 1 => match odd_pow P e hP M with
    | ⟨f, hf⟩ => ⟨2 * f * e + f + e, by show ipow P M * P = _; rw [hf, hP]; lib_int⟩

theorem one_mod4_pow (Q : Int) (e : Int) (hQ : Q = 4 * e + 1) : ∀ M, ∃ f, ipow Q M = 4 * f + 1
  | 0 => ⟨0, rfl⟩
  | M + 1 => match one_mod4_pow Q e hQ M with
    | ⟨f, hf⟩ => ⟨4 * f * e + f + e, by show ipow Q M * Q = _; rw [hf, hQ]; lib_int⟩

theorem ipow_neg_sq (P : Int) : ∀ M, ipow (-P) M * ipow (-P) M = ipow P (2 * M)
  | 0 => rfl
  | M + 1 => by
    show ipow (-P) M * -P * (ipow (-P) M * -P) = ipow P (2 * M) * P * P
    rw [← ipow_neg_sq P M]; lib_int

variable {R : Type} [DecidableEq R]

/-- **Inert p ≡ 3 (mod 4): a(F) = 2(−p)^M over every F of order p^(2M) containing i.** -/
theorem inert_pow (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j) + 1 + 1 + 1)) (F : FinField.FF R) (M : Nat)
    (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (2 * M))
    (key : R → Nat) (hkey : ∀ x y, key x = key y → x = y) (i : R) (hi : F.K.mul i i = F.K.neg F.K.one) :
    -(sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els) = 2 * ipow (-Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) M := by
  match FinPrimary.fin_ap_primary F key hkey i hi with
  | ⟨A, B, hAB, ⟨⟨e, he⟩, ⟨t, ht⟩⟩, hS⟩ =>
    rw [hS]
    have he' : B = 2 * e := he
    have ht' : A + B - 1 = 4 * t := ht
    match inert_desc j hpr M A B (hAB.trans hq), odd_pow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (Int.ofNat (2 * j + 1)) (by
        show Int.ofNat (2 * (2 * j) + 1 + 1 + 1) = 2 * Int.ofNat (2 * j + 1) + 1; exact congrArg Int.ofNat (by lib_nat)) M with
    | ⟨c0, d0, e1, e2, e3⟩, ⟨f, hf⟩ =>
      have hu := norm_one ⟨c0, d0⟩ e3
      have hd0 : d0 = 0 := by
        rcases hu with h | h | h | h
        · exact congrArg GI.im h
        · exact congrArg GI.im h
        · exfalso
          have : d0 = 1 := congrArg GI.im h
          rw [this, hf, he'] at e2
          exact GaussInt.int_odd_ne_even f e (by rw [e2]; lib_int)
        · exfalso
          have : d0 = -1 := congrArg GI.im h
          rw [this, hf, he'] at e2
          exact GaussInt.int_odd_ne_even (-f - 1) e (by rw [e2]; lib_int)
      have hB : B = 0 := by rw [e2, hd0]; lib_int
      have hA2 : A * A = ipow (-Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) M * ipow (-Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) M := by
        rw [ipow_neg_sq, ← hq, ← hAB, hB]; lib_int
      match one_mod4_pow (-Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (-Int.ofNat (j + 1)) (by
          show -Int.ofNat (2 * (2 * j) + 1 + 1 + 1) = 4 * -Int.ofNat (j + 1) + 1
          have h4 : Int.ofNat (2 * (2 * j) + 1 + 1 + 1) + 1 = 4 * Int.ofNat (j + 1) := congrArg Int.ofNat (show (2 * (2 * j) + 1 + 1 + 1) + 1 = 4 * (j + 1) by lib_nat)
          rw [show -Int.ofNat (2 * (2 * j) + 1 + 1 + 1) = -(Int.ofNat (2 * (2 * j) + 1 + 1 + 1) + 1) + 1 by lib_int, h4]; lib_int) M with
      | ⟨g, hg⟩ =>
        cases QuarticFamily.sq_eq A _ hA2 with
        | inl h => rw [h]
        | inr h =>
          exfalso
          rw [h, hg, hB] at ht'
          exact PrimaryUnique.four_bad (-g - t) (by rw [show 4 * (-g - t) = (-(4 * g + 1) + 0 - 1) - 4 * t + 2 by lib_int, ht']; lib_int)

end InertPow

#print axioms InertPow.inert_div
#print axioms InertPow.inert_desc
#print axioms InertPow.odd_pow
#print axioms InertPow.one_mod4_pow
#print axioms InertPow.ipow_neg_sq
#print axioms InertPow.inert_pow
