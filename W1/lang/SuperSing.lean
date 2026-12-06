/-
  lang/SuperSing — T43, cycle 75: base change of the CM form of y² = x³ − x to ℚ(i) at the inert primes.

  p = 4j + 3, 𝔽_{p²} = 𝔽_p[i] (Fp2Inst.ff2). Then
    supersingular     Σ_{z ∈ 𝔽_{p²}} χ(z³ − z) = 2p,  i.e.  #E(𝔽_{p²}) = p² + 1 + 2p = (p + 1)²
  so over the CM field ℚ(i) the base-changed curve has a_{(p)} = −2p at every inert prime (p), the trace of the Hecke
  character of ℚ(i) at (p) (ψ((p)) = −p, counted twice) — GL2 over the CM field ℚ(i) at its inert primes.
  Proof: over 𝔽_{p²} the Jacobsthal chain (FinMoment, FinClass) gives φ(1)² + φ(n)² = 4p², so Σ = χ(i) φ(1) ∈ {0, ±2p}
  (p inert in ℤ[i], Fp2Count.inert_norm); the mod-8 count (FinSign) gives Σ ≡ 7 − p² ≡ 6 (mod 8), leaving only 2p.

  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Fp2Count
import W1.lang.CubicTrace
import W1.lang.GaussInt

namespace SuperSing

open FTAChain ZMod YMChain FiniteRecChain FinField FinConic FinMoment

theorem two_zero (Y : Int) (h : 2 * Y = 0) : Y = 0 :=
  CubicTrace.cancel_N 2 (fun e => Nat.noConfusion e) Y 0 (h.trans (by lib_int))

theorem not_8m2 (X : Int) (h : 8 * X + -2 = 0) : False := by
  have h1 : 4 * X + -1 = 0 := two_zero _ (by rw [show (2 : Int) * (4 * X + -1) = 8 * X + -2 by lib_int, h])
  exact GaussInt.two_ne_one (2 * X) (by
    rw [show (2 : Int) * (2 * X) = (4 * X + -1) + 1 by lib_int, h1]; lib_int)

theorem not_8p4 (X : Int) (h : 8 * X + 4 = 0) : False := by
  have h1 : 2 * X + 1 = 0 := two_zero _ (two_zero _ (by rw [show (2 : Int) * (2 * (2 * X + 1)) = 8 * X + 4 by lib_int, h]))
  exact GaussInt.two_ne_one (-X) (by
    rw [show (2 : Int) * -X = -(2 * X + 1) + 1 by lib_int, h1]; lib_int)

variable (j : Nat)

/-- **The supersingular count**: Σ_{z ∈ 𝔽_{p²}} χ(z³ − z) = 2p for p = 4j + 3. -/
theorem supersingular (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j) + 1 + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (2 * j) + 1 + 1)) ((ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one) (2 * j + 1) = (ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one) :
    sumK Z (fun x => chi (Fp2Inst.ff2 (2 * j) hpr hn) (FinSign.f (Fp2Inst.ff2 (2 * j) hpr hn) x)) (Fp2Inst.ff2 (2 * j) hpr hn).els = Int.ofNat (2 * (2 * (2 * j) + 1 + 1 + 1)) := by
  -- i, χ(−1) = 1, I(i) = 1
  have hi : (Fp2Inst.ff2 (2 * j) hpr hn).K.mul (Fp2Count.i2 j) (Fp2Count.i2 j) = (Fp2Inst.ff2 (2 * j) hpr hn).K.neg (Fp2Inst.ff2 (2 * j) hpr hn).K.one := Fp2Count.hi2 j
  have hi0 := FinSign.i_ne_zero (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Count.i2 j) hi
  have hm1 : chi (Fp2Inst.ff2 (2 * j) hpr hn) ((Fp2Inst.ff2 (2 * j) hpr hn).K.neg (Fp2Inst.ff2 (2 * j) hpr hn).K.one) = 1 := by rw [← hi]; exact chi_sq (Fp2Inst.ff2 (2 * j) hpr hn) _ hi0
  have hIi : FinSign.I (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Count.i2 j) = 1 := by
    have h1 : (Fp2Inst.ff2 (2 * j) hpr hn).K.add (Fp2Inst.ff2 (2 * j) hpr hn).K.one ((Fp2Inst.ff2 (2 * j) hpr hn).K.neg (Fp2Count.i2 j)) ≠ (Fp2Inst.ff2 (2 * j) hpr hn).K.zero := fun e => by
      have := FinMoment.eq_of_sub_zero (Fp2Inst.ff2 (2 * j) hpr hn) _ _ e
      rw [← this, (Fp2Inst.ff2 (2 * j) hpr hn).K.one_mul] at hi
      exact (Fp2Inst.ff2 (2 * j) hpr hn).ne_pm hi.symm
    have e : FinSign.f (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Count.i2 j) = (Fp2Inst.ff2 (2 * j) hpr hn).K.mul ((Fp2Inst.ff2 (2 * j) hpr hn).K.add (Fp2Inst.ff2 (2 * j) hpr hn).K.one ((Fp2Inst.ff2 (2 * j) hpr hn).K.neg (Fp2Count.i2 j)))
        ((Fp2Inst.ff2 (2 * j) hpr hn).K.add (Fp2Inst.ff2 (2 * j) hpr hn).K.one ((Fp2Inst.ff2 (2 * j) hpr hn).K.neg (Fp2Count.i2 j))) := by
      have id : FinSign.f (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Count.i2 j) = (Fp2Inst.ff2 (2 * j) hpr hn).K.add ((Fp2Inst.ff2 (2 * j) hpr hn).K.mul ((Fp2Inst.ff2 (2 * j) hpr hn).K.add (Fp2Inst.ff2 (2 * j) hpr hn).K.one ((Fp2Inst.ff2 (2 * j) hpr hn).K.neg (Fp2Count.i2 j)))
          ((Fp2Inst.ff2 (2 * j) hpr hn).K.add (Fp2Inst.ff2 (2 * j) hpr hn).K.one ((Fp2Inst.ff2 (2 * j) hpr hn).K.neg (Fp2Count.i2 j))))
          ((Fp2Inst.ff2 (2 * j) hpr hn).K.mul ((Fp2Inst.ff2 (2 * j) hpr hn).K.add (Fp2Count.i2 j) ((Fp2Inst.ff2 (2 * j) hpr hn).K.neg (Fp2Inst.ff2 (2 * j) hpr hn).K.one))
            ((Fp2Inst.ff2 (2 * j) hpr hn).K.add ((Fp2Inst.ff2 (2 * j) hpr hn).K.mul (Fp2Count.i2 j) (Fp2Count.i2 j)) (Fp2Inst.ff2 (2 * j) hpr hn).K.one)) := by
        show (Fp2Inst.ff2 (2 * j) hpr hn).K.add ((Fp2Inst.ff2 (2 * j) hpr hn).K.mul ((Fp2Inst.ff2 (2 * j) hpr hn).K.mul (Fp2Count.i2 j) (Fp2Count.i2 j)) (Fp2Count.i2 j)) ((Fp2Inst.ff2 (2 * j) hpr hn).K.neg (Fp2Count.i2 j)) = _
        lib_ring
      rw [id, hi, DetChain.add_neg' (Fp2Inst.ff2 (2 * j) hpr hn).K (Fp2Inst.ff2 (2 * j) hpr hn).K.one, DetChain.mul_zero, DetChain.add_zero']
    unfold FinSign.I
    rw [e, chi_sq (Fp2Inst.ff2 (2 * j) hpr hn) _ h1, ite_pos' _ _ rfl]
  -- the mod-8 formula
  have hM8 := FinSign.sign_mod8 (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Count.key2 j) (Fp2Count.key2_inj j) (Fp2Count.i2 j) hi
  rw [hIi] at hM8
  generalize hH : sumK Z (fun x => FinPairing.ltI (Fp2Count.key2 j) x (FinSign.rho (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Count.key2 j) x)
    * FinSign.J (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Count.key2 j) x) (Fp2Inst.ff2 (2 * j) hpr hn).els = H2 at hM8
  have hPP : PP (Fp2Inst.ff2 (2 * j) hpr hn) = Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) := by
    show Int.ofNat (2 * ((2 * (2 * j) + 1 + 1 + 1 + 1) * (2 * j + 1)) + 1) = _
    rw [show 2 * ((2 * (2 * j) + 1 + 1 + 1 + 1) * (2 * j + 1)) + 1 = (2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1) by lib_nat]
  have hP2 : Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) = 16 * (Int.ofNat j * Int.ofNat j) + 24 * Int.ofNat j + 9 := by
    rw [show (2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1) = 16 * (j * j) + 24 * j + 9 by lib_nat]; rfl
  rw [hPP, hP2] at hM8
  -- second moment: φ(1)² + φ(n)² = 4p²
  match (Fp2Inst.ff2 (2 * j) hpr hn).nonres with
  | ⟨n, hn0, hnr⟩ =>
    have hchin : chi (Fp2Inst.ff2 (2 * j) hpr hn) n = -1 := chi_neg_of (Fp2Inst.ff2 (2 * j) hpr hn) n hn0 hnr
    have hM := FinMoment.moment (Fp2Inst.ff2 (2 * j) hpr hn)
    have hG := FinClass.grouped (Fp2Inst.ff2 (2 * j) hpr hn) n hn0 hchin
    rw [hm1] at hM
    rw [hM, hPP] at hG
    have hP1 : Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) + -1 ≠ 0 := fun e => by
      have e2 : Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) = Int.ofNat 1 := by
        have : Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) = (Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) + -1) + 1 := by lib_int
        rw [this, e]; rfl
      have e3 := Int.ofNat.inj e2
      rw [show (2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1) = (16 * (j * j) + 24 * j + 7) + 1 + 1 by lib_nat] at e3
      exact Nat.noConfusion (Nat.succ.inj e3)
    have hAB : phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one * phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one + phi (Fp2Inst.ff2 (2 * j) hpr hn) n * phi (Fp2Inst.ff2 (2 * j) hpr hn) n = 4 * Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) := by
      have hz : (Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) + -1) * (phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one * phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one + phi (Fp2Inst.ff2 (2 * j) hpr hn) n * phi (Fp2Inst.ff2 (2 * j) hpr hn) n
          + -1 * (4 * Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)))) = 0 := by
        have : (Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) + -1) * (phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one * phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one + phi (Fp2Inst.ff2 (2 * j) hpr hn) n * phi (Fp2Inst.ff2 (2 * j) hpr hn) n
            + -1 * (4 * Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1))))
            = (Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) + -1) * (phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one * phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one + phi (Fp2Inst.ff2 (2 * j) hpr hn) n * phi (Fp2Inst.ff2 (2 * j) hpr hn) n)
              + -1 * (2 * (Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) * ((1 + 1) * (Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) + -1)))) := by lib_int
        rw [this, ← hG]; lib_int
      cases LibInt.int_noZD _ _ hz with
      | inl h => exact absurd h hP1
      | inr h =>
        have h' : phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one * phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one + phi (Fp2Inst.ff2 (2 * j) hpr hn) n * phi (Fp2Inst.ff2 (2 * j) hpr hn) n + -1 * (4 * Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1))) = 0 := h
        have : phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one * phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one + phi (Fp2Inst.ff2 (2 * j) hpr hn) n * phi (Fp2Inst.ff2 (2 * j) hpr hn) n
            = (phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one * phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one + phi (Fp2Inst.ff2 (2 * j) hpr hn) n * phi (Fp2Inst.ff2 (2 * j) hpr hn) n + -1 * (4 * Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1))))
              + 4 * Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) := by lib_int
        rw [this, h']; lib_int
    match CMModular.nat_sq (phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one), CMModular.nat_sq (phi (Fp2Inst.ff2 (2 * j) hpr hn) n) with
    | ⟨a, ha, hsa⟩, ⟨b, hb, _⟩ =>
      rw [ha, hb] at hAB
      have hnat : a * a + b * b = 4 * ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) := Int.ofNat.inj hAB
      match CMModular.halves a b _ hnat with
      | ⟨u, v, hau, _, huv⟩ =>
        -- Σ = φ(−1) = χ(i) φ(1)
        have hS : sumK Z (fun x => chi (Fp2Inst.ff2 (2 * j) hpr hn) (FinSign.f (Fp2Inst.ff2 (2 * j) hpr hn) x)) (Fp2Inst.ff2 (2 * j) hpr hn).els = chi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Count.i2 j) * phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one := by
          rw [← FinConic.phi_scale (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one _ hi0, (Fp2Inst.ff2 (2 * j) hpr hn).K.one_mul, hi]
          exact sumK_ext Z _ _ (fun x => by
            show chi (Fp2Inst.ff2 (2 * j) hpr hn) ((Fp2Inst.ff2 (2 * j) hpr hn).K.add ((Fp2Inst.ff2 (2 * j) hpr hn).K.mul ((Fp2Inst.ff2 (2 * j) hpr hn).K.mul x x) x) ((Fp2Inst.ff2 (2 * j) hpr hn).K.neg x)) = chi (Fp2Inst.ff2 (2 * j) hpr hn) ((Fp2Inst.ff2 (2 * j) hpr hn).K.mul x ((Fp2Inst.ff2 (2 * j) hpr hn).K.add ((Fp2Inst.ff2 (2 * j) hpr hn).K.mul x x) ((Fp2Inst.ff2 (2 * j) hpr hn).K.neg (Fp2Inst.ff2 (2 * j) hpr hn).K.one)))
            rw [show (Fp2Inst.ff2 (2 * j) hpr hn).K.add ((Fp2Inst.ff2 (2 * j) hpr hn).K.mul ((Fp2Inst.ff2 (2 * j) hpr hn).K.mul x x) x) ((Fp2Inst.ff2 (2 * j) hpr hn).K.neg x) = (Fp2Inst.ff2 (2 * j) hpr hn).K.mul x ((Fp2Inst.ff2 (2 * j) hpr hn).K.add ((Fp2Inst.ff2 (2 * j) hpr hn).K.mul x x) ((Fp2Inst.ff2 (2 * j) hpr hn).K.neg (Fp2Inst.ff2 (2 * j) hpr hn).K.one)) by lib_ring]) _
        rw [hS] at hM8 ⊢
        have hX : chi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Count.i2 j) * phi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Inst.ff2 (2 * j) hpr hn).K.one
            = 8 * (H2 + -2 * (Int.ofNat j * Int.ofNat j) + -3 * Int.ofNat j) + -2 := by rw [hM8]; lib_int
        have hval : ∀ s : Int, (s = 1 ∨ s = -1) → ∀ t : Int, (t = Int.ofNat a ∨ t = -Int.ofNat a) → s * t = 1 * Int.ofNat a ∨ s * t = -1 * Int.ofNat a := by
          intro s hs t ht
          cases hs with
          | inl e => cases ht with
            | inl e' => left; rw [e, e']
            | inr e' => right; rw [e, e']; lib_int
          | inr e => cases ht with
            | inl e' => right; rw [e, e']
            | inr e' => left; rw [e, e']; lib_int
        have hchi : chi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Count.i2 j) = 1 ∨ chi (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Count.i2 j) = -1 := by
          cases FinClass.chi_cases (Fp2Inst.ff2 (2 * j) hpr hn) (Fp2Count.i2 j) with
          | inl h0 => exact absurd h0 (FinClass.chi_ne_zero (Fp2Inst.ff2 (2 * j) hpr hn) _ hi0)
          | inr h => exact h
        cases Fp2Count.inert_norm j hpr u v huv with
        | inl e =>
          have hv := hval _ hchi _ hsa
          rw [hau, e.1] at hv
          cases hv with
          | inl h1 => rw [h1]; lib_int
          | inr h1 =>
            exfalso
            rw [h1] at hX
            apply not_8p4 (H2 + -2 * (Int.ofNat j * Int.ofNat j) + -3 * Int.ofNat j + Int.ofNat j)
            have : -1 * Int.ofNat (2 * (2 * (2 * j) + 1 + 1 + 1)) = -8 * Int.ofNat j + -6 := by
              show -1 * Int.ofNat (2 * (2 * (2 * j) + 1 + 1 + 1)) = _
              rw [show 2 * (2 * (2 * j) + 1 + 1 + 1) = 8 * j + 6 by lib_nat]; show -1 * (8 * Int.ofNat j + 6) = _; lib_int
            rw [this] at hX
            rw [show 8 * (H2 + -2 * (Int.ofNat j * Int.ofNat j) + -3 * Int.ofNat j + Int.ofNat j) + 4
              = (8 * (H2 + -2 * (Int.ofNat j * Int.ofNat j) + -3 * Int.ofNat j) + -2) + -1 * (-8 * Int.ofNat j + -6) by lib_int, ← hX]
            lib_int
        | inr e =>
          exfalso
          have hv := hval _ hchi _ hsa
          rw [hau, e.1] at hv
          apply not_8m2 (H2 + -2 * (Int.ofNat j * Int.ofNat j) + -3 * Int.ofNat j)
          rw [← hX]
          cases hv with
          | inl h1 => rw [h1]; rfl
          | inr h1 => rw [h1]; rfl

end SuperSing

#print axioms SuperSing.two_zero
#print axioms SuperSing.not_8m2
#print axioms SuperSing.not_8p4
#print axioms SuperSing.supersingular
