/-
  lang/HasseDavenport3 — T43, cycle 104: a(𝔽_{p²}) = a_p² − 2p for y² = x³ + 1 at every split prime p ≡ 1 (mod 3).

  −ψ_p(1) = 2a with p = a² + 3b², a ≡ 1 (mod 3) (CubicSign); −ψ_{p²}(1) = 2A with p² = A² + 3B², A ≡ 1 (mod 3) (FinCubicSign
  over 𝔽_{p²}); ψ_{p²} ≡ −ψ_p² (mod p) (SplitHasse3). Then A ≡ 2a² ≡ a² − 3b² (mod p); both are ≡ 1 (mod 3) and p ≡ 1 (mod 3),
  so they differ by 3ps, and (A − A')² + (A + A')² + 6B² + 6(2ab)² = 4p² leaves s = 0:
    finish3                  the integer argument
    hasse_davenport_split3   −ψ_{p²}(1) = ψ_p(1)² − 2p, i.e. a(𝔽_{p²}) = a_p² − 2p
  With CubicSuper2 (inert p) this holds at every prime p > 3: the Frobenius-square identity for the CM curve of ℚ(√−3).

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.SplitHasse3
import W1.lang.HasseDavenport
import W1.lang.FinCubicSign
import W1.lang.CubicSuper2

namespace HasseDavenport3

open FTAChain ZMod YMChain FiniteRecChain LibRing LibInt HasseDavenport

theorem finish3 (P a b A B r t : Int) (hP : P = 6 * t + 7) (hP0 : P ≠ 0) (hab : a * a + 3 * (b * b) = P)
    (ha3 : ∃ u, a - 1 = 3 * u) (hAB : A * A + 3 * (B * B) = P * P) (hA3 : ∃ v, A - 1 = 3 * v)
    (hr : A = 2 * a * a - P * r) : A = a * a - 3 * (b * b) := by
  match ha3, hA3 with
  | ⟨u, hu⟩, ⟨v, hv⟩ =>
    have hdiff : A - (a * a - 3 * (b * b)) = P * (1 - r) := by
      calc A - (a * a - 3 * (b * b)) = (2 * a * a - P * r) - (a * a - 3 * (b * b)) := by rw [hr]
        _ = (a * a + 3 * (b * b)) - P * r := by lib_int
        _ = P * (1 - r) := by rw [hab]; lib_int
    have ha' : a = 3 * u + 1 := by calc a = (a - 1) + 1 := by lib_int
                                         _ = 3 * u + 1 := by rw [hu]
    have hA' : A = 3 * v + 1 := by calc A = (A - 1) + 1 := by lib_int
                                        _ = 3 * v + 1 := by rw [hv]
    -- 1 − r = 3 s'
    have hs : 1 - r = 3 * (v - 3 * u * u - 2 * u + b * b - (2 * t + 2) * (1 - r)) := by
      calc 1 - r = P * (1 - r) - (6 * t + 6) * (1 - r) := by rw [hP]; lib_int
        _ = (A - (a * a - 3 * (b * b))) - (6 * t + 6) * (1 - r) := by rw [hdiff]
        _ = _ := by rw [hA', ha']; lib_int
    generalize v - 3 * u * u - 2 * u + b * b - (2 * t + 2) * (1 - r) = s at hs
    match FinCubicSign.sq_nn s with
    | ⟨0, h0⟩ =>
      have : s = 0 := sq_zero s h0
      calc A = (A - (a * a - 3 * (b * b))) + (a * a - 3 * (b * b)) := by lib_int
        _ = a * a - 3 * (b * b) := by rw [hdiff, hs, this]; lib_int
    | ⟨n' + 1, hn⟩ =>
      exfalso
      match FinCubicSign.sq_nn B, FinCubicSign.sq_nn (2 * a * b), FinCubicSign.sq_nn (A + (a * a - 3 * (b * b))), FinCubicSign.sq_nn P with
      | ⟨nB, hnB⟩, ⟨n2, hn2⟩, ⟨m, hm⟩, ⟨pp, hpp⟩ =>
        have key : Int.ofNat (5 * pp + 9 * pp * n' + m + 6 * nB + 6 * n2) = 0 := by
          show 5 * Int.ofNat pp + 9 * Int.ofNat pp * Int.ofNat n' + Int.ofNat m + 6 * Int.ofNat nB + 6 * Int.ofNat n2 = 0
          have e1 : (A - (a * a - 3 * (b * b))) * (A - (a * a - 3 * (b * b))) = 9 * (P * P) * (s * s) := by rw [hdiff, hs]; lib_int
          have e2 : (a * a - 3 * (b * b)) * (a * a - 3 * (b * b)) + 3 * ((2 * a * b) * (2 * a * b)) = P * P := by
            rw [← hab]; lib_int
          have hss : s * s = Int.ofNat n' + 1 := hn
          rw [← hpp, ← hm, ← hnB, ← hn2]
          calc 5 * (P * P) + 9 * (P * P) * Int.ofNat n' + (A + (a * a - 3 * (b * b))) * (A + (a * a - 3 * (b * b))) + 6 * (B * B) + 6 * (2 * a * b * (2 * a * b))
              = ((A - (a * a - 3 * (b * b))) * (A - (a * a - 3 * (b * b))) + (A + (a * a - 3 * (b * b))) * (A + (a * a - 3 * (b * b))))
                + 6 * (B * B) + 6 * (2 * a * b * (2 * a * b)) - 9 * (P * P) * (s * s) + 9 * (P * P) * Int.ofNat n' + 5 * (P * P) := by rw [e1]; lib_int
            _ = 2 * (A * A + 3 * (B * B)) + 2 * ((a * a - 3 * (b * b)) * (a * a - 3 * (b * b)) + 3 * ((2 * a * b) * (2 * a * b)))
                - 9 * (P * P) * (s * s) + 9 * (P * P) * Int.ofNat n' + 5 * (P * P) := by lib_int
            _ = 0 := by rw [hAB, e2, hss]; lib_int
        have hk := Int.ofNat.inj key
        match nat_sum_zero _ _ hk with
        | ⟨h1, _⟩ =>
          match nat_sum_zero _ _ h1 with
          | ⟨h2, _⟩ =>
            match nat_sum_zero _ _ h2 with
            | ⟨h3, _⟩ =>
              match nat_sum_zero _ _ h3 with
              | ⟨h4, _⟩ =>
                have hpp0 : pp = 0 := by
                  cases pp with
                  | zero => rfl
                  | succ q => exact Nat.noConfusion h4
                exact hP0 (sq_zero P (hpp.trans (by rw [hpp0]; rfl)))

/-- **a(𝔽_{p²}) = a_p² − 2p for y² = x³ + 1 at every split prime p = 6t + 7.** -/
theorem hasse_davenport_split3 (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 2) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 2) + 1 + 1 + 1)) (n : Zp (2 * (3 * t + 2) + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) n (3 * t + 2 + 1) = (ring (2 * (3 * t + 2) + 1 + 1)).neg (ring (2 * (3 * t + 2) + 1 + 1)).one) :
    -FinCubic.psi (Fq2Inst.ffq (3 * t + 2) hpr n hn) (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.one = (-CubicJacob.psi (3 * t + 2) (ring (2 * (3 * t + 2) + 1 + 1)).one) * (-CubicJacob.psi (3 * t + 2) (ring (2 * (3 * t + 2) + 1 + 1)).one) + -2 * Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) := by
  have hN' : 2 * (Fq2Inst.ffq (3 * t + 2) hpr n hn).h = 3 * (2 * (6 * t * t + 14 * t + 7) + 2) := by
    rw [CubicSuper2.h_eq (3 * t + 2) hpr n hn, SplitHasse3.hF3]; lib_nat
  match FinCubicSign.fin_cubic_exact (Fq2Inst.ffq (3 * t + 2) hpr n hn) _ hN', CubicSign.cubic_exact (3 * t + 2) hpr (2 * t + 2) (by lib_nat) with
  | ⟨A, B, hAB, hA3, hS2⟩, ⟨a, b, hab, ha3, hS1⟩ =>
    have hAB' : A * A + 3 * (B * B) = Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) := by
      rw [hAB, CubicSuper2.h_eq (3 * t + 2) hpr n hn, CubicSuper.sq_id]; rfl
    have hsp := SplitHasse3.split_hasse3 t hpr n hn
    generalize FinCubic.psi (Fq2Inst.ffq (3 * t + 2) hpr n hn) (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.one = T2 at hS2 hsp ⊢
    generalize CubicJacob.psi (3 * t + 2) (ring (2 * (3 * t + 2) + 1 + 1)).one = T1 at hS1 hsp ⊢
    have h0 : castZ (ring (2 * (3 * t + 2) + 1 + 1)) (T2 + T1 * T1) = (ring (2 * (3 * t + 2) + 1 + 1)).zero := by
      rw [IntCast.castZ_add, castZ_mul, hsp]; lib_ring
    match castZ_zero_dvd (2 * (3 * t + 2) + 1 + 1) _ h0 with
    | ⟨q, hq⟩ =>
      have hP : Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) = 6 * Int.ofNat t + 7 := by
        show 2 * (3 * Int.ofNat t + 2) + 1 + 1 + 1 = _; lib_int
      have e2 : T2 = -(2 * A) := by rw [← hS2]; lib_int
      have e1 : T1 = -(2 * a) := by rw [← hS1]; lib_int
      have hX : 2 * (2 * a * a - A) = Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * q := by rw [← hq, e2, e1]; lib_int
      have hr : A = 2 * a * a - Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * ((3 * Int.ofNat t + 4) * q - (2 * a * a - A)) := by
        calc A = 2 * a * a - ((3 * Int.ofNat t + 4) * (2 * (2 * a * a - A)) - (6 * Int.ofNat t + 7) * (2 * a * a - A)) := by lib_int
          _ = _ := by rw [hX, hP]; lib_int
      have hP0 : Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)
      have hfin := finish3 (Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1)) a b A B _ (Int.ofNat t) hP hP0 hab ha3 hAB' hA3 hr
      rw [e2, e1, hfin, ← hab]
      lib_int

end HasseDavenport3

#print axioms HasseDavenport3.finish3
#print axioms HasseDavenport3.hasse_davenport_split3
