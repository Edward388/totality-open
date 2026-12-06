/-
  lang/InertFq — T43, cycle 105: y² = x³ − x at inert p ≡ 3 (mod 4) over 𝔽_p[√n] for any non-residue n.

    s1_inert        Σ_{𝔽_p} χ(x³ − x) = 0                              (QuarticFamily.phi_inert, χ(−1) = −1)
    inert_fq        −Σ_{𝔽_p[√n]} χ(z³ − z) = 0² − 2p                   (Fq2Trace: A primary, A² + B² = p²; p inert ⇒ {|A|, |B|} = {p, 0};
                                                                       B even ⇒ B = 0; A ≡ 1 (mod 4) ⇒ A = −p)
  The same 𝔽_{p²} model as the split case (HasseDavenport), so a(𝔽_{p²}) = a_p² − 2p is stated with one construction at
  every odd prime (next file).

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.HasseDavenport
import W1.lang.BaseChange

namespace InertFq

open FTAChain ZMod YMChain FiniteRecChain LibInt

theorem s1_inert (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j) + 1 + 1 + 1)) : sumK LibInt.intR (fun x => QChar.chi (2 * j) (CMInert.cub (ring (2 * (2 * j) + 1 + 1)) x)) (ConicSum.L (2 * j)) = 0 := by
  have hm1 := BaseChange.chi_negone j (TwoPower.negone_odd' (2 * (2 * j) + 1) j)
  have h := QuarticFamily.phi_inert (2 * j) hpr hm1 ((ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one)
  refine Eq.trans ?_ h
  apply sumK_ext
  intro x
  show QChar.chi (2 * j) (CMInert.cub (ring (2 * (2 * j) + 1 + 1)) x) = QChar.chi (2 * j) ((ring (2 * (2 * j) + 1 + 1)).mul x ((ring (2 * (2 * j) + 1 + 1)).add ((ring (2 * (2 * j) + 1 + 1)).mul x x) ((ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one)))
  rw [show CMInert.cub (ring (2 * (2 * j) + 1 + 1)) x = (ring (2 * (2 * j) + 1 + 1)).mul x ((ring (2 * (2 * j) + 1 + 1)).add ((ring (2 * (2 * j) + 1 + 1)).mul x x) ((ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one)) by
    show (ring (2 * (2 * j) + 1 + 1)).add ((ring (2 * (2 * j) + 1 + 1)).mul ((ring (2 * (2 * j) + 1 + 1)).mul x x) x) ((ring (2 * (2 * j) + 1 + 1)).neg x) = _; lib_ring]

theorem odd_ne_even4 (j t : Int) (h : 4 * j + 3 - 1 = 4 * t) : False :=
  GaussInt.int_odd_ne_even j t (FinPrimary.two_cancel _ _ (by
    rw [show (2 : Int) * (2 * t) = 4 * t by lib_int, ← h]; show (2 : Int) * (2 * j + 1) = 4 * j + 3 - 1; lib_int))

/-- **Inert p ≡ 3 (mod 4): −S(𝔽_p[√n]) = S(𝔽_p)² − 2p for every non-residue n.** -/
theorem inert_fq (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j) + 1 + 1 + 1)) (n : Zp (2 * (2 * j) + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (2 * j) + 1 + 1)) n (2 * j + 1) = (ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one) :
    -sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq (2 * j) hpr n hn) (FinSign.f (Fq2Inst.ffq (2 * j) hpr n hn) x)) (Fq2Inst.ffq (2 * j) hpr n hn).els = (-sumK LibInt.intR (fun x => QChar.chi (2 * j) (CMInert.cub (ring (2 * (2 * j) + 1 + 1)) x)) (ConicSum.L (2 * j))) * (-sumK LibInt.intR (fun x => QChar.chi (2 * j) (CMInert.cub (ring (2 * (2 * j) + 1 + 1)) x)) (ConicSum.L (2 * j))) + -2 * Int.ofNat (2 * (2 * j) + 1 + 1 + 1) := by
  rw [s1_inert j hpr]
  match Fq2Trace.fq_ap_primary (2 * j) hpr n hn with
  | ⟨A, B, hAB, ⟨⟨g, hg⟩, ⟨t, ht⟩⟩, hS2⟩ =>
    rw [hS2]
    have hP : Int.ofNat (2 * (2 * j) + 1 + 1 + 1) = 4 * Int.ofNat j + 3 := by show 2 * (2 * Int.ofNat j) + 1 + 1 + 1 = _; lib_int
    match CMModular.nat_sq A, CMModular.nat_sq B with
    | ⟨u, hu, hAu⟩, ⟨v, hv, hBv⟩ =>
      have huv : u * u + v * v = (2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1) := Int.ofNat.inj (by
        show Int.ofNat (u * u) + Int.ofNat (v * v) = Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * Int.ofNat (2 * (2 * j) + 1 + 1 + 1)
        rw [← hu, ← hv]; exact hAB)
      cases Fp2Count.inert_norm j hpr u v huv with
      | inr h =>
        exfalso
        rw [h.2] at hBv
        cases hBv with
        | inl e =>
          exact GaussInt.int_odd_ne_even (2 * Int.ofNat j + 1) g (by rw [← hg, e, hP]; show (2 : Int) * (2 * Int.ofNat j + 1) + 1 = 4 * Int.ofNat j + 3; lib_int)
        | inr e =>
          exact GaussInt.int_odd_ne_even (2 * Int.ofNat j + 1) (-g) (by
            rw [show 2 * -g = -(2 * g) by lib_int, ← hg, e, hP]; show (2 : Int) * (2 * Int.ofNat j + 1) + 1 = -(-(4 * Int.ofNat j + 3)); lib_int)
      | inl h =>
        rw [h.1] at hAu; rw [h.2] at hBv
        have hB0 : B = 0 := by cases hBv with | inl e => exact e | inr e => rw [e]; rfl
        rw [hB0] at ht
        cases hAu with
        | inl e =>
          exfalso
          rw [e, hP] at ht
          exact odd_ne_even4 (Int.ofNat j) t (by rw [← ht]; show (4 : Int) * Int.ofNat j + 3 - 1 = 4 * Int.ofNat j + 3 + 0 - 1; lib_int)
        | inr e => rw [e]; lib_int

end InertFq

#print axioms InertFq.s1_inert
#print axioms InertFq.odd_ne_even4
#print axioms InertFq.inert_fq
