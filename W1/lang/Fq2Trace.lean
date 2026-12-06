/-
  lang/Fq2Trace — T43, cycle 92: y² = x³ − x over 𝔽_{p²} for every odd prime p.

  p = 2k + 3, 𝔽_{p²} = 𝔽_p[√n] (Fq2Inst.ffq).
    keyq, keyq_inj    an injective order key (a, b) ↦ a·p + b
    iq, iq_sq         i = (√n)^((p−1)/2) satisfies i² = n^((p−1)/2) = −1: every 𝔽_{p²} contains i
    fq_ap_primary     −Σ_{z ∈ 𝔽_{p²}} χ(z³ − z) = 2A with p² = A² + B², A + Bi primary      (FinPrimary)
    fq_hasse          (Σ_{z ∈ 𝔽_{p²}} χ(z³ − z))² ≤ 4p²                                     (Hasse's bound)
  So over 𝔽_{p²} the Frobenius trace of the CM curve is 2 Re of a primary Gaussian integer of norm p², at every p — split
  (p ≡ 1 mod 4) as well as inert.

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.Fq2Inst
import W1.lang.FinPrimary
import W1.lang.Fp2Count
import W1.lang.CubicSuper
import W1.lang.FinCubicSign

namespace Fq2Trace

open FTAChain ZMod YMChain FiniteRecChain Quad Fq2

variable (k : Nat)

def keyq (x : Zp (2 * k + 1 + 1) × Zp (2 * k + 1 + 1)) : Nat := x.1.val * (2 * k + 1 + 1 + 1) + x.2.val

theorem keyq_inj (x y : Zp (2 * k + 1 + 1) × Zp (2 * k + 1 + 1)) (h : keyq k x = keyq k y) : x = y :=
  match Fp2Count.divmod_unique _ _ _ _ _ x.2.property y.2.property h with
  | ⟨h1, h2⟩ => Prod.ext (Subtype.ext h1) (Subtype.ext h2)

def iq (n : Zp (2 * k + 1 + 1)) : Zp (2 * k + 1 + 1) × Zp (2 * k + 1 + 1) :=
  Frobenius.pw (G2 (2 * k + 1) n) ((ring (2 * k + 1 + 1)).zero, (ring (2 * k + 1 + 1)).one) (k + 1)

theorem iq_sq (n : Zp (2 * k + 1 + 1)) (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) :
    (G2 (2 * k + 1) n).mul (iq k n) (iq k n) = (G2 (2 * k + 1) n).neg (G2 (2 * k + 1) n).one := by
  unfold iq
  rw [← Frobenius.pw_mul]
  have e : (G2 (2 * k + 1) n).mul ((ring (2 * k + 1 + 1)).zero, (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).zero, (ring (2 * k + 1 + 1)).one)
      = (n, (ring (2 * k + 1 + 1)).zero) := by
    apply Prod.ext
    · show (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul (ring (2 * k + 1 + 1)).zero (ring (2 * k + 1 + 1)).zero)
        ((ring (2 * k + 1 + 1)).mul n ((ring (2 * k + 1 + 1)).mul (ring (2 * k + 1 + 1)).one (ring (2 * k + 1 + 1)).one)) = n
      lib_ring
    · show (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul (ring (2 * k + 1 + 1)).zero (ring (2 * k + 1 + 1)).one)
        ((ring (2 * k + 1 + 1)).mul (ring (2 * k + 1 + 1)).one (ring (2 * k + 1 + 1)).zero) = (ring (2 * k + 1 + 1)).zero
      lib_ring
  rw [e, QuadFrob.pw_embed (2 * k + 1) n n (k + 1), hn, ← Fq2.neg_embed]
  rfl

variable (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1) (n : Zp (2 * k + 1 + 1))
  (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one)

/-- **y² = x³ − x over every 𝔽_{p²}: a = 2 Re π, π primary of norm p².** -/
theorem fq_ap_primary :
    ∃ A B : Int, A * A + B * B = Int.ofNat (2 * k + 1 + 1 + 1) * Int.ofNat (2 * k + 1 + 1 + 1) ∧ GaussInt.Primary ⟨A, B⟩ ∧
      -sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq k hpr n hn) (FinSign.f (Fq2Inst.ffq k hpr n hn) x)) (Fq2Inst.ffq k hpr n hn).els = 2 * A := by
  match FinPrimary.fin_ap_primary (Fq2Inst.ffq k hpr n hn) (keyq k) (keyq_inj k) (iq k n) (iq_sq k n hn) with
  | ⟨A, B, hAB, hP, hS⟩ =>
    refine ⟨A, B, ?_, hP, hS⟩
    rw [hAB]
    show Int.ofNat (2 * ((2 * k + 1 + 1 + 1 + 1) * (k + 1)) + 1) = Int.ofNat ((2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1))
    rw [CubicSuper.sq_id k]

/-- **Hasse's bound over every 𝔽_{p²}**: a² + 4B² = 4p². -/
theorem fq_hasse : ∃ s : Nat,
    sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq k hpr n hn) (FinSign.f (Fq2Inst.ffq k hpr n hn) x)) (Fq2Inst.ffq k hpr n hn).els
      * sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq k hpr n hn) (FinSign.f (Fq2Inst.ffq k hpr n hn) x)) (Fq2Inst.ffq k hpr n hn).els
      + Int.ofNat s = 4 * (Int.ofNat (2 * k + 1 + 1 + 1) * Int.ofNat (2 * k + 1 + 1 + 1)) := by
  match fq_ap_primary k hpr n hn with
  | ⟨A, B, hAB, _, hS⟩ =>
    match FinCubicSign.sq_nn B with
    | ⟨m, hm⟩ =>
      refine ⟨4 * m, ?_⟩
      generalize sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq k hpr n hn) (FinSign.f (Fq2Inst.ffq k hpr n hn) x)) (Fq2Inst.ffq k hpr n hn).els = S at hS ⊢
      have e : S = -(2 * A) := by rw [← hS]; lib_int
      rw [e, ← hAB, show Int.ofNat (4 * m) = 4 * Int.ofNat m from rfl, ← hm]
      lib_int

end Fq2Trace

#print axioms Fq2Trace.keyq
#print axioms Fq2Trace.keyq_inj
#print axioms Fq2Trace.iq
#print axioms Fq2Trace.iq_sq
#print axioms Fq2Trace.fq_ap_primary
#print axioms Fq2Trace.fq_hasse
