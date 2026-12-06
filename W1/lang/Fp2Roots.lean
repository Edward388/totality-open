/-
  lang/Fp2Roots — T43, cycle 70: a non-residue of 𝔽_{p²}.

  p = 2k + 3, −1 a non-residue ((−1)^(k+1) = −1), F2 = 𝔽_p[i], N(1 + b i) = 1 + b².
    search          for every j: some b has 1 + b² a non-residue, or mk j is a square   (0, 1, 2, … step by y² ↦ 1 + y²)
    one_plus_sq     some b has 1 + b² a non-residue
    nonres2         x = 1 + b i is a non-residue of 𝔽_{p²}: x^((p²−1)/2) ≠ 1
  Next: square roots in 𝔽_p[i] and the FF instance.

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.Fp2Euler
import W1.lang.EulerHard
import W1.lang.QChar

namespace Fp2Roots

open FTAChain ZMod YMChain Quad QuadFrob Fp2 Fp2Euler

variable (k : Nat)

abbrev NR (b : Zp (2 * k + 1 + 1)) : Prop :=
  Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one ((ring (2 * k + 1 + 1)).mul b b)) (k + 1) ≠ (ring (2 * k + 1 + 1)).one ∧ (ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one ((ring (2 * k + 1 + 1)).mul b b) ≠ (ring (2 * k + 1 + 1)).zero

theorem search (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1) :
    ∀ j, (∃ b, NR k b) ∨ (∃ y, (ring (2 * k + 1 + 1)).mul y y = mk (2 * k + 1 + 1) j)
  | 0 => Or.inr ⟨(ring (2 * k + 1 + 1)).zero, DetChain.mul_zero (ring (2 * k + 1 + 1)) _⟩
  | j + 1 => by
    cases search hpr j with
    | inl h => exact Or.inl h
    | inr h =>
      match h with
      | ⟨y, hy⟩ =>
        by_cases hP : NR k y
        · exact Or.inl ⟨y, hP⟩
        · right
          have hsq : ∃ z, (ring (2 * k + 1 + 1)).mul z z = (ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one ((ring (2 * k + 1 + 1)).mul y y) := by
            by_cases h0 : (ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one ((ring (2 * k + 1 + 1)).mul y y) = (ring (2 * k + 1 + 1)).zero
            · exact ⟨(ring (2 * k + 1 + 1)).zero, by rw [h0]; exact DetChain.mul_zero (ring (2 * k + 1 + 1)) _⟩
            · have h1 : Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one ((ring (2 * k + 1 + 1)).mul y y)) (k + 1) = (ring (2 * k + 1 + 1)).one := by
                by_cases hh : Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one ((ring (2 * k + 1 + 1)).mul y y)) (k + 1) = (ring (2 * k + 1 + 1)).one
                · exact hh
                · exact absurd ⟨hh, h0⟩ hP
              exact EulerHard.euler_hard k hpr _ h1
          match hsq with
          | ⟨z, hz⟩ =>
            refine ⟨z, ?_⟩
            rw [hz, ← TwoPower.mk_add_one, ← hy, (ring (2 * k + 1 + 1)).add_comm]

theorem one_plus_sq (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1) : ∃ b, NR k b := by
  match PowerSum.exists_nonroot (2 * k + 1) hpr k (by rw [Nat.two_mul]; exact Nat.succ_le_succ (Nat.le_add_left k k)) with
  | ⟨n, hn0, hn⟩ =>
    cases search k hpr n.val with
    | inl h => exact h
    | inr h =>
      exfalso
      match h with
      | ⟨y, hy⟩ =>
        rw [mk_val] at hy
        have hy0 : y ≠ (ring (2 * k + 1 + 1)).zero := fun e => hn0 (by rw [← hy, e]; exact DetChain.mul_zero (ring (2 * k + 1 + 1)) _)
        exact hn (by rw [← hy]; exact Euler.euler_square k hpr y hy0)

/-- **A non-residue of 𝔽_{p²}.** -/
theorem nonres2 (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1)
    (hn : Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) :
    ∃ x, x ≠ (F2 (2 * k + 1)).zero ∧ Frobenius.pw (F2 (2 * k + 1)) x ((2 * k + 1 + 1 + 1 + 1) * (k + 1)) ≠ (F2 (2 * k + 1)).one := by
  match one_plus_sq k hpr with
  | ⟨b, hb1, _⟩ =>
    refine ⟨((ring (2 * k + 1 + 1)).one, b), fun e => PowerSum.one_ne_zero' (2 * k + 1) (congrArg Prod.fst e), ?_⟩
    rw [pw_h2 (2 * k + 1) (k + 1) hpr (by lib_nat) hn]
    intro e
    apply hb1
    have := congrArg Prod.fst e
    have hN : qnorm (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).one, b) = (ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one ((ring (2 * k + 1 + 1)).mul b b) := by
      show (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul (ring (2 * k + 1 + 1)).one (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).mul b b))) = _
      lib_ring
    rw [hN] at this
    exact this

end Fp2Roots

#print axioms Fp2Roots.search
#print axioms Fp2Roots.one_plus_sq
#print axioms Fp2Roots.nonres2
