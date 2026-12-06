/-
  lang/Fp2Inst — T43, cycle 72: 𝔽_{p²} = 𝔽_p[i] (p ≡ 3 mod 4) as an instance of the finite-field interface FinField.FF.

  p = 2k + 3 with (−1)^(k+1) = −1; q = p², h = (q − 1)/2 = (2k + 4)(k + 1).
    ff2     the FF structure: the p² pairs (Fp2), no zero divisors and inverses (Fp2), Euler's criterion through the
            norm (Fp2Euler), square roots (Fp2Sqrt), a non-residue 1 + b i (Fp2Roots)
  So every character-sum theorem proved for FF (FinConic, FinMoment, FinClass) holds over 𝔽_{p²}.

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.Fp2Sqrt
import W1.lang.FinClass

namespace Fp2Inst

open FTAChain ZMod Quad Fp2 Fp2Euler

def ff2 (k : Nat) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1)
    (hn : Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) :
    FinField.FF (Zp (2 * k + 1 + 1) × Zp (2 * k + 1 + 1)) where
  K := F2 (2 * k + 1)
  els := pairs (2 * k + 1)
  comp := comp_pairs (2 * k + 1)
  h := (2 * k + 1 + 1 + 1 + 1) * (k + 1)
  card := by
    rw [card_pairs]
    show Int.ofNat ((2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1)) = Int.ofNat (2 * ((2 * k + 1 + 1 + 1 + 1) * (k + 1)) + 1)
    rw [show (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) = 2 * ((2 * k + 1 + 1 + 1 + 1) * (k + 1)) + 1 by lib_nat]
  nozd := nozd2 (2 * k + 1) (k + 1) hpr (by lib_nat) (Nat.le_add_left 1 _) hn
  inv := fun x hx => ⟨iv2 (2 * k + 1) x, by
    rw [(F2 (2 * k + 1)).mul_comm]; exact iv2_mul (2 * k + 1) (k + 1) hpr (by lib_nat) (Nat.le_add_left 1 _) hn x hx⟩
  euler_pm := fun x hx => euler_pm2 (2 * k + 1) (k + 1) hpr (by lib_nat) (Nat.le_add_left 1 _) hn x hx
  euler_sq := fun y hy => euler_sq2 (2 * k + 1) (k + 1) hpr (by lib_nat) (Nat.le_add_left 1 _) hn y hy
  euler_hard := fun x hx => Fp2Sqrt.euler_hard2 k hpr hn x hx
  ne_pm := fun e => QChar.ne_pm k (congrArg Prod.fst e)
  nonres := Fp2Roots.nonres2 k hpr hn
  iv := iv2 (2 * k + 1)
  iv_mul := fun x hx => iv2_mul (2 * k + 1) (k + 1) hpr (by lib_nat) (Nat.le_add_left 1 _) hn x hx
  iv_zero := iv2_zero (2 * k + 1)
  iv_hom := iv2_hom (2 * k + 1)

end Fp2Inst

#print axioms Fp2Inst.ff2
