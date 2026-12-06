/-
  lang/Gauss5 — T43, cycle 198: the Gauss sum of conductor 5 in 𝔽_q[ζ₅]: 5 a square mod q ⇒ q ≡ ±1 (mod 5).

  In C = 𝔽_q[ζ]/(Φ₅) (q = 2r + 3 prime): ζ⁵ = 1, g = ζ − ζ² − ζ³ + ζ⁴ = (−1, 0, −2, −2) has g² = 5, and in characteristic q
    g^q = ζ^q − ζ^(2q) − ζ^(3q) + ζ^(4q) = ±g          (Frobenius is additive; ζ^q depends on q mod 5)
  with the sign − when q ≡ 2, 3 (mod 5). If u² = 5 then g^(q−1) = 5^((q−1)/2) = 1, so g^q = g; g = −g is impossible (2 ≠ 0).
    sq5_mod5     q prime ≠ 5, u² = 5 in 𝔽_q ⇒ q ≡ 1 or 4 (mod 5)

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.Cyclo5
import W1.lang.CubeInert
import W1.lang.FinPow2
import W1.lang.EisenDiv

namespace Gauss5

open FTAChain ZMod Frobenius
open LibRing (castZ castN)

variable (r : Nat)

theorem nsm_c5 (x : Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1)) : ∀ k,
    nsm (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) k x = (nsm (ring (2 * r + 1 + 1)) k x.1, nsm (ring (2 * r + 1 + 1)) k x.2.1, nsm (ring (2 * r + 1 + 1)) k x.2.2.1, nsm (ring (2 * r + 1 + 1)) k x.2.2.2)
  | 0 => rfl
  | k + 1 => by
    show (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add (nsm (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) k x) x = _
    rw [nsm_c5 x k]; rfl

theorem char_c5 : nsm (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (2 * r + 1 + 1 + 1) (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one = (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).zero := by
  show nsm (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (2 * r + 1 + 1 + 1) ((ring (2 * r + 1 + 1)).one, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero) = ((ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero)
  rw [nsm_c5]
  show (nsm (ring (2 * r + 1 + 1)) (2 * r + 1 + 1 + 1) (ring (2 * r + 1 + 1)).one, nsm (ring (2 * r + 1 + 1)) (2 * r + 1 + 1 + 1) (ring (2 * r + 1 + 1)).zero, nsm (ring (2 * r + 1 + 1)) (2 * r + 1 + 1 + 1) (ring (2 * r + 1 + 1)).zero, nsm (ring (2 * r + 1 + 1)) (2 * r + 1 + 1 + 1) (ring (2 * r + 1 + 1)).zero) = _
  rw [char_p, FinPow2.nsm_zeroG]

def zz : Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) := ((ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).one, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero)

theorem zmul (x : Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1)) : (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul (zz r) x = ((ring (2 * r + 1 + 1)).neg (x.2.2.2), (ring (2 * r + 1 + 1)).add (x.1) ((ring (2 * r + 1 + 1)).neg (x.2.2.2)), (ring (2 * r + 1 + 1)).add (x.2.1) ((ring (2 * r + 1 + 1)).neg (x.2.2.2)), (ring (2 * r + 1 + 1)).add (x.2.2.1) ((ring (2 * r + 1 + 1)).neg (x.2.2.2))) := by
  apply Prod.ext
  · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.1)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).one) (x.2.2.2)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.1))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.1))))) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.2)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.1))) = (ring (2 * r + 1 + 1)).neg (x.2.2.2); lib_ring
  · apply Prod.ext
    · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.1)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).one) (x.1))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).one) (x.2.2.2)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.1))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.1))))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.2)) = (ring (2 * r + 1 + 1)).add (x.1) ((ring (2 * r + 1 + 1)).neg (x.2.2.2)); lib_ring
    · apply Prod.ext
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.1)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).one) (x.2.1))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.1))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).one) (x.2.2.2)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.1))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.1)))) = (ring (2 * r + 1 + 1)).add (x.2.1) ((ring (2 * r + 1 + 1)).neg (x.2.2.2)); lib_ring
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.2)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).one) (x.2.2.1))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.1))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.1))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).one) (x.2.2.2)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.1))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.1)))) = (ring (2 * r + 1 + 1)).add (x.2.2.1) ((ring (2 * r + 1 + 1)).neg (x.2.2.2)); lib_ring

theorem pw_z_succ (n : Nat) : pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) (n + 1) = (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul (zz r) (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) n) := (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul_comm _ _

theorem zp1 : pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 1 = ((ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).one, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero) := (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one_mul _

theorem zp2 : pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 2 = ((ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).one, (ring (2 * r + 1 + 1)).zero) := by
  rw [pw_z_succ r 1, zp1, zmul]
  apply Prod.ext
  · show (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero) = (ring (2 * r + 1 + 1)).zero; lib_ring
  · apply Prod.ext
    · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) = (ring (2 * r + 1 + 1)).zero; lib_ring
    · apply Prod.ext
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) = (ring (2 * r + 1 + 1)).one; lib_ring
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) = (ring (2 * r + 1 + 1)).zero; lib_ring

theorem zp3 : pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 3 = ((ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).one) := by
  rw [pw_z_succ r 2, zp2, zmul]
  apply Prod.ext
  · show (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero) = (ring (2 * r + 1 + 1)).zero; lib_ring
  · apply Prod.ext
    · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) = (ring (2 * r + 1 + 1)).zero; lib_ring
    · apply Prod.ext
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) = (ring (2 * r + 1 + 1)).zero; lib_ring
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) = (ring (2 * r + 1 + 1)).one; lib_ring

theorem zp4 : pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 4 = ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one), (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one), (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one), (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) := by
  rw [pw_z_succ r 3, zp3, zmul]
  apply Prod.ext
  · show (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one); lib_ring
  · apply Prod.ext
    · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one); lib_ring
    · apply Prod.ext
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one); lib_ring
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one); lib_ring

theorem zp5 : pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 5 = ((ring (2 * r + 1 + 1)).one, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero) := by
  rw [pw_z_succ r 4, zp4, zmul]
  apply Prod.ext
  · show (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) = (ring (2 * r + 1 + 1)).one; lib_ring
  · apply Prod.ext
    · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one))) = (ring (2 * r + 1 + 1)).zero; lib_ring
    · apply Prod.ext
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one))) = (ring (2 * r + 1 + 1)).zero; lib_ring
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one))) = (ring (2 * r + 1 + 1)).zero; lib_ring

theorem z_mod (s t : Nat) : pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) (5 * s + t) = pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) t := by
  rw [HasseCM.pw_add', ← TwoPower.pwpow, zp5]
  show (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one s) _ = _
  rw [TwoPower.pwone, (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one_mul]

def gg : Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) := ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one), (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)), (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)))

theorem g_sq : (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul (gg r) (gg r) = ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)))), (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero) := by
  apply Prod.ext
  · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).zero))))) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))))) = (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)))); lib_ring
  · apply Prod.ext
    · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).zero))))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)))) = (ring (2 * r + 1 + 1)).zero; lib_ring
    · apply Prod.ext
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).zero))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).zero)))) = (ring (2 * r + 1 + 1)).zero; lib_ring
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).zero))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).zero)))) = (ring (2 * r + 1 + 1)).zero; lib_ring

theorem scal_mul (s : Zp (2 * r + 1 + 1)) (x : Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1)) : (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul (s, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero) x = ((ring (2 * r + 1 + 1)).mul s x.1, (ring (2 * r + 1 + 1)).mul s x.2.1, (ring (2 * r + 1 + 1)).mul s x.2.2.1, (ring (2 * r + 1 + 1)).mul s x.2.2.2) := by
  apply Prod.ext
  · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul (s) (x.1)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.2)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.1))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.1))))) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.2)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.1))) = (ring (2 * r + 1 + 1)).mul (s) (x.1); lib_ring
  · apply Prod.ext
    · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul (s) (x.2.1)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.1))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.2)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.1))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.1))))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.2)) = (ring (2 * r + 1 + 1)).mul (s) (x.2.1); lib_ring
    · apply Prod.ext
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul (s) (x.2.2.1)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.1))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.1))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.2)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.1))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.1)))) = (ring (2 * r + 1 + 1)).mul (s) (x.2.2.1); lib_ring
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul (s) (x.2.2.2)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.1))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.1))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.1))) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.2)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.2.1))) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).zero) (x.2.1)))) = (ring (2 * r + 1 + 1)).mul (s) (x.2.2.2); lib_ring

theorem g_expr : gg r = (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 1) ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 2)) ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 3)) (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 4))) := by
  rw [zp1, zp2, zp3, zp4]
  apply Prod.ext
  · show (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one) = (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)))); lib_ring
  · apply Prod.ext
    · show (ring (2 * r + 1 + 1)).zero = (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)))); lib_ring
    · apply Prod.ext
      · show (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)) = (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)))); lib_ring
      · show (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)) = (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)))); lib_ring

theorem pw_neg_odd (x : Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1)) :
    pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg x) (2 * r + 1 + 1 + 1) = (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) x (2 * r + 1 + 1 + 1)) := by
  rw [show (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg x = (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one) x by rw [DetChain.neg_mul_left, (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one_mul], pw_mul,
    show (2 * r + 1 + 1 + 1) = 2 * (r + 1) + 1 by lib_nat, HasseCM.pw_add', SplitHasse.negone_even, (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one_mul,
    show pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one) 1 = (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one from (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one_mul _, DetChain.neg_mul_left, (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one_mul]

theorem frob_g (hpr : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = (2 * r + 1 + 1 + 1)) :
    pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (gg r) (2 * r + 1 + 1 + 1) = (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) (1 * (2 * r + 1 + 1 + 1))) ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) (2 * (2 * r + 1 + 1 + 1)))) ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) (3 * (2 * r + 1 + 1 + 1)))) (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) (4 * (2 * r + 1 + 1 + 1))))) := by
  rw [g_expr, frob_add (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (2 * r + 1) hpr (char_c5 r), frob_add (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (2 * r + 1) hpr (char_c5 r), frob_add (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (2 * r + 1) hpr (char_c5 r),
    pw_neg_odd, pw_neg_odd, TwoPower.pwpow, TwoPower.pwpow, TwoPower.pwpow, TwoPower.pwpow]

theorem combo1 : (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 1) ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 2)) ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 3)) (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 4))) = gg r := by
  rw [zp1, zp2, zp3, zp4]
  apply Prod.ext
  · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)))) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one); lib_ring
  · apply Prod.ext
    · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)))) = (ring (2 * r + 1 + 1)).zero; lib_ring
    · apply Prod.ext
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)))) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)); lib_ring
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)))) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)); lib_ring

theorem combo2 : (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 2) ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 4)) ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 1)) (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 3))) = (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (gg r) := by
  rw [zp2, zp4, zp1, zp3]
  apply Prod.ext
  · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).zero))) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)); lib_ring
  · apply Prod.ext
    · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).zero))) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero); lib_ring
    · apply Prod.ext
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).zero))) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))); lib_ring
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).one))) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))); lib_ring

theorem combo3 : (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 3) ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 1)) ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 4)) (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 2))) = (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (gg r) := by
  rw [zp3, zp1, zp4, zp2]
  apply Prod.ext
  · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).zero))) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)); lib_ring
  · apply Prod.ext
    · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).zero))) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero); lib_ring
    · apply Prod.ext
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).one))) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))); lib_ring
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one))) ((ring (2 * r + 1 + 1)).zero))) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))); lib_ring

theorem combo4 : (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 4) ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 3)) ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).add ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 2)) (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (zz r) 1))) = gg r := by
  rw [zp4, zp3, zp2, zp1]
  apply Prod.ext
  · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).zero))) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one); lib_ring
  · apply Prod.ext
    · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).one))) = (ring (2 * r + 1 + 1)).zero; lib_ring
    · apply Prod.ext
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).zero))) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)); lib_ring
      · show (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).one)) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).zero))) = (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)); lib_ring


theorem pw_embed5 (a : Zp (2 * r + 1 + 1)) : ∀ k, pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (a, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero) k = (pw (ring (2 * r + 1 + 1)) a k, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero)
  | 0 => rfl
  | k + 1 => by
    show (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (a, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero) k) (a, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero) = _
    rw [pw_embed5 a k, scal_mul]
    show ((ring (2 * r + 1 + 1)).mul (pw (ring (2 * r + 1 + 1)) a k) a, (ring (2 * r + 1 + 1)).mul (pw (ring (2 * r + 1 + 1)) a k) (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).mul (pw (ring (2 * r + 1 + 1)) a k) (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).mul (pw (ring (2 * r + 1 + 1)) a k) (ring (2 * r + 1 + 1)).zero) = _
    rw [DetChain.mul_zero]; rfl

theorem mod5_cases : ∀ q : Nat, ∃ s, q = 5 * s ∨ q = 5 * s + 1 ∨ q = 5 * s + 2 ∨ q = 5 * s + 3 ∨ q = 5 * s + 4
  | 0 => ⟨0, Or.inl rfl⟩
  | q + 1 => by
    match mod5_cases q with
    | ⟨s, h⟩ =>
      rcases h with h | h | h | h | h
      · exact ⟨s, Or.inr (Or.inl (by rw [h]))⟩
      · exact ⟨s, Or.inr (Or.inr (Or.inl (by rw [h])))⟩
      · exact ⟨s, Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]))))⟩
      · exact ⟨s, Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]))))⟩
      · exact ⟨s + 1, Or.inl (by rw [h]; lib_nat)⟩

theorem five_ne_zero (h5 : (2 * r + 1 + 1 + 1) ≠ 5) : (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one)))) ≠ (ring (2 * r + 1 + 1)).zero := fun e => by
  have e1 : castZ (ring (2 * r + 1 + 1)) 5 = (ring (2 * r + 1 + 1)).zero := by
    show (ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one ((ring (2 * r + 1 + 1)).add (ring (2 * r + 1 + 1)).one (ring (2 * r + 1 + 1)).zero)))) = _
    rw [DetChain.add_zero']; exact e
  match HasseDavenport.castZ_zero_dvd _ 5 e1 with
  | ⟨w, hw⟩ =>
    match EisenDiv.nat_dvd (2 * r + 1) 4 w hw with
    | ⟨q, hq⟩ =>
      cases q with
      | zero => exact Nat.noConfusion (hq.trans (Nat.zero_mul _))
      | succ q =>
        cases q with
        | zero => exact h5 ((Nat.one_mul _).symm.trans hq.symm)
        | succ q =>
          exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj
            (hq.trans (show (q + 1 + 1) * (2 * r + 1 + 1 + 1) = (2 * r * q + 4 * r + 3 * q) + 1 + 1 + 1 + 1 + 1 + 1 by lib_nat)))))))

theorem g_fixed (hpr : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = (2 * r + 1 + 1 + 1)) (h5 : (2 * r + 1 + 1 + 1) ≠ 5) (u : Zp (2 * r + 1 + 1)) (hu : (ring (2 * r + 1 + 1)).mul u u = (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))))) :
    pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (gg r) (2 * r + 1 + 1 + 1) = gg r := by
  have hu0 : u ≠ (ring (2 * r + 1 + 1)).zero := fun e => five_ne_zero r h5 (by rw [← hu, e, DetChain.mul_zero])
  rw [show (2 * r + 1 + 1 + 1) = 2 * (r + 1) + 1 by lib_nat]
  show (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul (pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (gg r) (2 * (r + 1))) (gg r) = gg r
  rw [← TwoPower.pwpow, show pw (Cyclo5.cyc5 (ring (2 * r + 1 + 1))) (gg r) 2 = (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul (gg r) (gg r) from by
      show (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul ((Cyclo5.cyc5 (ring (2 * r + 1 + 1))).mul (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one (gg r)) (gg r) = _; rw [(Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one_mul], g_sq, pw_embed5, ← hu,
    Euler.euler_square r hpr u hu0]
  exact (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).one_mul _

/-- **5 a square mod q ⇒ q ≡ ±1 (mod 5).** -/
theorem sq5_mod5 (hpr : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = (2 * r + 1 + 1 + 1)) (h5 : (2 * r + 1 + 1 + 1) ≠ 5) (u : Zp (2 * r + 1 + 1)) (hu : (ring (2 * r + 1 + 1)).mul u u = (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).one) ((ring (2 * r + 1 + 1)).one))))) :
    ∃ s, (2 * r + 1 + 1 + 1) = 5 * s + 1 ∨ (2 * r + 1 + 1 + 1) = 5 * s + 4 := by
  have hG := g_fixed r hpr h5 u hu
  rw [frob_g r hpr] at hG
  have bad : (Cyclo5.cyc5 (ring (2 * r + 1 + 1))).neg (gg r) = gg r → False := fun e => by
    have e1 : (ring (2 * r + 1 + 1)).neg ((ring (2 * r + 1 + 1)).neg (ring (2 * r + 1 + 1)).one) = (ring (2 * r + 1 + 1)).neg (ring (2 * r + 1 + 1)).one := congrArg Prod.fst e
    rw [DetChain.neg_neg'] at e1
    exact QChar.ne_pm r e1.symm
  match mod5_cases (2 * r + 1 + 1 + 1) with
  | ⟨s, h⟩ =>
    rcases h with h | h | h | h | h
    · exfalso
      cases hpr 5 ⟨s, by rw [h]; lib_nat⟩ with
      | inl e => exact Nat.noConfusion (Nat.succ.inj e)
      | inr e => exact h5 e.symm
    · exact ⟨s, Or.inl h⟩
    · exfalso; apply bad
      rw [show 1 * (2 * r + 1 + 1 + 1) = 5 * s + 2 by rw [h]; lib_nat, show 2 * (2 * r + 1 + 1 + 1) = 5 * (2 * s) + 4 by rw [h]; lib_nat,
        show 3 * (2 * r + 1 + 1 + 1) = 5 * (3 * s + 1) + 1 by rw [h]; lib_nat, show 4 * (2 * r + 1 + 1 + 1) = 5 * (4 * s + 1) + 3 by rw [h]; lib_nat,
        z_mod, z_mod, z_mod, z_mod, combo2] at hG
      exact hG
    · exfalso; apply bad
      rw [show 1 * (2 * r + 1 + 1 + 1) = 5 * s + 3 by rw [h]; lib_nat, show 2 * (2 * r + 1 + 1 + 1) = 5 * (2 * s + 1) + 1 by rw [h]; lib_nat,
        show 3 * (2 * r + 1 + 1 + 1) = 5 * (3 * s + 1) + 4 by rw [h]; lib_nat, show 4 * (2 * r + 1 + 1 + 1) = 5 * (4 * s + 2) + 2 by rw [h]; lib_nat,
        z_mod, z_mod, z_mod, z_mod, combo3] at hG
      exact hG
    · exact ⟨s, Or.inr h⟩

end Gauss5

#print axioms Gauss5.nsm_c5
#print axioms Gauss5.char_c5
#print axioms Gauss5.zz
#print axioms Gauss5.zmul
#print axioms Gauss5.pw_z_succ
#print axioms Gauss5.zp1
#print axioms Gauss5.zp2
#print axioms Gauss5.zp3
#print axioms Gauss5.zp4
#print axioms Gauss5.zp5
#print axioms Gauss5.z_mod
#print axioms Gauss5.gg
#print axioms Gauss5.g_sq
#print axioms Gauss5.scal_mul
#print axioms Gauss5.g_expr
#print axioms Gauss5.pw_neg_odd
#print axioms Gauss5.frob_g
#print axioms Gauss5.combo1
#print axioms Gauss5.combo2
#print axioms Gauss5.combo3
#print axioms Gauss5.combo4
#print axioms Gauss5.pw_embed5
#print axioms Gauss5.mod5_cases
#print axioms Gauss5.five_ne_zero
#print axioms Gauss5.g_fixed
#print axioms Gauss5.sq5_mod5
