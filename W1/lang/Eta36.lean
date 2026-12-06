/-
  lang/Eta36 — T47, cycle 572: **the 36a eta product as Euler × Jacobi at every degree**. In every commutative ring with q^M = 0,
  x = q⁶, s = q³:
    q·(x; x)_M⁴ = q · Σ_{m ≤ 4M} (−1)^m x^((3j²+j)/2) · Σ_{i < 2M+2} (−1)^i (2i+1) s^(i² + i)      (j = m − 2M),
  i.e. η(6z)⁴ = Σ_{j ∈ ℤ, i ≥ 0} (−1)^(j+i) (2i+1) q^(1 + 3j(3j+1) + 3i(i+1)) = Σ (−1)^(j+i)(2i+1) q^(((6j+1)² + 3(2i+1)²)/4).
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.Pent

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

theorem eta36 (q : R) (M : Nat) (hq : Frobenius.pw K q M = K.zero) :
    K.mul q (K.mul (K.mul (pp K (Frobenius.pw K q 6) M) (pp K (Frobenius.pw K q 6) M))
      (K.mul (pp K (Frobenius.pw K q 6) M) (pp K (Frobenius.pw K q 6) M))) =
    K.mul q (K.mul (es K (fun m => Frobenius.pw K (Frobenius.pw K q 6) (2 * Ta (2 * M) m + Tb (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1))
      (T K (Frobenius.pw K q 3) (2 * M + 2))) := by
  have hx : Frobenius.pw K (Frobenius.pw K q 6) M = K.zero := by
    rw [TwoPower.pwpow]; exact pw_zero_of_le K q M _ hq (Nat.le_trans (Nat.le_add_left M (5 * M)) (Nat.le_of_eq (by lib_nat)))
  have hs : Frobenius.pw K (Frobenius.pw K q 3) M = K.zero := by
    rw [TwoPower.pwpow]; exact pw_zero_of_le K q M _ hq (Nat.le_trans (Nat.le_add_left M (2 * M)) (Nat.le_of_eq (by lib_nat)))
  have e6 : K.mul (Frobenius.pw K q 3) (Frobenius.pw K q 3) = Frobenius.pw K q 6 := pw_sum K q 3 3 6 rfl
  rw [pent K _ M hx, jacobi_eta3 K _ M hs, e6, pp_stable K _ M hx 1]
  lib_ring

end QBinom

#print axioms QBinom.eta36
