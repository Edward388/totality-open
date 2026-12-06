/-
  lang/Wt27a — T47, cycle 826: **27a, weight-one factor, product = pentagonal × pentagonal at every degree**.
  In every commutative ring with q^M = 0, x = q⁶, z = q¹⁸:
    q·(x; x)_M·(z; z)_M = q · Σ_{m ≤ 4M} (−1)^m x^((3j²+j)/2) · Σ_{m' ≤ 4M} (−1)^m' z^((3j'²+j')/2)   (j = m − 2M, j' = m' − 2M),
  i.e. η(6z)η(18z) = Σ_{j,k} (−1)^(j+k) q^(1 + 3j(3j+1) + 9k(3k+1)) (lang/Pent twice). With the reindexings measured in cycle 826
  (j + k even ↦ x² + 27y², x ≡ 1 mod 3; j + k odd ↦ 4x² + 2xy + 7y², 2x + 1 ≡ y mod 6) this is ½(θ_(x²+27y²) − θ_(4x²+2xy+7y²)).
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.Pent
import W1.lang.Eta36

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

/-- **η(6z)η(18z) as a product of two pentagonal series**, at every degree. -/
theorem wt27 (q : R) (M : Nat) (hq : Frobenius.pw K q M = K.zero) :
    K.mul q (K.mul (pp K (Frobenius.pw K q 6) M) (pp K (Frobenius.pw K q 18) M)) =
    K.mul q (K.mul (es K (fun m => Frobenius.pw K (Frobenius.pw K q 6) (2 * Ta (2 * M) m + Tb (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1))
      (es K (fun m => Frobenius.pw K (Frobenius.pw K q 18) (2 * Ta (2 * M) m + Tb (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1))) := by
  have hx : Frobenius.pw K (Frobenius.pw K q 6) M = K.zero := by
    rw [TwoPower.pwpow]; exact pw_zero_of_le K q M _ hq (Nat.le_trans (Nat.le_add_left M (5 * M)) (Nat.le_of_eq (by lib_nat)))
  have hz : Frobenius.pw K (Frobenius.pw K q 18) M = K.zero := by
    rw [TwoPower.pwpow]; exact pw_zero_of_le K q M _ hq (Nat.le_trans (Nat.le_add_left M (17 * M)) (Nat.le_of_eq (by lib_nat)))
  rw [pent K (Frobenius.pw K q 6) M hx, pent K (Frobenius.pw K q 18) M hz]

end QBinom

#print axioms QBinom.wt27
