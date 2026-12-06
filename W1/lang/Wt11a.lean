/-
  lang/Wt11a — T51 (G4 (b2) route): **11a, weight-one factor, product = pentagonal × pentagonal at every degree**.
  In every commutative ring with q^M = 0, x = q², z = q²²:
    q·(x; x)_M·(z; z)_M = q · Σ_{m ≤ 4M} (−1)^m x^((3j²+j)/2) · Σ_{m' ≤ 4M} (−1)^m' z^((3j'²+j')/2)   (j = m − 2M, j' = m' − 2M),
  i.e. η(2z)η(22z) = Σ_{j,k} (−1)^(j+k) q^(1 + j(3j+1) + 11k(3k+1)) (lang/Pent twice). Measured in data/t51: this equals
  ½(θ_(x²+11y²) − θ_(3x²+2xy+4y²)) and, for 3 ∤ n, ½Σ_(Nα=n) χ(α mod 2) over α ∈ ℤ[(1+√−11)/2] (port of lang/Wt27a).
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.Pent
import W1.lang.Eta36

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

/-- **η(2z)η(22z) as a product of two pentagonal series**, at every degree. -/
theorem wt11 (q : R) (M : Nat) (hq : Frobenius.pw K q M = K.zero) :
    K.mul q (K.mul (pp K (Frobenius.pw K q 2) M) (pp K (Frobenius.pw K q 22) M)) =
    K.mul q (K.mul (es K (fun m => Frobenius.pw K (Frobenius.pw K q 2) (2 * Ta (2 * M) m + Tb (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1))
      (es K (fun m => Frobenius.pw K (Frobenius.pw K q 22) (2 * Ta (2 * M) m + Tb (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1))) := by
  have hx : Frobenius.pw K (Frobenius.pw K q 2) M = K.zero := by
    rw [TwoPower.pwpow]; exact pw_zero_of_le K q M _ hq (Nat.le_trans (Nat.le_add_left M (1 * M)) (Nat.le_of_eq (by lib_nat)))
  have hz : Frobenius.pw K (Frobenius.pw K q 22) M = K.zero := by
    rw [TwoPower.pwpow]; exact pw_zero_of_le K q M _ hq (Nat.le_trans (Nat.le_add_left M (21 * M)) (Nat.le_of_eq (by lib_nat)))
  rw [pent K (Frobenius.pw K q 2) M hx, pent K (Frobenius.pw K q 22) M hz]

end QBinom

#print axioms QBinom.wt11
