/-
  lang/Eta32 — T47, cycle 557: **the 32a eta product as a product of two theta series, at every degree**.
  In every commutative ring with q^M = 0, with x = q^4:
    q·(x; x)_M²·(x²; x²)_M² = q · G(x) · T(x),
    G(x) = Σ_{m ≤ 4M} (−1)^m x^((m − 2M)²)  (Gauss),   T(x) = Σ_{j < 2M+2} (−1)^j (2j+1) x^(j² + j)  (Jacobi),
  i.e. η(4z)²η(8z)² = Σ_{n ∈ ℤ, j ≥ 0} (−1)^(n+j) (2j+1) q^(4n² + (2j+1)²) coefficientwise.

    od x T          ∏_{k<T} (1 − x^(2k+1))
    pp_split        (x; x)_(2T) = (x²; x²)_T · od x T
    jf_neg          the Gauss product ∏_{k<N}(q^(2k+1) − (1 + q^(4k+2)) + q^(2k+1)) = (−1)^N od q N²
    gauss_prod      G(q)·(q²; q²)_M = (q; q)_M²  when q^M = 0
    eta32
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.JacobiP

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

def od (x : R) : Nat → R
  | 0 => K.one
  | T + 1 => K.mul (od x T) (K.add K.one (K.neg (Frobenius.pw K x (2 * T + 1))))

theorem pp_split (x : R) : ∀ T, pp K x (2 * T) = K.mul (pp K (K.mul x x) T) (od K x T)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | T + 1 => by
    rw [show 2 * (T + 1) = 2 * T + 1 + 1 by lib_nat]
    show K.mul (K.mul (pp K x (2 * T)) (K.add K.one (K.neg (Frobenius.pw K x (2 * T + 1))))) (K.add K.one (K.neg (Frobenius.pw K x (2 * T + 1 + 1)))) =
      K.mul (K.mul (pp K (K.mul x x) T) (K.add K.one (K.neg (Frobenius.pw K (K.mul x x) (T + 1)))))
        (K.mul (od K x T) (K.add K.one (K.neg (Frobenius.pw K x (2 * T + 1)))))
    rw [pp_split x T, pwQ, show 2 * (T + 1) = 2 * T + 1 + 1 by lib_nat]
    lib_ring

theorem jf_neg (q : R) : ∀ N, jf K q (K.neg K.one) N = K.mul (Frobenius.pw K (K.neg K.one) N) (K.mul (od K q N) (od K q N))
  | 0 => by show K.one = K.mul K.one (K.mul K.one K.one); lib_ring
  | N + 1 => by
    show K.mul (jf K q (K.neg K.one) N) (K.add (K.add (Frobenius.pw K q (2 * N + 1)) (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) (K.neg K.one)))
        (K.mul (Frobenius.pw K q (2 * N + 1)) (K.mul (K.neg K.one) (K.neg K.one)))) =
      K.mul (K.mul (Frobenius.pw K (K.neg K.one) N) (K.neg K.one))
        (K.mul (K.mul (od K q N) (K.add K.one (K.neg (Frobenius.pw K q (2 * N + 1))))) (K.mul (od K q N) (K.add K.one (K.neg (Frobenius.pw K q (2 * N + 1))))))
    have e : Frobenius.pw K q (4 * N + 2) = K.mul (Frobenius.pw K q (2 * N + 1)) (Frobenius.pw K q (2 * N + 1)) :=
      (pw_join K q _ _ _ (by lib_nat)).symm
    rw [jf_neg q N, e]
    generalize Frobenius.pw K q (2 * N + 1) = A
    lib_ring

theorem gauss_prod (q : R) (M : Nat) (hq : Frobenius.pw K q M = K.zero) :
    K.mul (es K (fun m => Frobenius.pw K q (Ex (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1)) (pp K (K.mul q q) M) =
      K.mul (pp K q M) (pp K q M) := by
  have hQ : Frobenius.pw K (K.mul q q) M = K.zero := by
    rw [pwQ]; exact pw_zero_of_le K q M _ hq (Nat.le_trans (Nat.le_add_left M M) (Nat.le_of_eq (by lib_nat)))
  have s1 := pp_split K q (2 * M)
  have s2 : pp K (K.mul q q) (2 * M) = pp K (K.mul q q) M := by rw [show 2 * M = M + M by lib_nat, pp_stable K _ M hQ M]
  have s3 : pp K q (2 * (2 * M)) = pp K q M := by rw [show 2 * (2 * M) = M + 3 * M by lib_nat, pp_stable K q M hq]
  rw [s2, s3] at s1
  rw [gauss_mod K q M hq, jf_neg, pm_even, s1]
  lib_ring

/-- **η(4z)²η(8z)² = Gauss(q⁴)·Jacobi(q⁴)·q at every coefficient** (x = q⁴, x² = q⁸). -/
theorem eta32 (q : R) (M : Nat) (hq : Frobenius.pw K q M = K.zero) :
    K.mul q (K.mul (K.mul (pp K (Frobenius.pw K q 4) M) (pp K (Frobenius.pw K q 4) M))
      (K.mul (pp K (K.mul (Frobenius.pw K q 4) (Frobenius.pw K q 4)) M) (pp K (K.mul (Frobenius.pw K q 4) (Frobenius.pw K q 4)) M))) =
    K.mul q (K.mul (es K (fun m => Frobenius.pw K (Frobenius.pw K q 4) (Ex (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1))
      (T K (Frobenius.pw K q 4) (2 * M + 2))) := by
  have hx : Frobenius.pw K (Frobenius.pw K q 4) M = K.zero := by
    rw [TwoPower.pwpow]; exact pw_zero_of_le K q M _ hq (Nat.le_trans (Nat.le_add_left M (3 * M)) (Nat.le_of_eq (by lib_nat)))
  generalize Frobenius.pw K q 4 = x at hx ⊢
  have hX : Frobenius.pw K (K.mul x x) M = K.zero := by
    rw [pwQ]; exact pw_zero_of_le K x M _ hx (Nat.le_trans (Nat.le_add_left M M) (Nat.le_of_eq (by lib_nat)))
  have gp := gauss_prod K x M hx
  rw [jacobi_eta3 K x M hx, pp_stable K (K.mul x x) M hX 1]
  generalize es K (fun m => Frobenius.pw K x (Ex (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1) = G at gp ⊢
  generalize pp K (K.mul x x) M = P at gp ⊢
  calc _ = K.mul q (K.mul (K.mul (pp K x M) (pp K x M)) (K.mul P P)) := rfl
    _ = K.mul q (K.mul (K.mul G P) (K.mul P P)) := by rw [gp]
    _ = _ := by lib_ring

end QBinom

#print axioms QBinom.pp_split
#print axioms QBinom.jf_neg
#print axioms QBinom.gauss_prod
#print axioms QBinom.eta32
