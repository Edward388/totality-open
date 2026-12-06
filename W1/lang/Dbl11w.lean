/-
  lang/Dbl11w — T51 (11a weight-one factor; port of lang/Dbl27w): **[q^(n+1)] η(2z)η(22z) over ℤ as an explicit double sum**
    [q^(n+1)] = Σ_{j ∈ zl(2M)} (−1)^|j| Σ_{k ∈ zl(2M)} (−1)^|k| δ(22G(k) + 2G(j), n),   G = Gj g36,  n + 1 < M,
  from Trunc.coef11w (Coef11w) by unfolding the shifts (Dbl27w.shn_sumK, Hecke32.shn_add/shn_smul/shn_shn, Coef36.shn_delta).
    dbl11d, dbl11
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.Coef11w
import W1.lang.Dbl27w
import W1.lib.RingTac

namespace Hecke36

open DetChain YMChain FiniteRecChain Hecke32

/-- the coefficient as an explicit signed double count. -/
def dbl11d (M n : Nat) : Int :=
  sumK Z (fun j => Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs j))
    (sumK Z (fun k => Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs k))
      (delta Z (22 * QBinom.Gj g36 k + 2 * QBinom.Gj g36 j) n)) (HeckeMult.zl (2 * M)))) (HeckeMult.zl (2 * M))

/-- **[q^(n+1)] η(2z)η(22z) = dbl11d M n** (n + 1 < M). -/
theorem dbl11 (M n : Nat) (hn : n + 1 < M) :
    Trunc.nth Z M ((Trunc.TR Z M).mul (Trunc.qe Z M) ((Trunc.TR Z M).mul (QBinom.pp (Trunc.TR Z M) (Frobenius.pw (Trunc.TR Z M) (Trunc.qe Z M) 2) M)
      (QBinom.pp (Trunc.TR Z M) (Frobenius.pw (Trunc.TR Z M) (Trunc.qe Z M) 22) M))) (n + 1) = dbl11d M n := by
  rw [Trunc.coef11w Z M n hn]
  apply sumK_ext
  intro j
  show Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs j))
      (Trunc.shn Z (2 * QBinom.Gj g36 j) (fun i => sumK Z (fun k => Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs k))
        (Trunc.shn Z (22 * QBinom.Gj g36 k) (Trunc.nth Z M (Trunc.TR Z M).one) i)) (HeckeMult.zl (2 * M))) n) = _
  have hnM : n < M := Nat.lt_of_succ_lt hn
  rw [Trunc.shn_congr Z (2 * QBinom.Gj g36 j) _
      (fun i => sumK Z (fun k => Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs k))
        (Trunc.shn Z (22 * QBinom.Gj g36 k) (GLnLocal.delta Z) i)) (HeckeMult.zl (2 * M))) n (fun i hi => by
      apply sumK_ext
      intro k
      rw [Trunc.shn_congr Z (22 * QBinom.Gj g36 k) (Trunc.nth Z M (Trunc.TR Z M).one) (GLnLocal.delta Z) i (fun i' hi' =>
        Trunc.nth_pw Z M 0 i' (Nat.lt_of_le_of_lt hi' (Nat.lt_of_le_of_lt hi hnM)))]),
    shn_sumK]
  apply congrArg
  apply sumK_ext
  intro k
  rw [shn_smul, shn_shn, shn_delta]

end Hecke36

#print axioms Hecke36.dbl11d
#print axioms Hecke36.dbl11
