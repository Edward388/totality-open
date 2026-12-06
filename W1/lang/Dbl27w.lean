/-
  lang/Dbl27w — T47, cycle 827 (27a weight-one factor): **[q^(n+1)] η(6z)η(18z) over ℤ as an explicit double sum**
    [q^(n+1)] = Σ_{j ∈ zl(2M)} (−1)^|j| Σ_{k ∈ zl(2M)} (−1)^|k| δ(18G(k) + 6G(j), n),   G = Gj g36,  n + 1 < M,
  from Trunc.coef27w (Coef27w) by unfolding the shifts (Hecke32.shn_add/shn_smul/shn_shn, Coef36.shn_delta, TruncQ.nth_pw).
    shn_sumK   a shift commutes with a finite sum
    dbl27      the double sum
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.Coef27w
import W1.lang.Coef36
import W1.lib.RingTac

namespace Hecke36

open DetChain YMChain FiniteRecChain Hecke32

theorem shn_sumK (E k : Nat) (f : Int → Nat → Int) : ∀ L : List Int,
    Trunc.shn Z E (fun i => sumK Z (fun j => f j i) L) k = sumK Z (fun j => Trunc.shn Z E (f j) k) L
  | [] => shn_zero E k
  | a :: L => by
    show Trunc.shn Z E (fun i => Z.add (f a i) (sumK Z (fun j => f j i) L)) k = Z.add (Trunc.shn Z E (f a) k) (sumK Z (fun j => Trunc.shn Z E (f j) k) L)
    rw [shn_add, shn_sumK E k f L]

/-- the coefficient as an explicit signed double count. -/
def dbl (M n : Nat) : Int :=
  sumK Z (fun j => Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs j))
    (sumK Z (fun k => Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs k))
      (delta Z (18 * QBinom.Gj g36 k + 6 * QBinom.Gj g36 j) n)) (HeckeMult.zl (2 * M)))) (HeckeMult.zl (2 * M))

/-- **[q^(n+1)] η(6z)η(18z) = dbl M n** (n + 1 < M). -/
theorem dbl27 (M n : Nat) (hn : n + 1 < M) :
    Trunc.nth Z M ((Trunc.TR Z M).mul (Trunc.qe Z M) ((Trunc.TR Z M).mul (QBinom.pp (Trunc.TR Z M) (Frobenius.pw (Trunc.TR Z M) (Trunc.qe Z M) 6) M)
      (QBinom.pp (Trunc.TR Z M) (Frobenius.pw (Trunc.TR Z M) (Trunc.qe Z M) 18) M))) (n + 1) = dbl M n := by
  rw [Trunc.coef27w Z M n hn]
  apply sumK_ext
  intro j
  show Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs j))
      (Trunc.shn Z (6 * QBinom.Gj g36 j) (fun i => sumK Z (fun k => Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs k))
        (Trunc.shn Z (18 * QBinom.Gj g36 k) (Trunc.nth Z M (Trunc.TR Z M).one) i)) (HeckeMult.zl (2 * M))) n) = _
  have hnM : n < M := Nat.lt_of_succ_lt hn
  rw [Trunc.shn_congr Z (6 * QBinom.Gj g36 j) _
      (fun i => sumK Z (fun k => Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs k))
        (Trunc.shn Z (18 * QBinom.Gj g36 k) (GLnLocal.delta Z) i)) (HeckeMult.zl (2 * M))) n (fun i hi => by
      apply sumK_ext
      intro k
      rw [Trunc.shn_congr Z (18 * QBinom.Gj g36 k) (Trunc.nth Z M (Trunc.TR Z M).one) (GLnLocal.delta Z) i (fun i' hi' =>
        Trunc.nth_pw Z M 0 i' (Nat.lt_of_le_of_lt hi' (Nat.lt_of_le_of_lt hi hnM)))]),
    shn_sumK]
  apply congrArg
  apply sumK_ext
  intro k
  rw [shn_smul, shn_shn, shn_delta]

end Hecke36

#print axioms Hecke36.shn_sumK
#print axioms Hecke36.dbl27
