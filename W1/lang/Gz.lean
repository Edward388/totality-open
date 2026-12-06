/-
  lang/Gz — T47, cycle 560: Gauss's theta sum as a sum over e ∈ ℤ (the list HeckeMult.zl K = [0, 1, −1, …, K, −K]):
    Σ_{m ≤ 2K} (−1)^m x^((m − K)²) = (−1)^K · Σ_{e ∈ zl K} (−1)^|e| x^(e²).

    gf e            (−1)^|e| x^(|e|²)
    ex_shift        Ex (N+1) (m+1) = Ex N m
    gz              the identity above (induction on K through es_shift, like JacobiP.w_zero)
    gz_even         for K = 2M the sign is +1
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.JacobiP
import W1.lang.HeckeMult

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R) (x : R)

def gfz (e : Int) : R := K.mul (Frobenius.pw K (K.neg K.one) (Int.natAbs e)) (Frobenius.pw K x (Int.natAbs e * Int.natAbs e))

def Bz (N : Nat) : R := YMChain.sumK K (gfz K x) (HeckeMult.zl N)

theorem Bz_succ (N : Nat) : Bz K x (N + 1) =
    K.add (Bz K x N) (K.add (gfz K x (Int.ofNat (N + 1))) (K.add (gfz K x (Int.negSucc N)) K.zero)) := by
  show YMChain.sumK K (gfz K x) (HeckeMult.zl N ++ [Int.ofNat (N + 1), Int.negSucc N]) = _
  rw [YMChain.sumK_append]; rfl

theorem ex_shift (N m : Nat) : Ex (N + 1) (m + 1) = Ex N m := by
  show (m + 1 - (N + 1)) * (m + 1 - (N + 1)) + (N + 1 - (m + 1)) * (N + 1 - (m + 1)) = (m - N) * (m - N) + (N - m) * (N - m)
  rw [LibInt.nsub_succ_succ, LibInt.nsub_succ_succ]

theorem gz : ∀ N, es K (fun m => Frobenius.pw K x (Ex N m)) (K.neg K.one) (2 * N + 1) =
    K.mul (Frobenius.pw K (K.neg K.one) N) (Bz K x N)
  | 0 => by
    show K.add K.zero (K.mul K.one K.one) = K.mul K.one (K.add (K.mul K.one K.one) K.zero); lib_ring
  | N + 1 => by
    have hc := es_congr K (fun m => Frobenius.pw K x (Ex (N + 1) (m + 1))) (fun m => Frobenius.pw K x (Ex N m)) (K.neg K.one)
      (fun m => congrArg (Frobenius.pw K x) (ex_shift N m)) (2 * N + 1)
    rw [show 2 * (N + 1) + 1 = (2 * N + 1 + 1) + 1 by lib_nat, es_shift]
    show K.add (Frobenius.pw K x (Ex (N + 1) 0)) (K.mul (K.neg K.one)
      (K.add (es K (fun m => Frobenius.pw K x (Ex (N + 1) (m + 1))) (K.neg K.one) (2 * N + 1))
        (K.mul (Frobenius.pw K x (Ex (N + 1) (2 * N + 1 + 1))) (Frobenius.pw K (K.neg K.one) (2 * N + 1))))) = _
    rw [hc, gz N, Bz_succ]
    have e0 : Ex (N + 1) 0 = (N + 1) * (N + 1) := (congrArg (fun t => Ex t 0) (show N + 1 = 0 + (N + 1) by lib_nat)).trans (ex_dn 0 (N + 1))
    have e1 : Ex (N + 1) (2 * N + 1 + 1) = (N + 1) * (N + 1) := by rw [show 2 * N + 1 + 1 = (N + 1) + (N + 1) by lib_nat, ex_up]
    rw [e0, e1, show Frobenius.pw K (K.neg K.one) (2 * N + 1) = K.mul (Frobenius.pw K (K.neg K.one) (2 * N)) (K.neg K.one) from rfl, pm_even]
    show _ = K.mul (K.mul (Frobenius.pw K (K.neg K.one) N) (K.neg K.one))
      (K.add (Bz K x N) (K.add (K.mul (K.mul (Frobenius.pw K (K.neg K.one) N) (K.neg K.one)) (Frobenius.pw K x ((N + 1) * (N + 1))))
        (K.add (K.mul (K.mul (Frobenius.pw K (K.neg K.one) N) (K.neg K.one)) (Frobenius.pw K x ((N + 1) * (N + 1)))) K.zero)))
    have hs := pm_sq K N
    generalize Frobenius.pw K (K.neg K.one) N = s at hs ⊢
    generalize Frobenius.pw K x ((N + 1) * (N + 1)) = A
    calc _ = K.add (K.add A A) (K.neg (K.mul s (Bz K x N))) := by lib_ring
      _ = K.add (K.mul (K.add A A) (K.mul s s)) (K.neg (K.mul s (Bz K x N))) := by rw [hs]; lib_ring
      _ = _ := by lib_ring

theorem gz_even (M : Nat) : es K (fun m => Frobenius.pw K x (Ex (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1) = Bz K x (2 * M) := by
  rw [gz, pm_even]; exact K.one_mul _

end QBinom

#print axioms QBinom.Bz_succ
#print axioms QBinom.ex_shift
#print axioms QBinom.gz
#print axioms QBinom.gz_even
