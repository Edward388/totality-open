/-
  lang/Eta11wC — T51 (G4 (b2) route; port of lang/Eta27wC): **the coefficient of q^(n+1) in η(2z)η(22z) in R[q]/(q^M) as a double sum**
  (the Eta36C step for 11a's weight-one factor):
    [q^(n+1)] = Σ_{m ≤ 4M} (−1)^m Σ_{m' ≤ 4M} (−1)^m' [2E(m) + 22E(m') = n],   E(m) = (2Ta + Tb)(2M, m),
  written as es(fun m => shn (6E m) (fun i => es(fun m' => shn (22E m') (nth 1) i))) — QBinom.wt11 and Trunc.nth_es_mul twice.
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.Eta36C
import W1.lang.Wt11a

namespace Trunc

open GLnLocal

variable {R : Type} (K : DetChain.CRing R) (M : Nat)

/-- **[q^(n+1)] η(2z)η(22z) as a double pentagonal sum.** -/
theorem eta11w_coef (n : Nat) (hn : n + 1 < M) :
    nth K M ((TR K M).mul (qe K M) ((TR K M).mul (QBinom.pp (TR K M) (Frobenius.pw (TR K M) (qe K M) 2) M)
      (QBinom.pp (TR K M) (Frobenius.pw (TR K M) (qe K M) 22) M))) (n + 1) =
    QBinom.es K (fun m => shn K (2 * (2 * QBinom.Ta (2 * M) m + QBinom.Tb (2 * M) m))
      (fun i => QBinom.es K (fun m' => shn K (22 * (2 * QBinom.Ta (2 * M) m' + QBinom.Tb (2 * M) m')) (nth K M (TR K M).one) i)
        (K.neg K.one) (2 * (2 * M) + 1)) n) (K.neg K.one) (2 * (2 * M) + 1) := by
  rw [QBinom.wt11 (TR K M) (qe K M) M (qe_nil K M), nth_qmul K M _ _ hn]
  show nth K M _ n = _
  rw [nth_es_mul K M 2 _ _ n (Nat.lt_of_succ_lt hn)]
  apply QBinom.es_congr
  intro m
  apply shn_congr K _ _ _ n
  intro i hi
  have hiM : i < M := Nat.lt_of_le_of_lt hi (Nat.lt_of_succ_lt hn)
  rw [← nth_es_mul K M 22 (fun m' => 2 * QBinom.Ta (2 * M) m' + QBinom.Tb (2 * M) m') (TR K M).one i hiM (2 * (2 * M) + 1),
    (TR K M).mul_comm, (TR K M).one_mul]

end Trunc

#print axioms Trunc.eta11w_coef
