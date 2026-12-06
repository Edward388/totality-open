/-
  lang/Eta36C — T47, cycle 573: the coefficient of qⁿ (1 ≤ n < M) of η(6z)⁴ in R[q]/(q^M) as an explicit double sum:
    [qⁿ] = Σ_{m ≤ 4M} (−1)^m · tcd 3 (2M+2) (n − 1 − 6·(2Ta + Tb)(2M, m)),
    tcd d J i = Σ_{i' < J} (−1)^i' (2i'+1) [d(i'² + i') = i].

    tcd, nth_Td             coefficients of the Jacobi sum T(q^d)
    nth_es_mul              coefficients of (Σ_m (−1)^m x^(E m))·b for x = q^d
    eta36_coef
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.Eta36
import W1.lang.Eta32C

namespace Trunc

open GLnLocal

variable {R : Type} (K : DetChain.CRing R)

def tcd (d : Nat) : Nat → Nat → R
  | 0, _ => K.zero
  | J + 1, i => K.add (tcd d J i) (K.mul (Frobenius.pw K (K.neg K.one) J) (K.mul (Cheb.emb K (2 * J + 1)) (shn K (d * (J * J + J)) (delta K) i)))

variable (M : Nat)

theorem nth_Td (d : Nat) : ∀ J i, i < M → nth K M (QBinom.T (TR K M) (Frobenius.pw (TR K M) (qe K M) d) J) i = tcd K d J i
  | 0, i, hi => nth_zero K M i hi
  | J + 1, i, hi => by
    show nth K M ((TR K M).add (QBinom.T (TR K M) (Frobenius.pw (TR K M) (qe K M) d) J)
      ((TR K M).mul (Frobenius.pw (TR K M) ((TR K M).neg (TR K M).one) J) ((TR K M).mul (Cheb.emb (TR K M) (2 * J + 1))
        (Frobenius.pw (TR K M) (Frobenius.pw (TR K M) (qe K M) d) (J * J + J))))) i = _
    rw [nth_add K M _ _ i hi, nth_Td d J i hi, sc_mul K M _ _ (sc_pw K M _ _ (sc_negone K M) J) _ i hi,
      sc_mul K M _ _ (sc_emb K M (2 * J + 1)) _ i hi, TwoPower.pwpow, nth_pw K M _ i hi]
    rfl

theorem nth_es_mul (d : Nat) (E : Nat → Nat) (b : Tup R M) (n : Nat) (hn : n < M) : ∀ L,
    nth K M ((TR K M).mul (QBinom.es (TR K M) (fun m => Frobenius.pw (TR K M) (Frobenius.pw (TR K M) (qe K M) d) (E m))
      ((TR K M).neg (TR K M).one) L) b) n =
    QBinom.es K (fun m => shn K (d * E m) (nth K M b) n) (K.neg K.one) L
  | 0 => by
    show nth K M ((TR K M).mul (TR K M).zero b) n = K.zero
    rw [DetChain.zero_mul', nth_zero K M n hn]
  | L + 1 => by
    show nth K M ((TR K M).mul ((TR K M).add (QBinom.es (TR K M) _ _ L)
      ((TR K M).mul (Frobenius.pw (TR K M) (Frobenius.pw (TR K M) (qe K M) d) (E L)) (Frobenius.pw (TR K M) ((TR K M).neg (TR K M).one) L))) b) n =
      K.add (QBinom.es K _ (K.neg K.one) L) (K.mul (shn K (d * E L) (nth K M b) n) (Frobenius.pw K (K.neg K.one) L))
    rw [DetChain.right_distrib, nth_add K M _ _ n hn, nth_es_mul d E b n hn L]
    have e : (TR K M).mul ((TR K M).mul (Frobenius.pw (TR K M) (Frobenius.pw (TR K M) (qe K M) d) (E L)) (Frobenius.pw (TR K M) ((TR K M).neg (TR K M).one) L)) b =
        (TR K M).mul (Frobenius.pw (TR K M) ((TR K M).neg (TR K M).one) L) ((TR K M).mul (Frobenius.pw (TR K M) (qe K M) (d * E L)) b) := by
      rw [TwoPower.pwpow]; lib_ring
    rw [e, sc_mul K M _ _ (sc_pw K M _ _ (sc_negone K M) L) _ n hn, nth_pwmul K M _ _ n hn]
    lib_ring

theorem eta36_coef (n : Nat) (hn : n + 1 < M) :
    nth K M ((TR K M).mul (qe K M) ((TR K M).mul
      ((TR K M).mul (QBinom.pp (TR K M) (Frobenius.pw (TR K M) (qe K M) 6) M) (QBinom.pp (TR K M) (Frobenius.pw (TR K M) (qe K M) 6) M))
      ((TR K M).mul (QBinom.pp (TR K M) (Frobenius.pw (TR K M) (qe K M) 6) M) (QBinom.pp (TR K M) (Frobenius.pw (TR K M) (qe K M) 6) M)))) (n + 1) =
    QBinom.es K (fun m => shn K (6 * (2 * QBinom.Ta (2 * M) m + QBinom.Tb (2 * M) m)) (tcd K 3 (2 * M + 2)) n) (K.neg K.one) (2 * (2 * M) + 1) := by
  rw [QBinom.eta36 (TR K M) (qe K M) M (qe_nil K M), nth_qmul K M _ _ hn]
  show nth K M _ n = _
  rw [nth_es_mul K M 6 _ _ n (Nat.lt_of_succ_lt hn)]
  apply QBinom.es_congr
  intro m
  exact shn_congr K _ _ _ n (fun i hi => nth_Td K M 3 _ i (Nat.lt_of_le_of_lt hi (Nat.lt_of_succ_lt hn)))

end Trunc

#print axioms Trunc.nth_Td
#print axioms Trunc.nth_es_mul
#print axioms Trunc.eta36_coef
