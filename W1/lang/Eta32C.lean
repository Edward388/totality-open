/-
  lang/Eta32C — T47, cycle 562: the n-th coefficient of η(4z)²η(8z)² (truncated product in R[q]/(q^M), n < M) as an explicit double sum:
    nth (q·(q⁴;q⁴)_M²(q⁸;q⁸)_M²) n = Σ_{e ∈ zl (2M)} (−1)^|e| · tc (2M+2) (n − 4e² − 1),
    tc J i = Σ_{j<J} (−1)^j (2j+1) [4(j² + j) = i].

    shn_congr      shn E f n only depends on f at ≤ n
    nth_T          coefficients of the Jacobi sum T(q⁴)
    eta32_coef
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.TruncC

namespace Trunc

open GLnLocal

variable {R : Type} (K : DetChain.CRing R)

theorem shn_congr : ∀ E (f g : Nat → R) n, (∀ i, i ≤ n → f i = g i) → shn K E f n = shn K E g n
  | 0, _, _, n, h => h n (Nat.le_refl n)
  | _ + 1, _, _, 0, _ => rfl
  | E + 1, f, g, n + 1, h => shn_congr E f g n (fun i hi => h i (Nat.le_succ_of_le hi))

def tc : Nat → Nat → R
  | 0, _ => K.zero
  | J + 1, i => K.add (tc J i) (K.mul (Frobenius.pw K (K.neg K.one) J) (K.mul (Cheb.emb K (2 * J + 1)) (shn K (4 * (J * J + J)) (delta K) i)))

variable (M : Nat)

theorem nth_T : ∀ J i, i < M → nth K M (QBinom.T (TR K M) (Frobenius.pw (TR K M) (qe K M) 4) J) i = tc K J i
  | 0, i, hi => nth_zero K M i hi
  | J + 1, i, hi => by
    show nth K M ((TR K M).add (QBinom.T (TR K M) (Frobenius.pw (TR K M) (qe K M) 4) J)
      ((TR K M).mul (Frobenius.pw (TR K M) ((TR K M).neg (TR K M).one) J) ((TR K M).mul (Cheb.emb (TR K M) (2 * J + 1))
        (Frobenius.pw (TR K M) (Frobenius.pw (TR K M) (qe K M) 4) (J * J + J))))) i = _
    rw [nth_add K M _ _ i hi, nth_T J i hi, sc_mul K M _ _ (sc_pw K M _ _ (sc_negone K M) J) _ i hi,
      sc_mul K M _ _ (sc_emb K M (2 * J + 1)) _ i hi, TwoPower.pwpow, nth_pw K M _ i hi]
    rfl

theorem eta32_coef (n : Nat) (hn : n < M) :
    nth K M ((TR K M).mul (qe K M) ((TR K M).mul
      ((TR K M).mul (QBinom.pp (TR K M) (Frobenius.pw (TR K M) (qe K M) 4) M) (QBinom.pp (TR K M) (Frobenius.pw (TR K M) (qe K M) 4) M))
      ((TR K M).mul (QBinom.pp (TR K M) ((TR K M).mul (Frobenius.pw (TR K M) (qe K M) 4) (Frobenius.pw (TR K M) (qe K M) 4)) M)
        (QBinom.pp (TR K M) ((TR K M).mul (Frobenius.pw (TR K M) (qe K M) 4) (Frobenius.pw (TR K M) (qe K M) 4)) M)))) n =
    YMChain.sumK K (fun e => K.mul (Frobenius.pw K (K.neg K.one) (Int.natAbs e))
      (shn K (4 * (Int.natAbs e * Int.natAbs e) + 1) (tc K (2 * M + 2)) n)) (HeckeMult.zl (2 * M)) := by
  rw [QBinom.eta32 (TR K M) (qe K M) M (qe_nil K M), QBinom.gz_even]
  generalize hx : Frobenius.pw (TR K M) (qe K M) 4 = x
  generalize hT : QBinom.T (TR K M) x (2 * M + 2) = Tx
  have e1 : (TR K M).mul (qe K M) ((TR K M).mul (QBinom.Bz (TR K M) x (2 * M)) Tx) =
      YMChain.sumK (TR K M) (fun e => (TR K M).mul (Frobenius.pw (TR K M) ((TR K M).neg (TR K M).one) (Int.natAbs e))
        ((TR K M).mul (Frobenius.pw (TR K M) (qe K M) (4 * (Int.natAbs e * Int.natAbs e) + 1)) Tx)) (HeckeMult.zl (2 * M)) := by
    show (TR K M).mul (qe K M) ((TR K M).mul (YMChain.sumK (TR K M) (QBinom.gfz (TR K M) x) (HeckeMult.zl (2 * M))) Tx) = _
    rw [YMChain.sumK_mul, YMChain.mul_sumK]
    apply YMChain.sumK_ext
    intro e
    show (TR K M).mul (qe K M) ((TR K M).mul ((TR K M).mul (Frobenius.pw (TR K M) ((TR K M).neg (TR K M).one) (Int.natAbs e))
      (Frobenius.pw (TR K M) x (Int.natAbs e * Int.natAbs e))) Tx) = _
    rw [← hx, TwoPower.pwpow]
    show _ = (TR K M).mul (Frobenius.pw (TR K M) ((TR K M).neg (TR K M).one) (Int.natAbs e))
      ((TR K M).mul ((TR K M).mul (Frobenius.pw (TR K M) (qe K M) (4 * (Int.natAbs e * Int.natAbs e))) (qe K M)) Tx)
    lib_ring
  rw [e1, nth_sumK K M _ n hn]
  apply YMChain.sumK_ext
  intro e
  rw [sc_mul K M _ _ (sc_pw K M _ _ (sc_negone K M) _) _ n hn, nth_pwmul K M _ _ n hn,
    shn_congr K _ (nth K M Tx) (tc K (2 * M + 2)) n (fun i hi => by rw [← hT, ← hx]; exact nth_T K M _ i (Nat.lt_of_le_of_lt hi hn))]

end Trunc

#print axioms Trunc.shn_congr
#print axioms Trunc.nth_T
#print axioms Trunc.eta32_coef
