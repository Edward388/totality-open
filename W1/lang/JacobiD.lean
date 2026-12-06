/-
  lang/JacobiD — T47, cycle 550: the z·d/dz of the finite triple product, toward Jacobi's η³.

    em f z L        Σ_{m<L} m·f(m) z^m
    em_rec          for the three-term recursion b′ = A b + C b(·−1) + A b(·−2):
                    em b′ (L+2) = A·em b (L+2) + Cz·(em b (L+1) + es b (L+1)) + Az²·(em b L + 2·es b L)
    dj              D_N := em (bj N) z (2N+1) satisfies D_(N+1) = f_N(z)·D_N + (Cz + 2Az²)·jf N
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.GaussMod

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

def em (f : Nat → R) (z : R) : Nat → R
  | 0 => K.zero
  | L + 1 => K.add (em f z L) (K.mul (Cheb.emb K L) (K.mul (f L) (Frobenius.pw K z L)))

theorem em_rec (b b' : Nat → R) (A C z : R) (h0 : b' 0 = K.mul A (b 0)) (h1 : b' 1 = K.add (K.mul A (b 1)) (K.mul C (b 0)))
    (h2 : ∀ m, b' (m + 2) = K.add (K.add (K.mul A (b (m + 2))) (K.mul C (b (m + 1)))) (K.mul A (b m))) : ∀ L,
    em K b' z (L + 2) = K.add (K.add (K.mul A (em K b z (L + 2))) (K.mul (K.mul C z) (K.add (em K b z (L + 1)) (es K b z (L + 1)))))
      (K.mul (K.mul A (K.mul z z)) (K.add (em K b z L) (K.add (es K b z L) (es K b z L))))
  | 0 => by
    show K.add (K.add K.zero (K.mul (Cheb.emb K 0) (K.mul (b' 0) (Frobenius.pw K z 0)))) (K.mul (Cheb.emb K 1) (K.mul (b' 1) (Frobenius.pw K z 1))) = _
    rw [h0, h1]
    show K.add (K.add K.zero (K.mul K.zero (K.mul (K.mul A (b 0)) K.one))) (K.mul (K.add K.zero K.one) (K.mul (K.add (K.mul A (b 1)) (K.mul C (b 0))) (K.mul K.one z))) =
      K.add (K.add (K.mul A (K.add (K.add K.zero (K.mul K.zero (K.mul (b 0) K.one))) (K.mul (K.add K.zero K.one) (K.mul (b 1) (K.mul K.one z)))))
        (K.mul (K.mul C z) (K.add (K.add K.zero (K.mul K.zero (K.mul (b 0) K.one))) (K.add K.zero (K.mul (b 0) K.one)))))
        (K.mul (K.mul A (K.mul z z)) (K.add K.zero (K.add K.zero K.zero)))
    lib_ring
  | L + 1 => by
    show K.add (em K b' z (L + 2)) (K.mul (Cheb.emb K (L + 2)) (K.mul (b' (L + 2)) (Frobenius.pw K z (L + 2)))) =
      K.add (K.add (K.mul A (K.add (em K b z (L + 2)) (K.mul (Cheb.emb K (L + 2)) (K.mul (b (L + 2)) (Frobenius.pw K z (L + 2))))))
        (K.mul (K.mul C z) (K.add (K.add (em K b z (L + 1)) (K.mul (Cheb.emb K (L + 1)) (K.mul (b (L + 1)) (Frobenius.pw K z (L + 1)))))
          (K.add (es K b z (L + 1)) (K.mul (b (L + 1)) (Frobenius.pw K z (L + 1)))))))
        (K.mul (K.mul A (K.mul z z)) (K.add (K.add (em K b z L) (K.mul (Cheb.emb K L) (K.mul (b L) (Frobenius.pw K z L))))
          (K.add (K.add (es K b z L) (K.mul (b L) (Frobenius.pw K z L))) (K.add (es K b z L) (K.mul (b L) (Frobenius.pw K z L))))))
    rw [em_rec b b' A C z h0 h1 h2 L, h2 L]
    have e2 : Frobenius.pw K z (L + 2) = K.mul (K.mul (Frobenius.pw K z L) z) z := rfl
    have e1 : Frobenius.pw K z (L + 1) = K.mul (Frobenius.pw K z L) z := rfl
    have n2 : Cheb.emb K (L + 2) = K.add (K.add (Cheb.emb K L) K.one) K.one := rfl
    have n1 : Cheb.emb K (L + 1) = K.add (Cheb.emb K L) K.one := rfl
    rw [e2, e1, n2, n1]
    generalize Frobenius.pw K z L = P
    generalize Cheb.emb K L = E
    lib_ring

variable (q : R)

theorem dj (z : R) (N : Nat) :
    em K (bj K q (N + 1)) z (2 * (N + 1) + 1) =
      K.add (K.mul (K.add (K.add (Frobenius.pw K q (2 * N + 1)) (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) z))
        (K.mul (Frobenius.pw K q (2 * N + 1)) (K.mul z z))) (em K (bj K q N) z (2 * N + 1)))
      (K.mul (K.add (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) z) (K.mul (K.add (Frobenius.pw K q (2 * N + 1)) (Frobenius.pw K q (2 * N + 1))) (K.mul z z)))
        (jf K q z N)) := by
  have hr := em_rec K (bj K q N) (bj K q (N + 1)) (Frobenius.pw K q (2 * N + 1)) (K.add K.one (Frobenius.pw K q (4 * N + 2))) z
    rfl rfl (fun m => rfl) (2 * N + 1)
  rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 2 by lib_nat, hr]
  have hz : ∀ t, bj K q N (2 * N + 1 + t) = K.zero := fun t => bj_big K q N _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ t))
  have emx : ∀ t, em K (bj K q N) z (2 * N + 1 + t) = em K (bj K q N) z (2 * N + 1) := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
      show K.add (em K (bj K q N) z (2 * N + 1 + t)) (K.mul _ (K.mul (bj K q N (2 * N + 1 + t)) _)) = _
      rw [ih, hz t]; lib_ring
  rw [show 2 * N + 1 + 2 = (2 * N + 1) + 2 from rfl, emx 2, emx 1, es_ext K _ z _ hz 1, ev_jtp]
  lib_ring

/-- f_N(−q) = −q(1 − q^(2N))(1 − q^(2N+2)). -/
theorem f_at (N : Nat) : K.add (K.add (Frobenius.pw K q (2 * N + 1)) (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) (K.neg q)))
      (K.mul (Frobenius.pw K q (2 * N + 1)) (K.mul (K.neg q) (K.neg q))) =
    K.mul (K.neg q) (K.mul (K.add K.one (K.neg (Frobenius.pw K q (2 * N)))) (K.add K.one (K.neg (Frobenius.pw K q (2 * N + 2))))) := by
  have e1 : Frobenius.pw K q (2 * N + 1) = K.mul (Frobenius.pw K q (2 * N)) q := rfl
  have e2 : Frobenius.pw K q (2 * N + 2) = K.mul (K.mul (Frobenius.pw K q (2 * N)) q) q := rfl
  have e4 : Frobenius.pw K q (4 * N + 2) = K.mul (K.mul (K.mul (Frobenius.pw K q (2 * N)) (Frobenius.pw K q (2 * N))) q) q := by
    rw [show 4 * N + 2 = (2 * N + 2 * N) + 1 + 1 by lib_nat]
    show K.mul (K.mul (Frobenius.pw K q (2 * N + 2 * N)) q) q = _
    rw [HasseCM.pw_add']
  rw [e1, e2, e4]
  generalize Frobenius.pw K q (2 * N) = P
  lib_ring

theorem jf_zero (N : Nat) : jf K q (K.neg q) (N + 1) = K.zero := by
  induction N with
  | zero =>
    show K.mul K.one _ = K.zero
    rw [f_at K q 0]; show K.mul K.one (K.mul (K.neg q) (K.mul (K.add K.one (K.neg K.one)) _)) = K.zero; lib_ring
  | succ N ih => show K.mul (jf K q (K.neg q) (N + 1)) _ = K.zero; rw [ih]; lib_ring

/-- D_(N+1)(−q) by recursion: jd 0 = −q(1 − q²), jd (N+1) = jd N · f_(N+1)(−q). -/
def jd : Nat → R
  | 0 => K.mul (K.neg q) (K.add K.one (K.neg (K.mul q q)))
  | N + 1 => K.mul (jd N) (K.mul (K.neg q) (K.mul (K.add K.one (K.neg (Frobenius.pw K q (2 * (N + 1)))))
      (K.add K.one (K.neg (Frobenius.pw K q (2 * (N + 1) + 2))))))

theorem dj_at : ∀ N, em K (bj K q (N + 1)) (K.neg q) (2 * (N + 1) + 1) = jd K q N
  | 0 => by
    rw [dj]
    show K.add (K.mul _ (K.add K.zero (K.mul (Cheb.emb K 0) (K.mul (bj K q 0 0) (Frobenius.pw K (K.neg q) 0))))) (K.mul _ K.one) = _
    show K.add (K.mul (K.add (K.add (K.mul K.one q) (K.mul (K.add K.one (K.mul (K.mul K.one q) q)) (K.neg q))) (K.mul (K.mul K.one q) (K.mul (K.neg q) (K.neg q))))
      (K.add K.zero (K.mul K.zero (K.mul K.one K.one))))
      (K.mul (K.add (K.mul (K.add K.one (K.mul (K.mul K.one q) q)) (K.neg q)) (K.mul (K.add (K.mul K.one q) (K.mul K.one q)) (K.mul (K.neg q) (K.neg q)))) K.one) =
      K.mul (K.neg q) (K.add K.one (K.neg (K.mul q q)))
    lib_ring
  | N + 1 => by
    rw [dj, jf_zero, dj_at N, f_at]
    show _ = K.mul (jd K q N) _
    rw [show 2 * (N + 1) + 2 = 2 * (N + 1) + 2 from rfl]
    lib_ring

end QBinom

#print axioms QBinom.em_rec
#print axioms QBinom.dj
#print axioms QBinom.f_at
#print axioms QBinom.jf_zero
#print axioms QBinom.dj_at
