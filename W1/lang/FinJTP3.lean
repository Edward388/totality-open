/-
  lang/FinJTP3 — T47, cycle 548: the value of ∏_{k=1}^{N}(1 + zq^(2k−1))(z + q^(2k−1)) at a ring element z.

    es f z L        Σ_{m<L} f(m) z^m
    es_rec          for b′ given by the three-term recursion with A, C:  es b′ (L+2) = A·es b (L+2) + Cz·es b (L+1) + Az²·es b L
    bj_big          bj N m = 0 for m > 2N
    es_ext          es b z (L + t) = es b z L when b vanishes from L on
    ev_jtp          es (bj N) z (2N+1) = ∏_{k<N} (q^(2k+1) + (1 + q^(4k+2))z + q^(2k+1)z²)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.QBinom3

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

def es (f : Nat → R) (z : R) : Nat → R
  | 0 => K.zero
  | L + 1 => K.add (es f z L) (K.mul (f L) (Frobenius.pw K z L))

theorem es_rec (b b' : Nat → R) (A C z : R) (h0 : b' 0 = K.mul A (b 0)) (h1 : b' 1 = K.add (K.mul A (b 1)) (K.mul C (b 0)))
    (h2 : ∀ m, b' (m + 2) = K.add (K.add (K.mul A (b (m + 2))) (K.mul C (b (m + 1)))) (K.mul A (b m))) : ∀ L,
    es K b' z (L + 2) = K.add (K.add (K.mul A (es K b z (L + 2))) (K.mul (K.mul C z) (es K b z (L + 1))))
      (K.mul (K.mul A (K.mul z z)) (es K b z L))
  | 0 => by
    show K.add (K.add K.zero (K.mul (b' 0) (Frobenius.pw K z 0))) (K.mul (b' 1) (Frobenius.pw K z 1)) =
      K.add (K.add (K.mul A (K.add (K.add K.zero (K.mul (b 0) (Frobenius.pw K z 0))) (K.mul (b 1) (Frobenius.pw K z 1))))
        (K.mul (K.mul C z) (K.add K.zero (K.mul (b 0) (Frobenius.pw K z 0))))) (K.mul (K.mul A (K.mul z z)) K.zero)
    rw [h0, h1]
    show K.add (K.add K.zero (K.mul (K.mul A (b 0)) K.one)) (K.mul (K.add (K.mul A (b 1)) (K.mul C (b 0))) (K.mul K.one z)) =
      K.add (K.add (K.mul A (K.add (K.add K.zero (K.mul (b 0) K.one)) (K.mul (b 1) (K.mul K.one z))))
        (K.mul (K.mul C z) (K.add K.zero (K.mul (b 0) K.one)))) (K.mul (K.mul A (K.mul z z)) K.zero)
    lib_ring
  | L + 1 => by
    show K.add (es K b' z (L + 2)) (K.mul (b' (L + 2)) (Frobenius.pw K z (L + 2))) =
      K.add (K.add (K.mul A (K.add (es K b z (L + 2)) (K.mul (b (L + 2)) (Frobenius.pw K z (L + 2)))))
        (K.mul (K.mul C z) (K.add (es K b z (L + 1)) (K.mul (b (L + 1)) (Frobenius.pw K z (L + 1))))))
        (K.mul (K.mul A (K.mul z z)) (K.add (es K b z L) (K.mul (b L) (Frobenius.pw K z L))))
    rw [es_rec b b' A C z h0 h1 h2 L, h2 L]
    have e2 : Frobenius.pw K z (L + 2) = K.mul (K.mul (Frobenius.pw K z L) z) z := rfl
    have e1 : Frobenius.pw K z (L + 1) = K.mul (Frobenius.pw K z L) z := rfl
    rw [e2, e1]
    generalize Frobenius.pw K z L = P
    lib_ring

theorem es_ext (b : Nat → R) (z : R) (L : Nat) (hb : ∀ t, b (L + t) = K.zero) : ∀ t, es K b z (L + t) = es K b z L
  | 0 => rfl
  | t + 1 => by
    show K.add (es K b z (L + t)) (K.mul (b (L + t)) (Frobenius.pw K z (L + t))) = _
    rw [es_ext b z L hb t, hb t]; lib_ring

variable (q : R)

theorem bj_big (N m : Nat) (h : 2 * N < m) : bj K q N m = K.zero := by
  rw [fjtp, gb_big K _ _ _ h]; lib_ring

def jf (z : R) : Nat → R
  | 0 => K.one
  | N + 1 => K.mul (jf z N) (K.add (K.add (Frobenius.pw K q (2 * N + 1)) (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) z))
      (K.mul (Frobenius.pw K q (2 * N + 1)) (K.mul z z)))

theorem ev_jtp (z : R) : ∀ N, es K (bj K q N) z (2 * N + 1) = jf K q z N
  | 0 => by show K.add K.zero (K.mul K.one K.one) = K.one; lib_ring
  | N + 1 => by
    have hr := es_rec K (bj K q N) (bj K q (N + 1)) (Frobenius.pw K q (2 * N + 1)) (K.add K.one (Frobenius.pw K q (4 * N + 2))) z
      rfl rfl (fun m => rfl) (2 * N + 1)
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 2 by lib_nat, hr]
    have hz : ∀ t, bj K q N (2 * N + 1 + t) = K.zero := fun t => bj_big K q N _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ t))
    rw [show 2 * N + 1 + 2 = (2 * N + 1) + 2 from rfl, es_ext K _ z _ hz 2, es_ext K _ z _ hz 1, ev_jtp z N]
    show _ = K.mul (jf K q z N) _
    lib_ring

end QBinom

#print axioms QBinom.es_rec
#print axioms QBinom.es_ext
#print axioms QBinom.bj_big
#print axioms QBinom.ev_jtp
