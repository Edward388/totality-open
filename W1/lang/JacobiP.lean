/-
  lang/JacobiP — T47, cycle 556: **Jacobi's identity for η³ at every degree**: in every commutative ring with q^M = 0,
    Σ_{j < 2M+2} (−1)^j (2j + 1) q^(j² + j) = ((q²; q²)_(M+1))³,
  i.e. ∏_{n ≥ 1} (1 − Q^n)³ = Σ_{j ≥ 0} (−1)^j (2j + 1) Q^(j(j+1)/2) coefficientwise (Q = q²).

    es_congr, em_congr, es_shift, em_shift    pointwise congruence and index shift of the sums
    e2_shift                                  Ex2 (N+1) (m+1) = Ex2 N m
    pm_even, pm_sq                            (−1)^(2N) = 1, ((−1)^N)² = 1
    w_zero                                    Σ_{m<2N} (−1)^m q^(Ex2 N m) = 0
    v_pair                                    Σ_{m<2N} m (−1)^m q^(Ex2 N m) = (−1)^N · T N,  T N = Σ_{j<N} (−1)^j (2j+1) q^(j²+j)
    jacobi_eta3
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.JacobiL

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

theorem es_congr (f g : Nat → R) (z : R) (h : ∀ m, f m = g m) : ∀ L, es K f z L = es K g z L
  | 0 => rfl
  | L + 1 => by
    show K.add (es K f z L) (K.mul (f L) (Frobenius.pw K z L)) = K.add (es K g z L) (K.mul (g L) (Frobenius.pw K z L))
    rw [es_congr f g z h L, h L]

theorem em_congr (f g : Nat → R) (z : R) (h : ∀ m, f m = g m) : ∀ L, em K f z L = em K g z L
  | 0 => rfl
  | L + 1 => by
    show K.add (em K f z L) (K.mul (Cheb.emb K L) (K.mul (f L) (Frobenius.pw K z L))) =
      K.add (em K g z L) (K.mul (Cheb.emb K L) (K.mul (g L) (Frobenius.pw K z L)))
    rw [em_congr f g z h L, h L]

theorem es_shift (f : Nat → R) (z : R) : ∀ L, es K f z (L + 1) = K.add (f 0) (K.mul z (es K (fun m => f (m + 1)) z L))
  | 0 => by show K.add K.zero (K.mul (f 0) K.one) = K.add (f 0) (K.mul z K.zero); lib_ring
  | L + 1 => by
    show K.add (es K f z (L + 1)) (K.mul (f (L + 1)) (Frobenius.pw K z (L + 1))) =
      K.add (f 0) (K.mul z (K.add (es K (fun m => f (m + 1)) z L) (K.mul (f (L + 1)) (Frobenius.pw K z L))))
    rw [es_shift f z L, show Frobenius.pw K z (L + 1) = K.mul (Frobenius.pw K z L) z from rfl]
    lib_ring

theorem em_shift (f : Nat → R) (z : R) : ∀ L,
    em K f z (L + 1) = K.mul z (K.add (em K (fun m => f (m + 1)) z L) (es K (fun m => f (m + 1)) z L))
  | 0 => by show K.add K.zero (K.mul K.zero (K.mul (f 0) K.one)) = K.mul z (K.add K.zero K.zero); lib_ring
  | L + 1 => by
    show K.add (em K f z (L + 1)) (K.mul (Cheb.emb K (L + 1)) (K.mul (f (L + 1)) (Frobenius.pw K z (L + 1)))) =
      K.mul z (K.add (K.add (em K (fun m => f (m + 1)) z L) (K.mul (Cheb.emb K L) (K.mul (f (L + 1)) (Frobenius.pw K z L))))
        (K.add (es K (fun m => f (m + 1)) z L) (K.mul (f (L + 1)) (Frobenius.pw K z L))))
    rw [em_shift f z L, show Frobenius.pw K z (L + 1) = K.mul (Frobenius.pw K z L) z from rfl,
      show Cheb.emb K (L + 1) = K.add (Cheb.emb K L) K.one from rfl]
    lib_ring

theorem e2_shift (N m : Nat) : Ex2 (N + 1) (m + 1) = Ex2 N m := by
  show (m + 1 - (N + 1)) * (m + 1 - (N + 1) + 1) + (N + 1 - (m + 1 + 1)) * (N + 1 - (m + 1 + 1) + 1) =
    (m - N) * (m - N + 1) + (N - (m + 1)) * (N - (m + 1) + 1)
  rw [LibInt.nsub_succ_succ, LibInt.nsub_succ_succ]

theorem pm_even : ∀ N, Frobenius.pw K (K.neg K.one) (2 * N) = K.one
  | 0 => rfl
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by lib_nat]
    show K.mul (K.mul (Frobenius.pw K (K.neg K.one) (2 * N)) (K.neg K.one)) (K.neg K.one) = K.one
    rw [pm_even N]; lib_ring

theorem pm_sq : ∀ N, K.mul (Frobenius.pw K (K.neg K.one) N) (Frobenius.pw K (K.neg K.one) N) = K.one
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | N + 1 => by
    show K.mul (K.mul (Frobenius.pw K (K.neg K.one) N) (K.neg K.one)) (K.mul (Frobenius.pw K (K.neg K.one) N) (K.neg K.one)) = K.one
    calc _ = K.mul (K.mul (Frobenius.pw K (K.neg K.one) N) (Frobenius.pw K (K.neg K.one) N)) (K.mul (K.neg K.one) (K.neg K.one)) := by lib_ring
      _ = _ := by rw [pm_sq N]; lib_ring

theorem sg_odd : ∀ M, sg K (2 * M + 1) = K.one
  | 0 => by show K.neg (K.neg K.one) = K.one; lib_ring
  | M + 1 => by
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by lib_nat]
    show K.neg (K.neg (sg K (2 * M + 1))) = K.one
    rw [sg_odd M]; lib_ring

variable (q : R)

theorem a_dn (N : Nat) : Ex2 (N + 1) 0 = N * N + N := by rw [show N + 1 = 0 + 1 + N by lib_nat, e2_dn]
theorem a_up (N : Nat) : Ex2 N (2 * N) = N * N + N := by rw [show 2 * N = N + N by lib_nat, e2_up]

theorem w_zero : ∀ N, es K (fun m => Frobenius.pw K q (Ex2 N m)) (K.neg K.one) (2 * N) = K.zero
  | 0 => rfl
  | N + 1 => by
    have hc := es_congr K (fun m => Frobenius.pw K q (Ex2 (N + 1) (m + 1))) (fun m => Frobenius.pw K q (Ex2 N m)) (K.neg K.one)
      (fun m => congrArg (Frobenius.pw K q) (e2_shift N m)) (2 * N + 1)
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by lib_nat, es_shift, hc]
    show K.add (Frobenius.pw K q (Ex2 (N + 1) 0)) (K.mul (K.neg K.one) (K.add (es K (fun m => Frobenius.pw K q (Ex2 N m)) (K.neg K.one) (2 * N))
      (K.mul (Frobenius.pw K q (Ex2 N (2 * N))) (Frobenius.pw K (K.neg K.one) (2 * N))))) = K.zero
    rw [w_zero N, pm_even, a_dn, a_up]; lib_ring

def T : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (T N) (K.mul (Frobenius.pw K (K.neg K.one) N) (K.mul (Cheb.emb K (2 * N + 1)) (Frobenius.pw K q (N * N + N))))

theorem v_pair : ∀ N, em K (fun m => Frobenius.pw K q (Ex2 N m)) (K.neg K.one) (2 * N) =
    K.mul (Frobenius.pw K (K.neg K.one) N) (T K q N)
  | 0 => by show K.zero = K.mul K.one K.zero; lib_ring
  | N + 1 => by
    have hc := es_congr K (fun m => Frobenius.pw K q (Ex2 (N + 1) (m + 1))) (fun m => Frobenius.pw K q (Ex2 N m)) (K.neg K.one)
      (fun m => congrArg (Frobenius.pw K q) (e2_shift N m)) (2 * N + 1)
    have hc2 := em_congr K (fun m => Frobenius.pw K q (Ex2 (N + 1) (m + 1))) (fun m => Frobenius.pw K q (Ex2 N m)) (K.neg K.one)
      (fun m => congrArg (Frobenius.pw K q) (e2_shift N m)) (2 * N + 1)
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by lib_nat, em_shift, hc, hc2]
    show K.mul (K.neg K.one) (K.add (K.add (em K (fun m => Frobenius.pw K q (Ex2 N m)) (K.neg K.one) (2 * N))
        (K.mul (Cheb.emb K (2 * N)) (K.mul (Frobenius.pw K q (Ex2 N (2 * N))) (Frobenius.pw K (K.neg K.one) (2 * N)))))
      (K.add (es K (fun m => Frobenius.pw K q (Ex2 N m)) (K.neg K.one) (2 * N))
        (K.mul (Frobenius.pw K q (Ex2 N (2 * N))) (Frobenius.pw K (K.neg K.one) (2 * N))))) =
      K.mul (K.mul (Frobenius.pw K (K.neg K.one) N) (K.neg K.one))
        (K.add (T K q N) (K.mul (Frobenius.pw K (K.neg K.one) N) (K.mul (K.add (Cheb.emb K (2 * N)) K.one) (Frobenius.pw K q (N * N + N)))))
    rw [v_pair N, w_zero, pm_even, a_up]
    have hs := pm_sq K N
    generalize Frobenius.pw K (K.neg K.one) N = s at hs ⊢
    calc _ = K.mul (K.neg K.one) (K.add (K.mul s (T K q N)) (K.mul (K.add (Cheb.emb K (2 * N)) K.one) (Frobenius.pw K q (N * N + N)))) := by lib_ring
      _ = K.mul (K.neg K.one) (K.add (K.mul s (T K q N)) (K.mul (K.mul s s) (K.mul (K.add (Cheb.emb K (2 * N)) K.one) (Frobenius.pw K q (N * N + N))))) := by
          rw [hs]; lib_ring
      _ = _ := by lib_ring

/-- **Jacobi's η³ identity mod q^M**: Σ_{j < 2M+2} (−1)^j (2j+1) q^(j²+j) = (q²; q²)_(M+1)³. -/
theorem jacobi_eta3 (M : Nat) (hq : Frobenius.pw K q M = K.zero) :
    T K q (2 * M + 2) = K.mul (K.mul (pp K (K.mul q q) (M + 1)) (pp K (K.mul q q) (M + 1))) (pp K (K.mul q q) (M + 1)) := by
  have h := jacobi3_mod K q M hq
  have hz : Frobenius.pw K q (Ex2 (2 * M + 2) (2 * (2 * M + 2))) = K.zero := by
    rw [a_up]
    exact pw_zero_of_le K q M _ hq (Nat.le_trans (Nat.le_trans (Nat.le_add_left M (M + 2)) (Nat.le_of_eq (by lib_nat))) (Nat.le_add_left _ _))
  have e : em K (fun m => Frobenius.pw K q (Ex2 (2 * M + 2) m)) (K.neg K.one) (2 * (2 * M + 2) + 1) =
      K.add (em K (fun m => Frobenius.pw K q (Ex2 (2 * M + 2) m)) (K.neg K.one) (2 * (2 * M + 2)))
        (K.mul (Cheb.emb K (2 * (2 * M + 2))) (K.mul (Frobenius.pw K q (Ex2 (2 * M + 2) (2 * (2 * M + 2)))) (Frobenius.pw K (K.neg K.one) (2 * (2 * M + 2))))) := rfl
  rw [e, hz, v_pair, sg_odd, show 2 * M + 2 = 2 * (M + 1) by lib_nat, pm_even] at h
  rw [show 2 * M + 2 = 2 * (M + 1) by lib_nat]
  calc _ = K.add (K.mul K.one (T K q (2 * (M + 1)))) (K.mul (Cheb.emb K (2 * (2 * (M + 1)))) (K.mul K.zero (Frobenius.pw K (K.neg K.one) (2 * (2 * (M + 1)))))) := by lib_ring
    _ = _ := by rw [h]; lib_ring

end QBinom

#print axioms QBinom.es_congr
#print axioms QBinom.em_congr
#print axioms QBinom.es_shift
#print axioms QBinom.em_shift
#print axioms QBinom.e2_shift
#print axioms QBinom.pm_even
#print axioms QBinom.pm_sq
#print axioms QBinom.sg_odd
#print axioms QBinom.a_dn
#print axioms QBinom.a_up
#print axioms QBinom.w_zero
#print axioms QBinom.v_pair
#print axioms QBinom.jacobi_eta3
