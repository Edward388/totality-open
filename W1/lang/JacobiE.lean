/-
  lang/JacobiE — T47, cycle 554: value and x·d/dx of the shifted product ∏_{k=1}^{N}(1 + xq^(2k))(x + q^(2k−2)), and both at x = −1.

    es_rec3, em_rec3    sum and weighted-sum recursions for b′ = A b + C b(·−1) + B b(·−2)
    dd_big              dd N m = 0 for m > 2N
    ev_dd               es (dd N) x (2N+1) = jg x N = ∏_{k<N} (q^(2k) + (1 + q^(4k+2))x + q^(2k+2)x²)
    g_at                the k-th factor at x = −1 is −(1 − q^(2k))(1 − q^(2k+2)); it is 0 for k = 0
    dd_at               Σ_m m·dd (N+1) m·(−1)^m = jd2 N = −(1 − q²)·∏_{k=1}^{N} (−(1 − q^(2k))(1 − q^(2k+2)))
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.JacobiS

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

theorem es_rec3 (b b' : Nat → R) (A C B z : R) (h0 : b' 0 = K.mul A (b 0)) (h1 : b' 1 = K.add (K.mul A (b 1)) (K.mul C (b 0)))
    (h2 : ∀ m, b' (m + 2) = K.add (K.add (K.mul A (b (m + 2))) (K.mul C (b (m + 1)))) (K.mul B (b m))) : ∀ L,
    es K b' z (L + 2) = K.add (K.add (K.mul A (es K b z (L + 2))) (K.mul (K.mul C z) (es K b z (L + 1))))
      (K.mul (K.mul B (K.mul z z)) (es K b z L))
  | 0 => by
    show K.add (K.add K.zero (K.mul (b' 0) (Frobenius.pw K z 0))) (K.mul (b' 1) (Frobenius.pw K z 1)) =
      K.add (K.add (K.mul A (K.add (K.add K.zero (K.mul (b 0) (Frobenius.pw K z 0))) (K.mul (b 1) (Frobenius.pw K z 1))))
        (K.mul (K.mul C z) (K.add K.zero (K.mul (b 0) (Frobenius.pw K z 0))))) (K.mul (K.mul B (K.mul z z)) K.zero)
    rw [h0, h1]
    show K.add (K.add K.zero (K.mul (K.mul A (b 0)) K.one)) (K.mul (K.add (K.mul A (b 1)) (K.mul C (b 0))) (K.mul K.one z)) =
      K.add (K.add (K.mul A (K.add (K.add K.zero (K.mul (b 0) K.one)) (K.mul (b 1) (K.mul K.one z))))
        (K.mul (K.mul C z) (K.add K.zero (K.mul (b 0) K.one)))) (K.mul (K.mul B (K.mul z z)) K.zero)
    lib_ring
  | L + 1 => by
    show K.add (es K b' z (L + 2)) (K.mul (b' (L + 2)) (Frobenius.pw K z (L + 2))) =
      K.add (K.add (K.mul A (K.add (es K b z (L + 2)) (K.mul (b (L + 2)) (Frobenius.pw K z (L + 2)))))
        (K.mul (K.mul C z) (K.add (es K b z (L + 1)) (K.mul (b (L + 1)) (Frobenius.pw K z (L + 1))))))
        (K.mul (K.mul B (K.mul z z)) (K.add (es K b z L) (K.mul (b L) (Frobenius.pw K z L))))
    rw [es_rec3 b b' A C B z h0 h1 h2 L, h2 L]
    have e2 : Frobenius.pw K z (L + 2) = K.mul (K.mul (Frobenius.pw K z L) z) z := rfl
    have e1 : Frobenius.pw K z (L + 1) = K.mul (Frobenius.pw K z L) z := rfl
    rw [e2, e1]
    generalize Frobenius.pw K z L = P
    lib_ring

theorem em_rec3 (b b' : Nat → R) (A C B z : R) (h0 : b' 0 = K.mul A (b 0)) (h1 : b' 1 = K.add (K.mul A (b 1)) (K.mul C (b 0)))
    (h2 : ∀ m, b' (m + 2) = K.add (K.add (K.mul A (b (m + 2))) (K.mul C (b (m + 1)))) (K.mul B (b m))) : ∀ L,
    em K b' z (L + 2) = K.add (K.add (K.mul A (em K b z (L + 2))) (K.mul (K.mul C z) (K.add (em K b z (L + 1)) (es K b z (L + 1)))))
      (K.mul (K.mul B (K.mul z z)) (K.add (em K b z L) (K.add (es K b z L) (es K b z L))))
  | 0 => by
    show K.add (K.add K.zero (K.mul (Cheb.emb K 0) (K.mul (b' 0) (Frobenius.pw K z 0)))) (K.mul (Cheb.emb K 1) (K.mul (b' 1) (Frobenius.pw K z 1))) = _
    rw [h0, h1]
    show K.add (K.add K.zero (K.mul K.zero (K.mul (K.mul A (b 0)) K.one))) (K.mul (K.add K.zero K.one) (K.mul (K.add (K.mul A (b 1)) (K.mul C (b 0))) (K.mul K.one z))) =
      K.add (K.add (K.mul A (K.add (K.add K.zero (K.mul K.zero (K.mul (b 0) K.one))) (K.mul (K.add K.zero K.one) (K.mul (b 1) (K.mul K.one z)))))
        (K.mul (K.mul C z) (K.add (K.add K.zero (K.mul K.zero (K.mul (b 0) K.one))) (K.add K.zero (K.mul (b 0) K.one)))))
        (K.mul (K.mul B (K.mul z z)) (K.add K.zero (K.add K.zero K.zero)))
    lib_ring
  | L + 1 => by
    show K.add (em K b' z (L + 2)) (K.mul (Cheb.emb K (L + 2)) (K.mul (b' (L + 2)) (Frobenius.pw K z (L + 2)))) =
      K.add (K.add (K.mul A (K.add (em K b z (L + 2)) (K.mul (Cheb.emb K (L + 2)) (K.mul (b (L + 2)) (Frobenius.pw K z (L + 2))))))
        (K.mul (K.mul C z) (K.add (K.add (em K b z (L + 1)) (K.mul (Cheb.emb K (L + 1)) (K.mul (b (L + 1)) (Frobenius.pw K z (L + 1)))))
          (K.add (es K b z (L + 1)) (K.mul (b (L + 1)) (Frobenius.pw K z (L + 1)))))))
        (K.mul (K.mul B (K.mul z z)) (K.add (K.add (em K b z L) (K.mul (Cheb.emb K L) (K.mul (b L) (Frobenius.pw K z L))))
          (K.add (K.add (es K b z L) (K.mul (b L) (Frobenius.pw K z L))) (K.add (es K b z L) (K.mul (b L) (Frobenius.pw K z L))))))
    rw [em_rec3 b b' A C B z h0 h1 h2 L, h2 L]
    have e2 : Frobenius.pw K z (L + 2) = K.mul (K.mul (Frobenius.pw K z L) z) z := rfl
    have e1 : Frobenius.pw K z (L + 1) = K.mul (Frobenius.pw K z L) z := rfl
    have n2 : Cheb.emb K (L + 2) = K.add (K.add (Cheb.emb K L) K.one) K.one := rfl
    have n1 : Cheb.emb K (L + 1) = K.add (Cheb.emb K L) K.one := rfl
    rw [e2, e1, n2, n1]
    generalize Frobenius.pw K z L = P
    generalize Cheb.emb K L = E
    lib_ring

variable (q : R)

theorem dd_big (N m : Nat) (h : 2 * N < m) : dd K q N m = K.zero := by
  show K.mul (gb K (K.mul q q) (2 * N) m) _ = K.zero
  rw [gb_big K _ _ _ h]; lib_ring

/-- The k-th factor q^(2k) + (1 + q^(4k+2))x + q^(2k+2)x². -/
def gf (x : R) (N : Nat) : R :=
  K.add (K.add (Frobenius.pw K q (2 * N)) (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) x)) (K.mul (Frobenius.pw K q (2 * N + 2)) (K.mul x x))

def jg (x : R) : Nat → R
  | 0 => K.one
  | N + 1 => K.mul (jg x N) (gf K q x N)

theorem dd_ext (N : Nat) : ∀ t, dd K q N (2 * N + 1 + t) = K.zero :=
  fun t => dd_big K q N _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ t))

theorem ev_dd (x : R) : ∀ N, es K (dd K q N) x (2 * N + 1) = jg K q x N
  | 0 => by show K.add K.zero (K.mul (K.mul K.one K.one) K.one) = K.one; lib_ring
  | N + 1 => by
    have hr := es_rec3 K (dd K q N) (dd K q (N + 1)) (Frobenius.pw K q (2 * N)) (K.add K.one (Frobenius.pw K q (4 * N + 2)))
      (Frobenius.pw K q (2 * N + 2)) x (dd_h0 K q N) (dd_h1 K q N) (dd_h2 K q N) (2 * N + 1)
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 2 by lib_nat, hr]
    rw [show 2 * N + 1 + 2 = (2 * N + 1) + 2 from rfl, es_ext K _ x _ (dd_ext K q N) 2, es_ext K _ x _ (dd_ext K q N) 1, ev_dd x N]
    show _ = K.mul (jg K q x N) (K.add (K.add (Frobenius.pw K q (2 * N)) (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) x))
      (K.mul (Frobenius.pw K q (2 * N + 2)) (K.mul x x)))
    lib_ring

theorem em_dd (x : R) (N : Nat) :
    em K (dd K q (N + 1)) x (2 * (N + 1) + 1) =
      K.add (K.mul (gf K q x N) (em K (dd K q N) x (2 * N + 1)))
        (K.mul (K.add (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) x) (K.mul (K.add (Frobenius.pw K q (2 * N + 2)) (Frobenius.pw K q (2 * N + 2))) (K.mul x x)))
          (jg K q x N)) := by
  have hr := em_rec3 K (dd K q N) (dd K q (N + 1)) (Frobenius.pw K q (2 * N)) (K.add K.one (Frobenius.pw K q (4 * N + 2)))
    (Frobenius.pw K q (2 * N + 2)) x (dd_h0 K q N) (dd_h1 K q N) (dd_h2 K q N) (2 * N + 1)
  rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 2 by lib_nat, hr]
  have emx : ∀ t, em K (dd K q N) x (2 * N + 1 + t) = em K (dd K q N) x (2 * N + 1) := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
      show K.add (em K (dd K q N) x (2 * N + 1 + t)) (K.mul _ (K.mul (dd K q N (2 * N + 1 + t)) _)) = _
      rw [ih, dd_ext K q N t]; lib_ring
  rw [show 2 * N + 1 + 2 = (2 * N + 1) + 2 from rfl, emx 2, emx 1, es_ext K _ x _ (dd_ext K q N) 1, ev_dd]
  show _ = K.add (K.mul (K.add (K.add (Frobenius.pw K q (2 * N)) (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) x))
    (K.mul (Frobenius.pw K q (2 * N + 2)) (K.mul x x))) _) _
  lib_ring

theorem g_at (N : Nat) : gf K q (K.neg K.one) N =
    K.neg (K.mul (K.add K.one (K.neg (Frobenius.pw K q (2 * N)))) (K.add K.one (K.neg (Frobenius.pw K q (2 * N + 2))))) := by
  show K.add (K.add (Frobenius.pw K q (2 * N)) (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) (K.neg K.one)))
    (K.mul (Frobenius.pw K q (2 * N + 2)) (K.mul (K.neg K.one) (K.neg K.one))) = _
  have e2 : Frobenius.pw K q (2 * N + 2) = K.mul (K.mul (Frobenius.pw K q (2 * N)) q) q := rfl
  have e4 : Frobenius.pw K q (4 * N + 2) = K.mul (K.mul (K.mul (Frobenius.pw K q (2 * N)) (Frobenius.pw K q (2 * N))) q) q := by
    rw [show 4 * N + 2 = (2 * N + 2 * N) + 1 + 1 by lib_nat]
    show K.mul (K.mul (Frobenius.pw K q (2 * N + 2 * N)) q) q = _
    rw [HasseCM.pw_add']
  rw [e2, e4]
  generalize Frobenius.pw K q (2 * N) = P
  lib_ring

theorem jg_zero (N : Nat) : jg K q (K.neg K.one) (N + 1) = K.zero := by
  induction N with
  | zero =>
    show K.mul K.one (gf K q (K.neg K.one) 0) = K.zero
    rw [g_at]; show K.mul K.one (K.neg (K.mul (K.add K.one (K.neg K.one)) _)) = K.zero; lib_ring
  | succ N ih => show K.mul (jg K q (K.neg K.one) (N + 1)) _ = K.zero; rw [ih]; lib_ring

def jd2 : Nat → R
  | 0 => K.neg (K.add K.one (K.neg (K.mul q q)))
  | N + 1 => K.mul (jd2 N) (K.neg (K.mul (K.add K.one (K.neg (Frobenius.pw K q (2 * (N + 1)))))
      (K.add K.one (K.neg (Frobenius.pw K q (2 * (N + 1) + 2))))))

theorem dd_at : ∀ N, em K (dd K q (N + 1)) (K.neg K.one) (2 * (N + 1) + 1) = jd2 K q N
  | 0 => by
    rw [em_dd]
    show K.add (K.mul _ (K.add K.zero (K.mul K.zero _))) (K.mul (K.add (K.mul (K.add K.one (K.mul (K.mul K.one q) q)) (K.neg K.one))
      (K.mul (K.add (K.mul (K.mul K.one q) q) (K.mul (K.mul K.one q) q)) (K.mul (K.neg K.one) (K.neg K.one)))) K.one) =
      K.neg (K.add K.one (K.neg (K.mul q q)))
    lib_ring
  | N + 1 => by
    rw [em_dd, jg_zero, dd_at N, g_at]
    show _ = K.mul (jd2 K q N) _
    lib_ring

end QBinom

#print axioms QBinom.es_rec3
#print axioms QBinom.em_rec3
#print axioms QBinom.dd_big
#print axioms QBinom.dd_ext
#print axioms QBinom.ev_dd
#print axioms QBinom.em_dd
#print axioms QBinom.g_at
#print axioms QBinom.jg_zero
#print axioms QBinom.dd_at
