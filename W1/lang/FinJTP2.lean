/-
  lang/FinJTP2 — T47, cycle 546: **the finite Jacobi triple product** in any commutative ring:
  the coefficient of z^m in ∏_{k=1}^{N} (1 + zq^(2k−1))(z + q^(2k−1)) is [2N; m]_{q²}·q^((m−N)²).

    bj q N m     the coefficients, by the recursion of multiplying with q^(2N+1) + (1 + q^(4N+2))z + q^(2N+1)z²
    pwQ          (q²)^k = q^(2k)
    fjtp         bj q N m = [2N; m]_{q²}·q^(Ex N m)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.FinJTP

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R) (q : R)

def bj : Nat → Nat → R
  | 0, 0 => K.one
  | 0, _ + 1 => K.zero
  | N + 1, 0 => K.mul (Frobenius.pw K q (2 * N + 1)) (bj N 0)
  | N + 1, 1 => K.add (K.mul (Frobenius.pw K q (2 * N + 1)) (bj N 1)) (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) (bj N 0))
  | N + 1, m + 2 => K.add (K.add (K.mul (Frobenius.pw K q (2 * N + 1)) (bj N (m + 2)))
      (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) (bj N (m + 1)))) (K.mul (Frobenius.pw K q (2 * N + 1)) (bj N m))

theorem pwQ (k : Nat) : Frobenius.pw K (K.mul q q) k = Frobenius.pw K q (2 * k) := by
  rw [Frobenius.pw_mul, ← HasseCM.pw_add']; exact congrArg (Frobenius.pw K q) (by lib_nat)

theorem pw_join (a b c : Nat) (h : a + b = c) : K.mul (Frobenius.pw K q a) (Frobenius.pw K q b) = Frobenius.pw K q c := by
  rw [← HasseCM.pw_add', h]

theorem fjtp : ∀ N m, bj K q N m = K.mul (gb K (K.mul q q) (2 * N) m) (Frobenius.pw K q (Ex N m))
  | 0, 0 => by show K.one = K.mul K.one (Frobenius.pw K q 0); show K.one = K.mul K.one K.one; lib_ring
  | 0, m + 1 => by show K.zero = K.mul K.zero _; lib_ring
  | N + 1, 0 => by
    show K.mul (Frobenius.pw K q (2 * N + 1)) (bj K q N 0) = _
    rw [fjtp N 0, gb_zero, gb_zero, ← pw_join K q (Ex N 0) (2 * N + 1) _ (ex_0 N).symm]
    lib_ring
  | N + 1, 1 => by
    show K.add (K.mul (Frobenius.pw K q (2 * N + 1)) (bj K q N 1)) (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) (bj K q N 0)) = _
    rw [fjtp N 1, fjtp N 0, gb_zero, ex_b1]
    -- [2N+2; 1] = Q([2N; 1] + Q^(2N)) + 1
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by lib_nat, show (1 : Nat) = 0 + 1 from rfl, pascalA, gb_zero]
    show _ = K.mul (K.add (K.mul (Frobenius.pw K (K.mul q q) (0 + 1)) (K.add (gb K (K.mul q q) (2 * N) (0 + 1))
      (K.mul (Frobenius.pw K (K.mul q q) (2 * N - 0)) (gb K (K.mul q q) (2 * N) 0)))) K.one) (Frobenius.pw K q (Ex N 0))
    rw [gb_zero, pwQ, pwQ, show 2 * N - 0 = 2 * N from rfl, show (0 : Nat) + 1 = 1 from rfl]
    have t1 : K.mul (Frobenius.pw K q (2 * N + 1)) (Frobenius.pw K q (Ex N 1)) =
        K.mul (Frobenius.pw K q (2 * 1)) (Frobenius.pw K q (Ex N 0)) := by
      rw [pw_join K q _ _ _ rfl, pw_join K q _ _ _ rfl]
      exact congrArg (Frobenius.pw K q) ((Nat.add_comm _ _).trans ((ex_a1 N).trans (by rw [ex_b1]; lib_nat)))
    have t2 : K.mul (Frobenius.pw K q (2 * 1)) (Frobenius.pw K q (2 * (2 * N))) = Frobenius.pw K q (4 * N + 2) :=
      pw_join K q _ _ _ (by lib_nat)
    generalize gb K (K.mul q q) (2 * N) 1 = G at *
    calc _ = K.add (K.mul (K.mul (Frobenius.pw K q (2 * N + 1)) (Frobenius.pw K q (Ex N 1))) G)
          (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) (Frobenius.pw K q (Ex N 0))) := by lib_ring
      _ = _ := by rw [t1, ← t2]; lib_ring
  | N + 1, m + 2 => by
    show K.add (K.add (K.mul (Frobenius.pw K q (2 * N + 1)) (bj K q N (m + 2)))
      (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) (bj K q N (m + 1)))) (K.mul (Frobenius.pw K q (2 * N + 1)) (bj K q N m)) = _
    rw [fjtp N (m + 2), fjtp N (m + 1), fjtp N m]
    cases Nat.lt_or_ge (2 * N) m with
    | inl hbig =>
      rw [gb_big K _ (2 * (N + 1)) (m + 2) (by rw [show 2 * (N + 1) = 2 * N + 2 by lib_nat]; exact Nat.succ_lt_succ (Nat.succ_lt_succ hbig)),
        gb_big K _ (2 * N) (m + 2) (Nat.lt_trans hbig (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self _))),
        gb_big K _ (2 * N) (m + 1) (Nat.lt_trans hbig (Nat.lt_succ_self m)), gb_big K _ (2 * N) m hbig]
      lib_ring
    | inr hle =>
      rw [show 2 * (N + 1) = 2 * N + 2 by lib_nat, dpascal K _ (2 * N) m hle, pwQ, pwQ, pwQ]
      have t1 : K.mul (Frobenius.pw K q (2 * N + 1)) (Frobenius.pw K q (Ex N (m + 2))) =
          K.mul (Frobenius.pw K q (2 * (m + 2))) (Frobenius.pw K q (Ex (N + 1) (m + 2))) := by
        rw [pw_join K q _ _ _ rfl, pw_join K q _ _ _ rfl]
        exact congrArg (Frobenius.pw K q) ((Nat.add_comm _ _).trans ((ex_a N m).symm.trans (Nat.add_comm _ _)))
      have t2 : Frobenius.pw K q (Ex N (m + 1)) = Frobenius.pw K q (Ex (N + 1) (m + 2)) := congrArg _ (ex_b N m).symm
      have t3 : K.mul (Frobenius.pw K q (2 * N + 1)) (Frobenius.pw K q (Ex N m)) =
          K.mul (Frobenius.pw K q (2 * (2 * N - m))) (Frobenius.pw K q (Ex (N + 1) (m + 2))) := by
        rw [pw_join K q _ _ _ rfl, pw_join K q _ _ _ rfl]
        exact congrArg (Frobenius.pw K q) ((Nat.add_comm _ _).trans ((ex_c N m hle).symm.trans (Nat.add_comm _ _)))
      have t4 : Frobenius.pw K q (2 * (2 * N + 1)) = Frobenius.pw K q (4 * N + 2) := congrArg _ (by lib_nat)
      rw [t4]
      generalize gb K (K.mul q q) (2 * N) (m + 2) = G2 at *
      generalize gb K (K.mul q q) (2 * N) (m + 1) = G1 at *
      generalize gb K (K.mul q q) (2 * N) m = G0 at *
      calc _ = K.add (K.add (K.mul (K.mul (Frobenius.pw K q (2 * N + 1)) (Frobenius.pw K q (Ex N (m + 2)))) G2)
            (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) (K.mul G1 (Frobenius.pw K q (Ex N (m + 1))))))
            (K.mul (K.mul (Frobenius.pw K q (2 * N + 1)) (Frobenius.pw K q (Ex N m))) G0) := by lib_ring
        _ = _ := by rw [t1, t2, t3]; lib_ring

end QBinom

#print axioms QBinom.pwQ
#print axioms QBinom.pw_join
#print axioms QBinom.fjtp
