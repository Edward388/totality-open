/-
  lang/JacobiS — T47, cycle 553: the shifted triple product ∏_{k=1}^{N} (1 + x q^(2k))(x + q^(2k−2)), which has no q^N prefactor.

    Ex2 N m = (m − N)(m − N + 1) + (N − m − 1)(N − m)   (= j² + j, j = m − N)
    e2_up, e2_dn, e2_0, e2_1, e2_1b, e2_a, e2_b, e2_c    exponent identities
    dd N m := [2N; m]_{q²} · q^(Ex2 N m)
    dd_h0, dd_h1, dd_h2    dd (N+1) satisfies the three-term recursion of multiplying by
                           q^(2N) + (1 + q^(4N+2)) x + q^(2N+2) x²,
  so dd N m is the coefficient of x^m in the product (Jacobi's η³ comes from its x·d/dx at x = −1).
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.JacobiMod

namespace QBinom

open FTAChain

def Ex2 (N m : Nat) : Nat := (m - N) * (m - N + 1) + (N - (m + 1)) * (N - (m + 1) + 1)

theorem e2_up (N t : Nat) : Ex2 N (N + t) = t * t + t := by
  show (N + t - N) * (N + t - N + 1) + (N - (N + t + 1)) * (N - (N + t + 1) + 1) = _
  rw [sub_add_l, show N + t + 1 = N + (t + 1) by lib_nat, sub_add_r]; lib_nat

theorem e2_dn (m t : Nat) : Ex2 (m + 1 + t) m = t * t + t := by
  show (m - (m + 1 + t)) * (m - (m + 1 + t) + 1) + (m + 1 + t - (m + 1)) * (m + 1 + t - (m + 1) + 1) = _
  rw [sub_add_l (m + 1) t, show m + 1 + t = m + (1 + t) by lib_nat, sub_add_r]; lib_nat

theorem e2_0 (N : Nat) : Ex2 (N + 1) 0 = 2 * N + Ex2 N 0 := by
  cases N with
  | zero => rfl
  | succ u =>
    rw [show u + 1 + 1 = 0 + 1 + (u + 1) by lib_nat, e2_dn 0 (u + 1), show u + 1 = 0 + 1 + u by lib_nat, e2_dn 0 u]; lib_nat

theorem e2_1b (N : Nat) : Ex2 (N + 1) 1 = Ex2 N 0 := by
  cases N with
  | zero => rfl
  | succ u => rw [show u + 1 + 1 = 1 + 1 + u by lib_nat, e2_dn 1 u, show u + 1 = 0 + 1 + u by lib_nat, e2_dn 0 u]

theorem e2_1 (N : Nat) : 2 * N + Ex2 N 1 = 2 + Ex2 (N + 1) 1 := by
  cases N with
  | zero => rfl
  | succ u =>
    cases u with
    | zero => rfl
    | succ v =>
      rw [show v + 1 + 1 + 1 = 1 + 1 + (v + 1) by lib_nat, e2_dn 1 (v + 1), show v + 1 + 1 = 1 + 1 + v by lib_nat, e2_dn 1 v]; lib_nat

theorem e2_a (N m : Nat) : 2 * N + Ex2 N (m + 2) = 2 * (m + 2) + Ex2 (N + 1) (m + 2) := by
  cases Nat.lt_or_ge N (m + 2) with
  | inl h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (N + 1) (m + 2) h
    rw [← ht, show t + (N + 1) = (N + 1) + t by lib_nat, e2_up (N + 1) t, show N + 1 + t = N + (t + 1) by lib_nat, e2_up N (t + 1)]; lib_nat
  | inr h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (m + 2) N h
    rw [← ht]
    cases t with
    | zero =>
      rw [show 0 + (m + 2) + 1 = (m + 2) + 1 + 0 by lib_nat, e2_dn (m + 2) 0, show 0 + (m + 2) = (m + 2) + 0 by lib_nat, e2_up (m + 2) 0]
    | succ s =>
      rw [show s + 1 + (m + 2) + 1 = (m + 2) + 1 + (s + 1) by lib_nat, e2_dn (m + 2) (s + 1),
        show s + 1 + (m + 2) = (m + 2) + 1 + s by lib_nat, e2_dn (m + 2) s]; lib_nat

theorem e2_b (N m : Nat) : Ex2 (N + 1) (m + 2) = Ex2 N (m + 1) := by
  cases Nat.lt_or_ge N (m + 1) with
  | inl h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (N + 1) (m + 1) h
    have e1 : m + 2 = (N + 1) + (t + 1) := by rw [show m + 2 = (m + 1) + 1 from rfl, ← ht]; lib_nat
    have e2 : m + 1 = N + (t + 1) := by rw [← ht]; lib_nat
    rw [e1, e2, e2_up, e2_up]
  | inr h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (m + 1) N h
    rw [← ht]
    cases t with
    | zero =>
      rw [show 0 + (m + 1) + 1 = m + 2 by lib_nat, show 0 + (m + 1) = m + 1 by lib_nat]
      exact (e2_up (m + 2) 0).trans (e2_up (m + 1) 0).symm
    | succ s =>
      rw [show s + 1 + (m + 1) + 1 = (m + 2) + 1 + s by lib_nat, show s + 1 + (m + 1) = (m + 1) + 1 + s by lib_nat, e2_dn, e2_dn]

theorem e2_c (N m : Nat) (hm : m ≤ 2 * N) : 2 * N + 2 + Ex2 N m = 2 * (2 * N - m) + Ex2 (N + 1) (m + 2) := by
  obtain ⟨s, hs⟩ := Cheb.le_dest2 m (2 * N) hm
  have h2 : 2 * N - m = s := by rw [← hs]; exact ex_c.sub_add_l' s m
  rw [h2]
  cases Nat.lt_or_ge m N with
  | inl h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (m + 1) N h
    have hs' : s = m + 2 * t + 2 := by
      have := hs; rw [← ht] at this
      exact Cheb.add_rc m _ _ (this.trans (by lib_nat))
    rw [hs', ← ht]
    cases t with
    | zero =>
      rw [show 0 + (m + 1) + 1 = (m + 2) + 0 by lib_nat, show 0 + (m + 1) = m + 1 + 0 by lib_nat, e2_up (m + 2) 0, e2_dn m 0]; lib_nat
    | succ u =>
      rw [show u + 1 + (m + 1) + 1 = (m + 2) + 1 + u by lib_nat, show u + 1 + (m + 1) = m + 1 + (u + 1) by lib_nat,
        e2_dn (m + 2) u, e2_dn m (u + 1)]; lib_nat
  | inr h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 N m h
    have hs' : s + t = N := Cheb.add_rc N _ _ ((show s + t + N = s + (t + N) by lib_nat).trans (by rw [ht]; exact hs.trans (by lib_nat)))
    rw [← ht, show t + N = N + t by lib_nat, e2_up, show N + t + 2 = (N + 1) + (t + 1) by lib_nat, e2_up]
    rw [← hs']; lib_nat

variable {R : Type} (K : DetChain.CRing R) (q : R)

def dd (N m : Nat) : R := K.mul (gb K (K.mul q q) (2 * N) m) (Frobenius.pw K q (Ex2 N m))

theorem dd_h0 (N : Nat) : dd K q (N + 1) 0 = K.mul (Frobenius.pw K q (2 * N)) (dd K q N 0) := by
  show K.mul (gb K (K.mul q q) (2 * (N + 1)) 0) (Frobenius.pw K q (Ex2 (N + 1) 0)) =
    K.mul (Frobenius.pw K q (2 * N)) (K.mul (gb K (K.mul q q) (2 * N) 0) (Frobenius.pw K q (Ex2 N 0)))
  rw [gb_zero, gb_zero, e2_0, ← pw_join K q (2 * N) (Ex2 N 0) _ rfl]; lib_ring

theorem dd_h1 (N : Nat) : dd K q (N + 1) 1 = K.add (K.mul (Frobenius.pw K q (2 * N)) (dd K q N 1))
    (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) (dd K q N 0)) := by
  have g1 : gb K (K.mul q q) (2 * (N + 1)) 1 = K.add (K.mul (Frobenius.pw K (K.mul q q) 1)
      (K.add (gb K (K.mul q q) (2 * N) 1) (K.mul (Frobenius.pw K (K.mul q q) (2 * N)) K.one))) K.one := by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by lib_nat]
    show gb K (K.mul q q) (2 * N + 1 + 1) (0 + 1) = _
    rw [pascalA, gb_zero]
    show K.add (K.mul (Frobenius.pw K (K.mul q q) (0 + 1)) (K.add (gb K (K.mul q q) (2 * N) (0 + 1))
      (K.mul (Frobenius.pw K (K.mul q q) (2 * N - 0)) (gb K (K.mul q q) (2 * N) 0)))) K.one = _
    rw [gb_zero]; rfl
  show K.mul (gb K (K.mul q q) (2 * (N + 1)) 1) (Frobenius.pw K q (Ex2 (N + 1) 1)) =
    K.add (K.mul (Frobenius.pw K q (2 * N)) (K.mul (gb K (K.mul q q) (2 * N) 1) (Frobenius.pw K q (Ex2 N 1))))
      (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) (K.mul (gb K (K.mul q q) (2 * N) 0) (Frobenius.pw K q (Ex2 N 0))))
  rw [g1, gb_zero, pwQ, pwQ, e2_1b]
  have t1 : K.mul (Frobenius.pw K q (2 * N)) (Frobenius.pw K q (Ex2 N 1)) =
      K.mul (Frobenius.pw K q (2 * 1)) (Frobenius.pw K q (Ex2 N 0)) := by
    rw [pw_join K q _ _ _ rfl, pw_join K q _ _ _ rfl]
    exact congrArg (Frobenius.pw K q) ((e2_1 N).trans (by rw [e2_1b]))
  have t2 : K.mul (Frobenius.pw K q (2 * 1)) (Frobenius.pw K q (2 * (2 * N))) = Frobenius.pw K q (4 * N + 2) :=
    pw_join K q _ _ _ (by lib_nat)
  rw [← t2]
  generalize gb K (K.mul q q) (2 * N) 1 = G
  calc _ = K.add (K.mul (K.mul (Frobenius.pw K q (2 * 1)) (Frobenius.pw K q (Ex2 N 0))) G)
        (K.mul (K.add K.one (K.mul (Frobenius.pw K q (2 * 1)) (Frobenius.pw K q (2 * (2 * N))))) (Frobenius.pw K q (Ex2 N 0))) := by lib_ring
    _ = K.add (K.mul (K.mul (Frobenius.pw K q (2 * N)) (Frobenius.pw K q (Ex2 N 1))) G)
        (K.mul (K.add K.one (K.mul (Frobenius.pw K q (2 * 1)) (Frobenius.pw K q (2 * (2 * N))))) (Frobenius.pw K q (Ex2 N 0))) := by rw [t1]
    _ = _ := by lib_ring

theorem dd_h2 (N m : Nat) : dd K q (N + 1) (m + 2) = K.add (K.add (K.mul (Frobenius.pw K q (2 * N)) (dd K q N (m + 2)))
    (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) (dd K q N (m + 1)))) (K.mul (Frobenius.pw K q (2 * N + 2)) (dd K q N m)) := by
  show K.mul (gb K (K.mul q q) (2 * (N + 1)) (m + 2)) (Frobenius.pw K q (Ex2 (N + 1) (m + 2))) =
    K.add (K.add (K.mul (Frobenius.pw K q (2 * N)) (K.mul (gb K (K.mul q q) (2 * N) (m + 2)) (Frobenius.pw K q (Ex2 N (m + 2)))))
      (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) (K.mul (gb K (K.mul q q) (2 * N) (m + 1)) (Frobenius.pw K q (Ex2 N (m + 1))))))
      (K.mul (Frobenius.pw K q (2 * N + 2)) (K.mul (gb K (K.mul q q) (2 * N) m) (Frobenius.pw K q (Ex2 N m))))
  cases Nat.lt_or_ge (2 * N) m with
  | inl hbig =>
    rw [gb_big K _ (2 * (N + 1)) (m + 2) (by rw [show 2 * (N + 1) = 2 * N + 2 by lib_nat]; exact Nat.succ_lt_succ (Nat.succ_lt_succ hbig)),
      gb_big K _ (2 * N) (m + 2) (Nat.lt_trans hbig (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self _))),
      gb_big K _ (2 * N) (m + 1) (Nat.lt_trans hbig (Nat.lt_succ_self m)), gb_big K _ (2 * N) m hbig]
    lib_ring
  | inr hle =>
    rw [show 2 * (N + 1) = 2 * N + 2 by lib_nat, dpascal K _ (2 * N) m hle, pwQ, pwQ, pwQ]
    have t1 : K.mul (Frobenius.pw K q (2 * N)) (Frobenius.pw K q (Ex2 N (m + 2))) =
        K.mul (Frobenius.pw K q (2 * (m + 2))) (Frobenius.pw K q (Ex2 (N + 1) (m + 2))) := by
      rw [pw_join K q _ _ _ rfl, pw_join K q _ _ _ rfl]; exact congrArg (Frobenius.pw K q) (e2_a N m)
    have t2 : Frobenius.pw K q (Ex2 N (m + 1)) = Frobenius.pw K q (Ex2 (N + 1) (m + 2)) := congrArg _ (e2_b N m).symm
    have t3 : K.mul (Frobenius.pw K q (2 * N + 2)) (Frobenius.pw K q (Ex2 N m)) =
        K.mul (Frobenius.pw K q (2 * (2 * N - m))) (Frobenius.pw K q (Ex2 (N + 1) (m + 2))) := by
      rw [pw_join K q _ _ _ rfl, pw_join K q _ _ _ rfl]; exact congrArg (Frobenius.pw K q) (e2_c N m hle)
    have t4 : Frobenius.pw K q (2 * (2 * N + 1)) = Frobenius.pw K q (4 * N + 2) := congrArg _ (by lib_nat)
    rw [t4]
    generalize gb K (K.mul q q) (2 * N) (m + 2) = G2 at *
    generalize gb K (K.mul q q) (2 * N) (m + 1) = G1 at *
    generalize gb K (K.mul q q) (2 * N) m = G0 at *
    symm
    calc _ = K.add (K.add (K.mul (K.mul (Frobenius.pw K q (2 * N)) (Frobenius.pw K q (Ex2 N (m + 2)))) G2)
          (K.mul (K.add K.one (Frobenius.pw K q (4 * N + 2))) (K.mul G1 (Frobenius.pw K q (Ex2 N (m + 1))))))
          (K.mul (K.mul (Frobenius.pw K q (2 * N + 2)) (Frobenius.pw K q (Ex2 N m))) G0) := by lib_ring
      _ = _ := by rw [t1, t2, t3]; lib_ring

end QBinom

#print axioms QBinom.e2_up
#print axioms QBinom.e2_dn
#print axioms QBinom.e2_0
#print axioms QBinom.e2_1b
#print axioms QBinom.e2_1
#print axioms QBinom.e2_a
#print axioms QBinom.e2_b
#print axioms QBinom.e2_c
#print axioms QBinom.dd_h0
#print axioms QBinom.dd_h1
#print axioms QBinom.dd_h2
