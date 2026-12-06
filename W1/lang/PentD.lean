/-
  lang/PentD — T47, cycle 569: the coefficients dg N m = [2N; m]_Q · a^(Ta N m) · b^(Tb N m) (ab = Q) satisfy the three-term recursion of
  multiplying by (1 + x·a·Q^N)(x + b·Q^N) = bQ^N + (1 + Q^(2N+1))x + aQ^N x².

    pwQab          Q^k = a^k b^k
    dg_h0, dg_h1, dg_h2
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.PentE

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R) (a b Q : R) (hab : K.mul a b = Q)

def dg (N m : Nat) : R := K.mul (gb K Q (2 * N) m) (K.mul (Frobenius.pw K a (Ta N m)) (Frobenius.pw K b (Tb N m)))

include hab in
theorem pwQab (k : Nat) : Frobenius.pw K Q k = K.mul (Frobenius.pw K a k) (Frobenius.pw K b k) := by
  rw [← hab]; exact Frobenius.pw_mul K a b k

theorem pw_sum (x : R) (u v w : Nat) (h : u + v = w) : K.mul (Frobenius.pw K x u) (Frobenius.pw K x v) = Frobenius.pw K x w := by
  rw [← HasseCM.pw_add', h]

include hab in
theorem dg_h0 (N : Nat) : dg K a b Q (N + 1) 0 = K.mul (K.mul b (Frobenius.pw K Q N)) (dg K a b Q N 0) := by
  show K.mul (gb K Q (2 * (N + 1)) 0) (K.mul (Frobenius.pw K a (Ta (N + 1) 0)) (Frobenius.pw K b (Tb (N + 1) 0))) =
    K.mul (K.mul b (Frobenius.pw K Q N)) (K.mul (gb K Q (2 * N) 0) (K.mul (Frobenius.pw K a (Ta N 0)) (Frobenius.pw K b (Tb N 0))))
  rw [gb_zero, gb_zero, pwQab K a b Q hab, ta_0, tb_0, HasseCM.pw_add', HasseCM.pw_add', HasseCM.pw_add']
  show K.mul K.one (K.mul (K.mul (Frobenius.pw K a N) (Frobenius.pw K a (Ta N 0)))
    (K.mul (K.mul (Frobenius.pw K b N) (K.mul K.one b)) (Frobenius.pw K b (Tb N 0)))) = _
  lib_ring

include hab in
theorem dg_h1 (N : Nat) : dg K a b Q (N + 1) 1 = K.add (K.mul (K.mul b (Frobenius.pw K Q N)) (dg K a b Q N 1))
    (K.mul (K.add K.one (Frobenius.pw K Q (2 * N + 1))) (dg K a b Q N 0)) := by
  have g1 : gb K Q (2 * (N + 1)) 1 = K.add (K.mul (Frobenius.pw K Q 1)
      (K.add (gb K Q (2 * N) 1) (K.mul (Frobenius.pw K Q (2 * N)) K.one))) K.one := by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by lib_nat]
    show gb K Q (2 * N + 1 + 1) (0 + 1) = _
    rw [pascalA, gb_zero]
    show K.add (K.mul (Frobenius.pw K Q (0 + 1)) (K.add (gb K Q (2 * N) (0 + 1))
      (K.mul (Frobenius.pw K Q (2 * N - 0)) (gb K Q (2 * N) 0)))) K.one = _
    rw [gb_zero]; rfl
  show K.mul (gb K Q (2 * (N + 1)) 1) (K.mul (Frobenius.pw K a (Ta (N + 1) (0 + 1))) (Frobenius.pw K b (Tb (N + 1) (0 + 1)))) =
    K.add (K.mul (K.mul b (Frobenius.pw K Q N)) (K.mul (gb K Q (2 * N) 1) (K.mul (Frobenius.pw K a (Ta N 1)) (Frobenius.pw K b (Tb N 1)))))
      (K.mul (K.add K.one (Frobenius.pw K Q (2 * N + 1))) (K.mul (gb K Q (2 * N) 0) (K.mul (Frobenius.pw K a (Ta N 0)) (Frobenius.pw K b (Tb N 0)))))
  rw [g1, gb_zero, ta_shift, tb_shift]
  have ea : K.mul a (Frobenius.pw K a (Ta N 0)) = K.mul (Frobenius.pw K a N) (Frobenius.pw K a (Ta N 1)) := by
    rw [pw_sum K a N (Ta N 1) _ rfl, ← ta_1, Nat.add_comm, HasseCM.pw_add']
    show _ = K.mul (Frobenius.pw K a (Ta N 0)) (K.mul K.one a); lib_ring
  have eb : Frobenius.pw K b (Tb N 0) = K.mul (Frobenius.pw K b N) (Frobenius.pw K b (Tb N 1)) := by
    rw [pw_sum K b N (Tb N 1) _ rfl, ← tb_1]
  have e1 : Frobenius.pw K Q 1 = K.mul a b := by rw [hab]; show K.mul K.one Q = Q; lib_ring
  have e21 : Frobenius.pw K Q (2 * N + 1) = K.mul (Frobenius.pw K Q (2 * N)) Q := rfl
  rw [e1, e21, pwQab K a b Q hab N, eb]
  generalize gb K Q (2 * N) 1 = G
  generalize Frobenius.pw K Q (2 * N) = P2
  rw [← hab]
  calc _ = K.add (K.mul (K.mul b G) (K.mul (K.mul a (Frobenius.pw K a (Ta N 0))) (K.mul (Frobenius.pw K b N) (Frobenius.pw K b (Tb N 1)))))
        (K.mul (K.add K.one (K.mul P2 (K.mul a b))) (K.mul (Frobenius.pw K a (Ta N 0)) (K.mul (Frobenius.pw K b N) (Frobenius.pw K b (Tb N 1))))) := by lib_ring
    _ = _ := by rw [ea]; lib_ring

include hab in
theorem dg_h2 (N m : Nat) : dg K a b Q (N + 1) (m + 2) =
    K.add (K.add (K.mul (K.mul b (Frobenius.pw K Q N)) (dg K a b Q N (m + 2)))
      (K.mul (K.add K.one (Frobenius.pw K Q (2 * N + 1))) (dg K a b Q N (m + 1))))
      (K.mul (K.mul a (Frobenius.pw K Q N)) (dg K a b Q N m)) := by
  show K.mul (gb K Q (2 * (N + 1)) (m + 2)) (K.mul (Frobenius.pw K a (Ta (N + 1) (m + 2))) (Frobenius.pw K b (Tb (N + 1) (m + 2)))) =
    K.add (K.add (K.mul (K.mul b (Frobenius.pw K Q N)) (K.mul (gb K Q (2 * N) (m + 2)) (K.mul (Frobenius.pw K a (Ta N (m + 2))) (Frobenius.pw K b (Tb N (m + 2))))))
      (K.mul (K.add K.one (Frobenius.pw K Q (2 * N + 1))) (K.mul (gb K Q (2 * N) (m + 1)) (K.mul (Frobenius.pw K a (Ta N (m + 1))) (Frobenius.pw K b (Tb N (m + 1)))))))
      (K.mul (K.mul a (Frobenius.pw K Q N)) (K.mul (gb K Q (2 * N) m) (K.mul (Frobenius.pw K a (Ta N m)) (Frobenius.pw K b (Tb N m)))))
  cases Nat.lt_or_ge (2 * N) m with
  | inl hbig =>
    rw [gb_big K _ (2 * (N + 1)) (m + 2) (by rw [show 2 * (N + 1) = 2 * N + 2 by lib_nat]; exact Nat.succ_lt_succ (Nat.succ_lt_succ hbig)),
      gb_big K _ (2 * N) (m + 2) (Nat.lt_trans hbig (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self _))),
      gb_big K _ (2 * N) (m + 1) (Nat.lt_trans hbig (Nat.lt_succ_self m)), gb_big K _ (2 * N) m hbig]
    lib_ring
  | inr hle =>
    rw [show 2 * (N + 1) = 2 * N + 2 by lib_nat, dpascal K _ (2 * N) m hle, show 2 * N + 1 = 2 * N + 1 from rfl,
      pwQab K a b Q hab (m + 2), pwQab K a b Q hab N, pwQab K a b Q hab (2 * N - m)]
    have ta' : Ta N (m + 1) = Ta (N + 1) (m + 2) := (ta_shift N (m + 1)).symm
    have tb' : Tb N (m + 1) = Tb (N + 1) (m + 2) := (tb_shift N (m + 1)).symm
    rw [ta', tb']
    have a1 : K.mul (Frobenius.pw K a N) (Frobenius.pw K a (Ta N (m + 2))) =
        K.mul (Frobenius.pw K a (m + 2)) (Frobenius.pw K a (Ta (N + 1) (m + 2))) := by
      rw [pw_sum K a _ _ _ rfl, pw_sum K a _ _ _ rfl, Nat.add_comm N, ta_a]
    have b1 : K.mul b (K.mul (Frobenius.pw K b N) (Frobenius.pw K b (Tb N (m + 2)))) =
        K.mul (Frobenius.pw K b (m + 2)) (Frobenius.pw K b (Tb (N + 1) (m + 2))) := by
      rw [pw_sum K b _ _ _ rfl, pw_sum K b _ _ _ rfl, ← tb_a, show 1 + Tb N (m + 2) + N = (N + Tb N (m + 2)) + 1 by lib_nat]
      show _ = K.mul (Frobenius.pw K b (N + Tb N (m + 2))) b; lib_ring
    have a3 : K.mul a (K.mul (Frobenius.pw K a N) (Frobenius.pw K a (Ta N m))) =
        K.mul (Frobenius.pw K a (2 * N - m)) (Frobenius.pw K a (Ta (N + 1) (m + 2))) := by
      rw [pw_sum K a _ _ _ rfl, pw_sum K a _ _ _ rfl, ← ta_c N m hle, show 1 + N + Ta N m = (N + Ta N m) + 1 by lib_nat]
      show _ = K.mul (Frobenius.pw K a (N + Ta N m)) a; lib_ring
    have b3 : K.mul (Frobenius.pw K b N) (Frobenius.pw K b (Tb N m)) =
        K.mul (Frobenius.pw K b (2 * N - m)) (Frobenius.pw K b (Tb (N + 1) (m + 2))) := by
      rw [pw_sum K b _ _ _ rfl, pw_sum K b _ _ _ rfl, tb_c N m hle]
    generalize gb K Q (2 * N) (m + 2) = G2
    generalize gb K Q (2 * N) (m + 1) = G1
    generalize gb K Q (2 * N) m = G0
    symm
    calc _ = K.add (K.add (K.mul (K.mul (K.mul (Frobenius.pw K a N) (Frobenius.pw K a (Ta N (m + 2))))
            (K.mul b (K.mul (Frobenius.pw K b N) (Frobenius.pw K b (Tb N (m + 2)))))) G2)
          (K.mul (K.add K.one (Frobenius.pw K Q (2 * N + 1))) (K.mul G1 (K.mul (Frobenius.pw K a (Ta (N + 1) (m + 2))) (Frobenius.pw K b (Tb (N + 1) (m + 2)))))))
          (K.mul (K.mul (K.mul a (K.mul (Frobenius.pw K a N) (Frobenius.pw K a (Ta N m))))
            (K.mul (Frobenius.pw K b N) (Frobenius.pw K b (Tb N m)))) G0) := by lib_ring
      _ = _ := by rw [a1, b1, a3, b3]; lib_ring

end QBinom

#print axioms QBinom.pwQab
#print axioms QBinom.pw_sum
#print axioms QBinom.dg_h0
#print axioms QBinom.dg_h1
#print axioms QBinom.dg_h2
