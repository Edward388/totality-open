/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 242. found/Owf242 -- from the candidate bound to the one-bit-stretch form
  (T332L, P5c (ii), arithmetic part).

  Owf239.fool_gc has the shape  X 2 E P <= Y E P + S (2E 2^(N+1) + 6E 2^N + T P)
  with P = 2^N 2^(N+1) = Q (Q + Q), Q = 2^N.  If 10 K <= Q and 2 K T <= E then
  X 2 K <= Y K + S, the shape of the hypothesis hf of Owf233.stretch_at (K = l F + 2,
  S = 2^(seed length + 1)).
    * conv, err_pow.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf241

namespace Found.Owf242

open Found.Owf10 (mul_cancel_le)
open Found.Pnp9 (pow2)
open Found.Owf5 (pow2_add)

theorem conv (X Y S K E T Q : Nat) (hQ : 10 * K <= Q) (hE : 2 * K * T <= E) (hE1 : 1 <= E) (hQ1 : 1 <= Q)
    (h : X * 2 * E * (Q * (Q + Q)) <= Y * E * (Q * (Q + Q)) +
      S * (E * 2 * (Q + Q) + E * 6 * Q + T * Q * (Q + Q))) :
    X * 2 * K <= Y * K + S := by
  have hKR : K * (E * 2 * (Q + Q) + E * 6 * Q + T * Q * (Q + Q)) <= E * (Q * (Q + Q)) := by
    have e1 : K * (E * 2 * (Q + Q) + E * 6 * Q + T * Q * (Q + Q)) =
        (10 * K) * (E * Q) + (2 * K * T) * (Q * Q) := by lib_nat
    have e2 : E * (Q * (Q + Q)) = Q * (E * Q) + E * (Q * Q) := by lib_nat
    rw [e1, e2]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hQ) (Nat.mul_le_mul_right _ hE)
  have h2 := Nat.mul_le_mul_right K h
  have h3 : (Y * E * (Q * (Q + Q)) + S * (E * 2 * (Q + Q) + E * 6 * Q + T * Q * (Q + Q))) * K <=
      Y * E * (Q * (Q + Q)) * K + S * (E * (Q * (Q + Q))) := by
    have e3 : (Y * E * (Q * (Q + Q)) + S * (E * 2 * (Q + Q) + E * 6 * Q + T * Q * (Q + Q))) * K =
        Y * E * (Q * (Q + Q)) * K + S * (K * (E * 2 * (Q + Q) + E * 6 * Q + T * Q * (Q + Q))) := by lib_nat
    rw [e3]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left S hKR) _
  have h4 : E * (Q * (Q + Q)) * (X * 2 * K) <= E * (Q * (Q + Q)) * (Y * K + S) := by
    have e4 : E * (Q * (Q + Q)) * (X * 2 * K) = X * 2 * E * (Q * (Q + Q)) * K := by lib_nat
    have e5 : E * (Q * (Q + Q)) * (Y * K + S) = Y * E * (Q * (Q + Q)) * K + S * (E * (Q * (Q + Q))) := by lib_nat
    rw [e4, e5]
    exact Nat.le_trans h2 h3
  have hC : 1 * (1 * (1 + 1)) <= E * (Q * (Q + Q)) :=
    Nat.mul_le_mul hE1 (Nat.mul_le_mul hQ1 (Nat.add_le_add hQ1 hQ1))
  exact mul_cancel_le _ _ _ (Nat.le_trans (Nat.le_succ 1) hC) h4

/-- The error factor of fool_gc is 2^(seed length + 1). -/
theorem err_pow (Ls K0 m1 m2 : Nat) (h : m1 + m2 = K0 + 1) :
    pow2 (m2 * K0) * pow2 m2 * pow2 Ls * pow2 m1 = pow2 (Ls + (K0 + m2 * K0) + 1) := by
  rw [<- pow2_add, <- pow2_add, <- pow2_add]
  have e1 : m2 * K0 + m2 + Ls + m1 = Ls + (m1 + m2) + m2 * K0 := by lib_nat
  rw [e1, h]
  have e2 : Ls + (K0 + 1) + m2 * K0 = Ls + (K0 + m2 * K0) + 1 := by lib_nat
  rw [e2]

end Found.Owf242

#print axioms Found.Owf242.conv
#print axioms Found.Owf242.err_pow
