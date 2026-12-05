/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 56. found/Owf56 -- the regular-OWF reduction with k' = k + 1 hash bits:
      R^2 * 2^(k+1) <= 3 * U * (2^n * 2^((k+1) n)),
  i.e. (Pr[inverting F])^2 <= 3 * Pr[inverting f with a uniform hash value], where
  R = #{(s, x) : ok(s, f x, h_s x)} and U = #{(s, x, v) : ok(s, f x, v)}.

    * kk_ar: the arithmetic joining reg_red and reg_hash;
    * reg_inv: the bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf55

namespace Found.Owf56

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf20 (rT)
open Found.Owf52 (coll Reg)
open Found.Owf53 (gH reg_hash)
open Found.Owf55 (reg_red)

theorem kk_ar (P R U C T H : Nat) (hP : 1 <= P)
    (h1 : P * (R * R) <= U * C) (h2 : C * (P + P) <= T * (H * (P + P) + P * H)) :
    R * R * (P + P) <= 3 * U * (T * H) := by
  apply Found.Owf10.mul_cancel_le P _ _ hP
  have t1 := Nat.mul_le_mul_right (P + P) h1
  have t2 := Nat.mul_le_mul_left U h2
  have e1 : U * C * (P + P) = U * (C * (P + P)) := by lib_nat
  rw [e1] at t1
  have t3 := Nat.le_trans t1 t2
  have e2 : P * (R * R) * (P + P) = P * (R * R * (P + P)) := by lib_nat
  have e3 : U * (T * (H * (P + P) + P * H)) = P * (3 * U * (T * H)) := by lib_nat
  rw [e2, e3] at t3
  exact t3

/-- Inverting F = (s, f x, h_s x) gives inverting f, with a square loss. -/
theorem reg_inv (f : List Bool -> List Bool) (n k L : Nat) (hr : Reg f n k)
    (hlf : forall x, x.length = n -> (f x).length = L) (ok : List Bool -> List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (k + 1) x s))) (allBits n)) (allBits ((k + 1) * n)) *
        sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (k + 1) x s))) (allBits n)) (allBits ((k + 1) * n)) *
        pow2 (k + 1) <=
      3 * sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits (k + 1))) (allBits n)) (allBits ((k + 1) * n)) *
        (pow2 n * pow2 ((k + 1) * n)) := by
  have h1 := reg_red f n k (k + 1) L hr hlf ok
  have h2 := reg_hash f (k + 1) n k L hr hlf
  generalize sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (k + 1) x s))) (allBits n)) (allBits ((k + 1) * n)) = R at h1 ⊢
  generalize sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits (k + 1))) (allBits n)) (allBits ((k + 1) * n)) = U at h1 ⊢
  generalize sumL (fun s => coll (Found.Owf36.img (gH f (k + 1) s) (allBits n))) (allBits ((k + 1) * n)) = C at h1 h2
  show R * R * (pow2 k + pow2 k) <= _
  have h2' : C * (pow2 k + pow2 k) <= pow2 n * (pow2 ((k + 1) * n) * (pow2 k + pow2 k) + pow2 k * pow2 ((k + 1) * n)) := h2
  exact kk_ar (pow2 k) R U C (pow2 n) (pow2 ((k + 1) * n)) (Found.Owf1.pow2_pos k) h1 h2'

end Found.Owf56

#print axioms Found.Owf56.kk_ar
#print axioms Found.Owf56.reg_inv
