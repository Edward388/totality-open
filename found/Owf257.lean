/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 257. found/Owf257 -- size bounds for the candidate parameters (T332L, P5e).

  The parameter string pc n t1 m1 m2 A B has length 2 (n + t1 + m1 + m2 + A + B) + 12 (pc_len).
  For every candidate i <= K + 1: m1Of K i <= K + 1 (m1Of_le), so its seed length is at most
  (K + 1) C + (K0 + (K + 1) K0) (slen_le) and its parameter string is at most
  2 (N + (t+1) + 2 (K+1) + (K+1) C + K0) + 12 (pAt_le).
    * pc_len, subR_le, m1Of_le, slen_le, pAt_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf256

namespace Found.Owf257

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf147 (tr_len)
open Found.Owf245 (pc)
open Found.Owf255 (subR m1Of slen)
open Found.Owf256 (K0 Cc pAt)

theorem pc_len (n t1 m1 m2 A B : Nat) :
    (pc n t1 m1 m2 A B).length = 2 * (n + t1 + m1 + m2 + A + B) + 12 := by
  show (enc (tr n) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr A) (enc (tr B) [])))))).length = _
  rw [Found.Pnp81.enc_len, Found.Pnp81.enc_len, Found.Pnp81.enc_len, Found.Pnp81.enc_len,
    Found.Pnp81.enc_len, Found.Pnp81.enc_len, tr_len, tr_len, tr_len, tr_len, tr_len, tr_len]
  show n + n + (t1 + t1 + (m1 + m1 + (m2 + m2 + (A + A + (B + B + (0 + 2) + 2) + 2) + 2) + 2) + 2) = _
  lib_nat

theorem subR_le : forall (i K : Nat), subR i K <= K + 1
  | 0, _ => Nat.le_refl _
  | _ + 1, 0 => Nat.zero_le _
  | i + 1, K + 1 => Nat.le_trans (subR_le i K) (Nat.le_succ _)

theorem m1Of_le (K i : Nat) : m1Of K i <= K + 1 := subR_le i K

theorem slen_le (C K0 K i : Nat) (hi : i <= K + 1) :
    slen C K0 K i <= (K + 1) * C + (K0 + (K + 1) * K0) :=
  Nat.add_le_add (Nat.mul_le_mul_right C (m1Of_le K i))
    (Nat.add_le_add_left (Nat.mul_le_mul_right K0 hi) K0)

theorem pAt_le (f : List Bool -> List Bool) (N t i : Nat) (hi : i <= K0 N t + 1) :
    (pAt f N t i).length <=
      2 * (N + (t + 1) + (K0 N t + 1) + (K0 N t + 1) + (K0 N t + 1) * Cc f N t + K0 N t) + 12 := by
  show (pc N (t + 1) (m1Of (K0 N t) i) i (m1Of (K0 N t) i * Cc f N t) (K0 N t)).length <= _
  rw [pc_len]
  refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 ?_) 12
  have h1 := m1Of_le (K0 N t) i
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h1 _) hi)
    (Nat.mul_le_mul_right _ h1)) _

end Found.Owf257

#print axioms Found.Owf257.pc_len
#print axioms Found.Owf257.subR_le
#print axioms Found.Owf257.m1Of_le
#print axioms Found.Owf257.slen_le
#print axioms Found.Owf257.pAt_le
