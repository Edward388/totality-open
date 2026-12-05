/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 70. found/Owf70 -- the regular-OWF inversion bound on a layer: if every x in the
  layer S has exactly c preimages inside S, 2^(k-1) <= c <= 2^k (i.e. 2^k <= 2c), and the hash has
  k + 1 bits, then
      R^2 * 2^(k+1) <= 6 * U * (|S| * 2^((k+1) n)),
  i.e. (Pr[inverting F on S])^2 <= 6 * Pr[inverting f on S with a uniform hash value].

    * lay_ar: the arithmetic;
    * layer_inv: the bound, from reg_redS (piece 69) and layer_hash (piece 68).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf69

namespace Found.Owf70

open Found.Pnp8 (allBits InL)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf20 (rT)
open Found.Owf35 (Flat)
open Found.Owf52 (coll)
open Found.Owf53 (gH)
open Found.Owf68 (layer_hash)
open Found.Owf69 (RegS reg_redS)

theorem lay_ar (c P R U C K H : Nat) (hc : 1 <= c) (hP : P <= c + c)
    (h1 : c * (R * R) <= U * C) (h2 : C * (P + P) <= K * (H * (P + P) + P * H)) :
    R * R * (P + P) <= 6 * U * (K * H) := by
  apply Found.Owf10.mul_cancel_le c _ _ hc
  have t1 := Nat.mul_le_mul_right (P + P) h1
  have t2 := Nat.mul_le_mul_left U h2
  have e1 : U * C * (P + P) = U * (C * (P + P)) := by lib_nat
  rw [e1] at t1
  have t3 := Nat.le_trans t1 t2
  have e2 : U * (K * (H * (P + P) + P * H)) = 3 * U * K * H * P := by lib_nat
  rw [e2] at t3
  have t4 := Nat.le_trans t3 (Nat.mul_le_mul_left (3 * U * K * H) hP)
  have e3 : c * (R * R) * (P + P) = c * (R * R * (P + P)) := by lib_nat
  have e4 : 3 * U * K * H * (c + c) = c * (6 * U * (K * H)) := by lib_nat
  rw [e3, e4] at t4
  exact t4

/-- Inverting F on a layer gives inverting f on the layer, with a square loss. -/
theorem layer_inv (f : List Bool -> List Bool) (n k L : Nat) (S : List (List Bool)) (c : Nat)
    (hc : 1 <= c) (hck : c <= pow2 k) (hkc : pow2 k <= c + c)
    (hS : forall x, InL x S -> x.length = n) (hF : Flat S) (hr : RegS f S c)
    (hlf : forall x, x.length = n -> (f x).length = L) (ok : List Bool -> List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (k + 1) x s))) S) (allBits ((k + 1) * n)) *
        sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (k + 1) x s))) S) (allBits ((k + 1) * n)) *
        pow2 (k + 1) <=
      6 * sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits (k + 1))) S) (allBits ((k + 1) * n)) *
        (count (fun _ => true) S * pow2 ((k + 1) * n)) := by
  have h1 := reg_redS f n (k + 1) L S c hc hS hr hlf ok
  have h2 := layer_hash f (k + 1) n k L S hS hF (fun x hx => by rw [hr x hx]; exact hck) hlf
  generalize sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (k + 1) x s))) S) (allBits ((k + 1) * n)) = R at h1 ⊢
  generalize sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits (k + 1))) S) (allBits ((k + 1) * n)) = U at h1 ⊢
  generalize sumL (fun s => coll (Found.Owf36.img (gH f (k + 1) s) S)) (allBits ((k + 1) * n)) = C at h1 h2
  show R * R * (pow2 k + pow2 k) <= _
  have h2' : C * (pow2 k + pow2 k) <= count (fun _ => true) S *
      (pow2 ((k + 1) * n) * (pow2 k + pow2 k) + pow2 k * pow2 ((k + 1) * n)) := h2
  exact lay_ar c (pow2 k) R U C _ _ hc hkc h1 h2'

end Found.Owf70

#print axioms Found.Owf70.lay_ar
#print axioms Found.Owf70.layer_inv
