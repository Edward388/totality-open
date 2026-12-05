/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 78. found/Owf78 -- two tools for the known-layer construction:

    * layer_invT: the layer inversion bound (piece 70) with r unused trailing seed bits:
        R^2 * 2^(k+1) <= 6 * U * (|S| * 2^((k+1) n + r)),
      both sums taken over seeds of length (k+1) n + r (the hash reads only the first (k+1) n bits);
    * four_le, two_le, aggN: the Cauchy--Schwarz aggregation over an index range 0..M
      (if R_c^2 <= U_c C_c for every c <= M then (sum R)^2 <= (sum U)(sum C)).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf77

namespace Found.Owf78

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT sumL_const_eq)
open Found.Owf21 (sumL_split)
open Found.Owf33 (sumL_mulL)
open Found.Owf35 (Flat)
open Found.Owf54 (agg)
open Found.Owf69 (RegS)
open Found.Owf70 (layer_inv)
open Found.Owf72 (sumN)
open Found.Owf77 (rT_app)

/-- The layer inversion bound with unused trailing seed bits. -/
theorem layer_invT (f : List Bool -> List Bool) (n k L r : Nat) (S : List (List Bool)) (c : Nat)
    (hc : 1 <= c) (hck : c <= pow2 k) (hkc : pow2 k <= c + c)
    (hS : forall x, InL x S -> x.length = n) (hF : Flat S) (hr : RegS f S c)
    (hlf : forall x, x.length = n -> (f x).length = L) (ok : List Bool -> List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (k + 1) x s))) S) (allBits ((k + 1) * n + r)) *
        sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (k + 1) x s))) S) (allBits ((k + 1) * n + r)) *
        pow2 (k + 1) <=
      6 * sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits (k + 1))) S)
          (allBits ((k + 1) * n + r)) *
        (count (fun _ => true) S * pow2 ((k + 1) * n + r)) := by
  have eR : sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (k + 1) x s))) S) (allBits ((k + 1) * n + r)) =
      sumL (fun t => sumL (fun u => sumL (fun x => bv (ok (u ++ t) (f x) (rT (k + 1) x u))) S)
        (allBits ((k + 1) * n))) (allBits r) := by
    rw [sumL_split r ((k + 1) * n), sumL_swap _ (allBits r) (allBits ((k + 1) * n))]
    refine sumL_congr_mem _ _ _ (fun t _ => sumL_congr_mem _ _ _ (fun u hu => sumL_congr_mem _ _ _ (fun x hx => ?_)))
    rw [rT_app (k + 1) x u t (by rw [allBits_len _ u hu, hS x hx])]
  have eU : sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits (k + 1))) S)
        (allBits ((k + 1) * n + r)) =
      sumL (fun t => sumL (fun u => sumL (fun x => count (fun v => ok (u ++ t) (f x) v) (allBits (k + 1))) S)
        (allBits ((k + 1) * n))) (allBits r) := by
    rw [sumL_split r ((k + 1) * n), sumL_swap _ (allBits r) (allBits ((k + 1) * n))]
  rw [eR, eU]
  have hP := Found.Owf1.pow2_pos (k + 1)
  have h := agg
    (fun t => sumL (fun u => sumL (fun x => bv (ok (u ++ t) (f x) (rT (k + 1) x u))) S)
      (allBits ((k + 1) * n)) * pow2 (k + 1))
    (fun t => 6 * sumL (fun u => sumL (fun x => count (fun v => ok (u ++ t) (f x) v) (allBits (k + 1))) S)
      (allBits ((k + 1) * n)))
    (fun _ => count (fun _ => true) S * pow2 ((k + 1) * n) * pow2 (k + 1)) (allBits r)
    (fun t _ => by
      have h1 : sumL (fun u => sumL (fun x => bv (ok (u ++ t) (f x) (rT (k + 1) x u))) S)
            (allBits ((k + 1) * n)) *
          sumL (fun u => sumL (fun x => bv (ok (u ++ t) (f x) (rT (k + 1) x u))) S)
            (allBits ((k + 1) * n)) * pow2 (k + 1) <=
          6 * sumL (fun u => sumL (fun x => count (fun v => ok (u ++ t) (f x) v) (allBits (k + 1))) S)
            (allBits ((k + 1) * n)) * (count (fun _ => true) S * pow2 ((k + 1) * n)) :=
        layer_inv f n k L S c hc hck hkc hS hF hr hlf (fun s y v => ok (s ++ t) y v)
      generalize sumL (fun u => sumL (fun x => bv (ok (u ++ t) (f x) (rT (k + 1) x u))) S)
        (allBits ((k + 1) * n)) = A at h1 ⊢
      generalize sumL (fun u => sumL (fun x => count (fun v => ok (u ++ t) (f x) v) (allBits (k + 1))) S)
        (allBits ((k + 1) * n)) = B at h1 ⊢
      generalize pow2 (k + 1) = P at h1 ⊢
      generalize count (fun _ => true) S * pow2 ((k + 1) * n) = Z at h1 ⊢
      have t := Nat.mul_le_mul_right P h1
      have e1 : A * A * P * P = A * P * (A * P) := by lib_nat
      have e2 : 6 * B * Z * P = 6 * B * (Z * P) := by lib_nat
      rw [e1, e2] at t
      exact t)
  rw [sumL_mulR, sumL_mulL, sumL_const_eq, Found.Owf8.len_allBits] at h
  rw [Found.Owf5.pow2_add ((k + 1) * n) r]
  generalize sumL (fun t => sumL (fun u => sumL (fun x => bv (ok (u ++ t) (f x) (rT (k + 1) x u))) S)
    (allBits ((k + 1) * n))) (allBits r) = A at h ⊢
  generalize sumL (fun t => sumL (fun u => sumL (fun x => count (fun v => ok (u ++ t) (f x) v) (allBits (k + 1))) S)
    (allBits ((k + 1) * n))) (allBits r) = B at h ⊢
  generalize pow2 (k + 1) = P at h hP ⊢
  generalize count (fun _ => true) S = K at h ⊢
  generalize pow2 ((k + 1) * n) = H at h ⊢
  generalize pow2 r = Q at h ⊢
  apply Found.Owf10.mul_cancel_le P _ _ hP
  have e1 : A * P * (A * P) = P * (A * A * P) := by lib_nat
  have e2 : 6 * B * (Q * (K * H * P)) = P * (6 * B * (K * (H * Q))) := by lib_nat
  rw [e1, e2] at h
  exact h

theorem four_le (x y : Nat) : x * y + x * y + (x * y + x * y) <= (x + y) * (x + y) := by
  cases Nat.lt_or_ge x y with
  | inl hl =>
    have ⟨d, hd⟩ := Found.Owf10.exists_add x y (Nat.le_of_lt hl)
    subst hd
    have e : (x + (x + d)) * (x + (x + d)) = x * (x + d) + x * (x + d) + (x * (x + d) + x * (x + d)) + d * d := by
      lib_nat
    rw [e]
    exact Nat.le_add_right _ _
  | inr hg =>
    have ⟨d, hd⟩ := Found.Owf10.exists_add y x hg
    subst hd
    have e : (y + d + y) * (y + d + y) = (y + d) * y + (y + d) * y + ((y + d) * y + (y + d) * y) + d * d := by
      lib_nat
    rw [e]
    exact Nat.le_add_right _ _

theorem two_le (A a B b C c : Nat) (h1 : A * A <= B * C) (h2 : a * a <= b * c) :
    A * a + A * a <= B * c + b * C := by
  apply Found.Owf57.sq_le
  have t1 := Nat.mul_le_mul h1 h2
  have e1 : (A * a + A * a) * (A * a + A * a) = A * A * (a * a) + A * A * (a * a) + (A * A * (a * a) + A * A * (a * a)) := by
    lib_nat
  have e2 : B * C * (b * c) = B * c * (b * C) := by lib_nat
  rw [e1]
  rw [e2] at t1
  have t2 := Nat.add_le_add (Nat.add_le_add t1 t1) (Nat.add_le_add t1 t1)
  exact Nat.le_trans t2 (four_le (B * c) (b * C))

/-- Cauchy--Schwarz aggregation over an index range. -/
theorem aggN (R U C : Nat -> Nat) : forall M, (forall c, c <= M -> R c * R c <= U c * C c) ->
    sumN R M * sumN R M <= sumN U M * sumN C M
  | 0, h => h 0 (Nat.le_refl 0)
  | M + 1, h => by
    have ih := aggN R U C M (fun c hc => h c (Nat.le_trans hc (Nat.le_succ M)))
    have hl := h (M + 1) (Nat.le_refl _)
    show (sumN R M + R (M + 1)) * (sumN R M + R (M + 1)) <= (sumN U M + U (M + 1)) * (sumN C M + C (M + 1))
    have hm := two_le _ _ _ _ _ _ ih hl
    generalize sumN R M = A at ih hm ⊢
    generalize sumN U M = B at ih hm ⊢
    generalize sumN C M = Z at ih hm ⊢
    generalize R (M + 1) = a at hl hm ⊢
    generalize U (M + 1) = b at hl hm ⊢
    generalize C (M + 1) = z at hl hm ⊢
    have e1 : (A + a) * (A + a) = A * A + (A * a + A * a) + a * a := by lib_nat
    have e2 : (B + b) * (Z + z) = B * Z + (B * z + b * Z) + b * z := by lib_nat
    rw [e1, e2]
    exact Nat.add_le_add (Nat.add_le_add ih hm) hl

end Found.Owf78

#print axioms Found.Owf78.layer_invT
#print axioms Found.Owf78.four_le
#print axioms Found.Owf78.two_le
#print axioms Found.Owf78.aggN
