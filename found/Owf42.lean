/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 42. found/Owf42 -- two tools for joining the hybrid with the leftover hash lemma.

    * pick: summing g(y) [h = y] over all m-bit y gives g(h);
    * bucket: for a source S of n-bit strings and a seed s of length m n,
        sum_{x in S} [T(s, h_s x)] = sum_y [T(s, y)] N(s, y);
    * sq_root: a^2 + b^2 <= 2 a b + c^2 implies a <= b + c (no subtraction, no square roots);
    * lhl_lin: the extractor inequality of Owf35 in linear form,
        A * 2^e <= B * 2^e + H M K.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf41

namespace Found.Owf42

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT len_rT)
open Found.Owf33 (N)
open Found.Owf35 (Flat)

theorem pick_pt (g : List Bool -> Nat) (h y : List Bool) : g y * bv (beqL h y) = bv (beqL h y) * g h := by
  cases e : beqL h y with
  | false =>
    show g y * 0 = 0 * g h
    rw [Nat.mul_zero]
    exact (Nat.zero_mul _).symm
  | true =>
    rw [Found.Owf2.beqL_eq h y e]
    exact Nat.mul_comm _ _

theorem pick (m : Nat) (g : List Bool -> Nat) (h : List Bool) (hl : h.length = m) :
    sumL (fun y => g y * bv (beqL h y)) (allBits m) = g h := by
  rw [sumL_congr _ _ (fun y => pick_pt g h y), sumL_mulR, sumL_bv,
    Found.Owf3.count_ext _ (fun y => beqL y h) (fun y => Found.Pnp211.beqL_symm _ _),
    Found.Owf2.count_one m h hl, Nat.one_mul]

theorem bucket (m n : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n) (s : List Bool)
    (hs : s.length = m * n) (T : List Bool -> Bool) :
    sumL (fun x => bv (T (rT m x s))) S = sumL (fun y => bv (T y) * N m S s y) (allBits m) := by
  have e1 : sumL (fun y => bv (T y) * N m S s y) (allBits m) =
      sumL (fun y => sumL (fun x => bv (T y) * bv (beqL (rT m x s) y)) S) (allBits m) := by
    refine sumL_congr _ _ (fun y => ?_) _
    show bv (T y) * count (fun x => beqL (rT m x s) y) S = _
    rw [← sumL_bv, Found.Owf33.sumL_mulL]
  rw [e1, sumL_swap (fun y x => bv (T y) * bv (beqL (rT m x s) y)) S (allBits m)]
  refine sumL_congr_mem _ _ S (fun x hx => ?_)
  have hl : (rT m x s).length = m := len_rT m x s (by rw [hs, hS x hx])
  exact (pick m (fun y => bv (T y)) (rT m x s) hl).symm

theorem sq_lt (c d : Nat) (h : c + 1 <= d) : c * c + 1 <= d * d := by
  have h2 := Nat.mul_le_mul h h
  refine Nat.le_trans ?_ h2
  have e : (c + 1) * (c + 1) = c * c + 1 + (c + c) := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem sq_root (a b c : Nat) (h : a * a + b * b <= 2 * a * b + c * c) : a <= b + c := by
  cases Nat.le_total a b with
  | inl hab => exact Nat.le_trans hab (Nat.le_add_right _ _)
  | inr hba =>
    have ⟨d, hd⟩ := Found.Owf10.exists_add b a hba
    rw [← hd] at h
    have e1 : (b + d) * (b + d) + b * b = (b * b + b * b + 2 * b * d) + d * d := by lib_nat
    have e2 : 2 * (b + d) * b + c * c = (b * b + b * b + 2 * b * d) + c * c := by lib_nat
    rw [e1, e2] at h
    have hdc : d * d <= c * c := Found.Owf3.add_cancel_le _ _ _ h
    cases Nat.lt_or_ge c d with
    | inl hlt =>
      have := Nat.le_trans (sq_lt c d hlt) hdc
      exact False.elim (Nat.lt_irrefl _ this)
    | inr hle => rw [← hd]; exact Nat.add_le_add_left hle b

/-- The extractor inequality in linear form. -/
theorem lhl_lin (m n e : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n) (hF : Flat S)
    (hK : pow2 m * pow2 (2 * e) <= count (fun _ => true) S)
    (T : List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) * pow2 e <=
      sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) * pow2 e +
        pow2 (m * n) * pow2 m * count (fun _ => true) S := by
  have h := Found.Owf35.lhl_ext m n e S hS hF hK T
  generalize sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) = A at h ⊢
  generalize sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) = B at h ⊢
  generalize pow2 (m * n) * pow2 m * count (fun _ => true) S = X at h ⊢
  have e2 : pow2 (2 * e) = pow2 e * pow2 e := by
    rw [← Found.Owf5.pow2_add]
    refine congrArg pow2 ?_
    show 2 * e = e + e
    lib_nat
  rw [e2] at h
  generalize pow2 e = P at h ⊢
  apply sq_root
  have e3 : A * P * (A * P) + B * P * (B * P) = (A * A + B * B) * (P * P) := by lib_nat
  have e4 : 2 * (A * P) * (B * P) + X * X = 2 * A * B * (P * P) + X * X := by lib_nat
  rw [e3, e4]
  exact h

end Found.Owf42

#print axioms Found.Owf42.pick_pt
#print axioms Found.Owf42.pick
#print axioms Found.Owf42.bucket
#print axioms Found.Owf42.sq_lt
#print axioms Found.Owf42.sq_root
#print axioms Found.Owf42.lhl_lin
