/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 54. found/Owf54 -- the counting core of the regular-OWF reduction: a Cauchy--Schwarz
  aggregation in Nat.

    * two_le: r * r <= x * y implies 2 r <= x + y;
    * agg: if R(i)^2 <= U(i) C(i) for every i in A then (sum R)^2 <= (sum U)(sum C);
    * succ_sq: for a list P (the preimages of y), a hash h to k' bits and a test ok on hash values,
        (#{x in P : ok(h x)})^2 <= #{v : ok v} * #{(x, x') in P^2 : h x = h x'},
      i.e. a test that succeeds on the real hash values often succeeds on uniform values often.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf53

namespace Found.Owf54

open Found.Pnp8 (allBits InL allBits_len)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf33 (sum_prod)

theorem two_le (r x y : Nat) (h : r * r <= x * y) : 2 * r <= x + y := by
  cases Nat.lt_or_ge (x + y) (2 * r) with
  | inr hge => exact hge
  | inl hlt =>
    have h1 : (x + y + 1) * (x + y + 1) <= (2 * r) * (2 * r) := Nat.mul_le_mul hlt hlt
    have h2 : (2 * r) * (2 * r) <= 4 * (x * y) := by
      have e : (2 * r) * (2 * r) = 4 * (r * r) := by lib_nat
      rw [e]
      exact Nat.mul_le_mul_left 4 h
    have h3 : 4 * (x * y) <= (x + y) * (x + y) := by
      have a := Found.Owf23.amgm x y
      have e1 : (x + y) * (x + y) = (x * x + y * y) + (x * y + x * y) := by lib_nat
      have e2 : 4 * (x * y) = (x * y + x * y) + (x * y + x * y) := by lib_nat
      rw [e1, e2]
      exact Nat.add_le_add_right a _
    have h4 := Nat.le_trans h1 (Nat.le_trans h2 h3)
    have e3 : (x + y + 1) * (x + y + 1) = (x + y) * (x + y) + (x + y + x + y + 1) := by lib_nat
    rw [e3] at h4
    have h5 := Found.Owf3.add_cancel_le _ _ 0 (Nat.le_trans h4 (Nat.le_of_eq (Nat.add_zero _).symm))
    exact absurd h5 (Nat.not_succ_le_zero _)

theorem pt (Ri Rj Ui Uj Ci Cj : Nat) (hi : Ri * Ri <= Ui * Ci) (hj : Rj * Rj <= Uj * Cj) :
    Ri * Rj + Ri * Rj <= Ui * Cj + Uj * Ci := by
  have h := Nat.mul_le_mul hi hj
  have e1 : Ri * Ri * (Rj * Rj) = (Ri * Rj) * (Ri * Rj) := by lib_nat
  have e2 : Ui * Ci * (Uj * Cj) = (Ui * Cj) * (Uj * Ci) := by lib_nat
  rw [e1, e2] at h
  have t := two_le _ _ _ h
  have e3 : 2 * (Ri * Rj) = Ri * Rj + Ri * Rj := by lib_nat
  rw [e3] at t
  exact t

/-- Cauchy--Schwarz aggregation. -/
theorem agg (R U C : List Bool -> Nat) (A : List (List Bool)) (h : forall i, InL i A -> R i * R i <= U i * C i) :
    sumL R A * sumL R A <= sumL U A * sumL C A := by
  rw [sum_prod, sum_prod]
  have h2 : sumL (fun i => sumL (fun j => R i * R j) A) A + sumL (fun i => sumL (fun j => R i * R j) A) A <=
      sumL (fun i => sumL (fun j => U i * C j) A) A + sumL (fun i => sumL (fun j => U i * C j) A) A := by
    rw [← sumL_add]
    have t : sumL (fun i => sumL (fun j => R i * R j) A + sumL (fun j => R i * R j) A) A <=
        sumL (fun i => sumL (fun j => U i * C j + U j * C i) A) A := by
      refine sumL_mono _ _ _ (fun i hi => ?_)
      rw [← sumL_add]
      exact sumL_mono _ _ _ (fun j hj => pt _ _ _ _ _ _ (h i hi) (h j hj))
    refine Nat.le_trans t (Nat.le_of_eq ?_)
    rw [sumL_congr _ _ (fun i => sumL_add _ _ A), sumL_add]
    rw [sumL_swap (fun i j => U j * C i) A A]
  have e : forall X, X + X = 2 * X := fun X => by lib_nat
  rw [e, e] at h2
  exact Found.Owf10.mul_cancel_le 2 _ _ (Nat.le_succ 1) h2

/-- A test succeeding on real hash values succeeds on uniform values. -/
theorem succ_sq (k' : Nat) (P : List (List Bool)) (h : List Bool -> List Bool) (hl : forall x, InL x P -> (h x).length = k')
    (ok : List Bool -> Bool) :
    count (fun x => ok (h x)) P * count (fun x => ok (h x)) P <=
      count ok (allBits k') * sumL (fun x => count (fun x' => beqL (h x') (h x)) P) P := by
  -- regroup by hash value: N v = #{x in P : h x = v}
  have eR : count (fun x => ok (h x)) P = sumL (fun v => bv (ok v) * count (fun x => beqL (h x) v) P) (allBits k') := by
    rw [← sumL_bv]
    have t : forall x, InL x P -> bv (ok (h x)) = sumL (fun v => bv (ok v) * bv (beqL (h x) v)) (allBits k') :=
      fun x hx => (Found.Owf42.pick k' (fun v => bv (ok v)) (h x) (hl x hx)).symm
    rw [sumL_congr_mem _ _ P t, sumL_swap (fun x v => bv (ok v) * bv (beqL (h x) v)) (allBits k') P]
    refine sumL_congr _ _ (fun v => ?_) _
    rw [Found.Owf33.sumL_mulL, sumL_bv]
  have eC' : sumL (fun v => count (fun x => beqL (h x) v) P * count (fun x => beqL (h x) v) P) (allBits k') =
      sumL (fun x => count (fun x' => beqL (h x') (h x)) P) P := by
    have e1 : forall v, count (fun x => beqL (h x) v) P * count (fun x => beqL (h x) v) P =
        sumL (fun x => sumL (fun x' => bv (beqL (h x) v) * bv (beqL (h x') v)) P) P := by
      intro v
      rw [← sumL_bv (fun x => beqL (h x) v) P, sum_prod]
    rw [sumL_congr _ _ e1 (allBits k'),
      sumL_swap (fun v x => sumL (fun x' => bv (beqL (h x) v) * bv (beqL (h x') v)) P) P (allBits k')]
    refine sumL_congr_mem _ _ P (fun x hx => ?_)
    rw [sumL_swap (fun v x' => bv (beqL (h x) v) * bv (beqL (h x') v)) P (allBits k'), ← sumL_bv]
    refine sumL_congr_mem _ _ P (fun x' _ => ?_)
    rw [Found.Owf33.meet k' (h x) (h x') (hl x hx), Found.Pnp211.beqL_symm]
  have eC := eC'.symm
  rw [eR, eC, ← sumL_bv]
  apply agg
  intro v _
  generalize count (fun x => beqL (h x) v) P = c
  cases ok v with
  | false =>
    show 0 * c * (0 * c) <= 0 * (c * c)
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | true =>
    show 1 * c * (1 * c) <= 1 * (c * c)
    rw [Nat.one_mul, Nat.one_mul]
    exact Nat.le_refl _

end Found.Owf54

#print axioms Found.Owf54.two_le
#print axioms Found.Owf54.pt
#print axioms Found.Owf54.agg
#print axioms Found.Owf54.succ_sq
