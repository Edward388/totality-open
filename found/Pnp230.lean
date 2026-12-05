/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 230. found/Pnp230 -- Nechiporuk's method, part 3: summing over disjoint blocks.

    * Yb b j: the block of variables j b, ..., j b + b - 1; Yb_disj: blocks are disjoint;
    * sumJ, sum_lY: the leaves in m blocks add up to at most the leaves of the formula;
    * nechiporuk: if every block j < m has more than 4 * 16^t pairwise different subfunctions,
      the formula has at least m (t + 1) leaves.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp229

namespace Found.Pnp230

open Found.Owf2 (bv)
open Found.Pnp115 (Pw)
open Found.Pnp228 (Fb evb lvb lY)
open Found.Pnp229 (DiffSub nech_block)

def Yb (b j i : Nat) : Bool := Nat.ble (j * b) i && Nat.blt i (j * b + b)

def sumJ (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | m + 1 => sumJ f m + f m

theorem and_tt (x y : Bool) (h : (x && y) = true) : x = true /\ y = true := by
  cases x <;> cases y
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact And.intro rfl rfl

theorem Yb_disj (b i j j' : Nat) (h : Yb b j i = true) (h' : Yb b j' i = true) : j = j' := by
  have a := and_tt _ _ h
  have c := and_tt _ _ h'
  have a1 : j * b <= i := Nat.le_of_ble_eq_true a.1
  have a2 : i + 1 <= j * b + b := Nat.le_of_ble_eq_true a.2
  have c1 : j' * b <= i := Nat.le_of_ble_eq_true c.1
  have c2 : i + 1 <= j' * b + b := Nat.le_of_ble_eq_true c.2
  have side : forall j j' : Nat, i + 1 <= j * b + b -> j' * b <= i -> j < j' -> False := fun j j' h2 h3 hl => by
    have t : j * b + b <= j' * b := by
      have e : (j + 1) * b = j * b + b := by lib_nat
      rw [← e]
      exact Nat.mul_le_mul_right b hl
    exact Nat.lt_irrefl i (Nat.lt_of_lt_of_le h2 (Nat.le_trans t h3))
  cases Nat.lt_or_ge j j' with
  | inl hl => exact absurd hl (side j j' a2 c1)
  | inr hg =>
    cases Nat.lt_or_ge j' j with
    | inl hl => exact absurd hl (side j' j c2 a1)
    | inr hg' => exact Nat.le_antisymm hg' hg

theorem sumJ_zero (f : Nat -> Nat) : forall m, (forall j, j < m -> f j = 0) -> sumJ f m = 0
  | 0, _ => rfl
  | m + 1, h => by
    show sumJ f m + f m = 0
    rw [sumJ_zero f m (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

theorem sum_var (b i : Nat) : forall m, sumJ (fun j => bv (Yb b j i)) m <= 1
  | 0 => Nat.zero_le 1
  | m + 1 => by
    show sumJ (fun j => bv (Yb b j i)) m + bv (Yb b m i) <= 1
    cases e : Yb b m i with
    | false => exact sum_var b i m
    | true =>
      rw [sumJ_zero _ m (fun j hj => by
        cases e2 : Yb b j i with
        | false => rfl
        | true => exact absurd (Yb_disj b i j m e2 e) (fun t => Nat.lt_irrefl m (by rw [t] at hj; exact hj)))]
      exact Nat.le_refl 1

theorem sumJ_add (f g : Nat -> Nat) : forall m, sumJ (fun j => f j + g j) m = sumJ f m + sumJ g m
  | 0 => rfl
  | m + 1 => by
    show sumJ (fun j => f j + g j) m + (f m + g m) = sumJ f m + f m + (sumJ g m + g m)
    rw [sumJ_add f g m]
    lib_nat

theorem sum_lY (b m : Nat) : forall F : Fb, sumJ (fun j => lY (Yb b j) F) m <= lvb F
  | .var i => sum_var b i m
  | .cst _ => Nat.le_of_eq (sumJ_zero _ m (fun _ _ => rfl))
  | .gate op A B => by
    show sumJ (fun j => lY (Yb b j) A + lY (Yb b j) B) m <= lvb A + lvb B
    rw [sumJ_add]
    exact Nat.add_le_add (sum_lY b m A) (sum_lY b m B)

theorem pow16_mono (a c : Nat) (h : a <= c) : 16 ^ a <= 16 ^ c := by
  cases Found.Owf10.exists_add a c h with
  | intro d hd =>
    rw [← hd]
    have t : forall d, 16 ^ a <= 16 ^ (a + d) := fun d => by
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih =>
        show 16 ^ a <= 16 ^ (a + d) * 16
        exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_of_ble_eq_true rfl)))
    exact t d

theorem sumJ_ge (f : Nat -> Nat) (c : Nat) : forall m, (forall j, j < m -> c <= f j) -> m * c <= sumJ f m
  | 0, _ => Nat.le_of_eq (Nat.zero_mul c)
  | m + 1, h => by
    show (m + 1) * c <= sumJ f m + f m
    have t := Nat.add_le_add (sumJ_ge f c m (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h m (Nat.lt_succ_self m))
    exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) t

/-- Nechiporuk's bound: many subfunctions on each of m disjoint blocks force many leaves. -/
theorem nechiporuk (b m t : Nat) (F : Fb) (S : Nat -> List (Nat -> Bool))
    (hS : forall j, j < m -> Pw (DiffSub (Yb b j) F) (S j))
    (hbig : forall j, j < m -> 4 * 16 ^ t < (S j).length) : m * (t + 1) <= lvb F := by
  refine Nat.le_trans (sumJ_ge _ (t + 1) m (fun j hj => ?_)) (sum_lY b m F)
  have t1 := nech_block (Yb b j) F (S j) (hS j hj)
  have t2 := Nat.lt_of_lt_of_le (hbig j hj) t1
  cases Nat.lt_or_ge t (lY (Yb b j) F) with
  | inl hl => exact hl
  | inr hg =>
    exact absurd (Nat.lt_of_lt_of_le t2 (Nat.mul_le_mul_left 4 (pow16_mono _ _ hg))) (Nat.lt_irrefl _)

end Found.Pnp230

#print axioms Found.Pnp230.Yb_disj
#print axioms Found.Pnp230.sum_lY
#print axioms Found.Pnp230.nechiporuk
