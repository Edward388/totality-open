/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 396. found/Owf396 -- class-by-class inequalities add up without weights
  (T332, Liu--Pass forward for general one-way functions, C2e (b5) 2).

  If for every x0 in A the sums of a and b over the class {x : key x = key x0} satisfy
  sum a <= sum b, then the same holds on every union of classes {x : Pf (key x)}, in particular
  on all of A.  The proof removes one class at a time (induction on the size of the union); no
  division by the class sizes is needed:
    * find_or, mem_pos, sum_zero;
    * split_cls: [Pf (key x)] = [key x = y] + [Pf' (key x)] with Pf' = Pf and not y, when Pf y;
    * class_sum (by fuel), class_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf395

namespace Found.Owf396

open Found.Pnp8 (InL)
open Found.Owf1 (beqL)
open Found.Owf2 (bv beqL_eq beqL_refl)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_add)
open Found.Owf18 (sumL_congr_mem)

theorem find_or (P : List Bool -> Bool) : forall A : List (List Bool),
    (Exists fun x0 => InL x0 A /\ P x0 = true) \/ (forall x, InL x A -> P x = false)
  | [] => Or.inr (fun _ h => False.elim h)
  | a :: A => by
    cases ha : P a with
    | true => exact Or.inl (Exists.intro a (And.intro (Or.inl rfl) ha))
    | false =>
      cases find_or P A with
      | inl h =>
        have ⟨x0, hx, hp⟩ := h
        exact Or.inl (Exists.intro x0 (And.intro (Or.inr hx) hp))
      | inr h =>
        refine Or.inr (fun x hx => ?_)
        cases hx with
        | inl e => rw [e]; exact ha
        | inr e => exact h x e

theorem mem_pos (g : List Bool -> Nat) : forall (A : List (List Bool)) (x0 : List Bool),
    InL x0 A -> 1 <= g x0 -> 1 <= sumL g A
  | [], _, h, _ => False.elim h
  | a :: A, x0, h, hg => by
    show 1 <= sumL g A + g a
    cases h with
    | inl e => rw [<- e]; exact Nat.le_trans hg (Nat.le_add_left _ _)
    | inr e => exact Nat.le_trans (mem_pos g A x0 e hg) (Nat.le_add_right _ _)

theorem sum_zero (P : List Bool -> Bool) (a : List Bool -> Nat) : forall A : List (List Bool),
    (forall x, InL x A -> P x = false) -> sumL (fun x => bv (P x) * a x) A = 0
  | [], _ => rfl
  | y :: A, h => by
    show sumL (fun x => bv (P x) * a x) A + bv (P y) * a y = 0
    rw [sum_zero P a A (fun x hx => h x (Or.inr hx)), h y (Or.inl rfl)]
    show 0 + 0 * a y = 0
    rw [Nat.zero_mul]

def Pd (Pf : List Bool -> Bool) (y w : List Bool) : Bool := Pf w && !(beqL w y)

theorem split_cls (Pf : List Bool -> Bool) (y : List Bool) (hy : Pf y = true) (w : List Bool) (c : Nat) :
    bv (Pf w) * c = bv (beqL w y) * c + bv (Pd Pf y w) * c := by
  unfold Pd
  cases h : beqL w y with
  | true =>
    rw [beqL_eq _ _ h, hy]
    show 1 * c = 1 * c + 0 * c
    rw [Nat.zero_mul]
    exact (Nat.add_zero _).symm
  | false =>
    cases Pf w with
    | true => show 1 * c = 0 * c + 1 * c; rw [Nat.zero_mul, Nat.zero_add]
    | false => show 0 * c = 0 * c + 0 * c; rw [Nat.zero_mul]

theorem split_sum (key : List Bool -> List Bool) (Pf : List Bool -> Bool) (y : List Bool) (hy : Pf y = true)
    (a : List Bool -> Nat) (A : List (List Bool)) :
    sumL (fun x => bv (Pf (key x)) * a x) A =
      sumL (fun x => bv (beqL (key x) y) * a x) A + sumL (fun x => bv (Pd Pf y (key x)) * a x) A := by
  rw [<- sumL_add]
  exact sumL_congr_mem _ _ _ (fun x _ => split_cls Pf y hy (key x) (a x))

theorem class_sum (A : List (List Bool)) (key : List Bool -> List Bool) (a b : List Bool -> Nat)
    (h : forall x0, InL x0 A ->
      sumL (fun x => bv (beqL (key x) (key x0)) * a x) A <= sumL (fun x => bv (beqL (key x) (key x0)) * b x) A) :
    forall (k : Nat) (Pf : List Bool -> Bool), sumL (fun x => bv (Pf (key x)) * 1) A <= k ->
      sumL (fun x => bv (Pf (key x)) * a x) A <= sumL (fun x => bv (Pf (key x)) * b x) A
  | 0, Pf, hk => by
    cases find_or (fun x => Pf (key x)) A with
    | inr hz =>
      rw [sum_zero _ a A hz, sum_zero _ b A hz]
      exact Nat.le_refl 0
    | inl hx =>
      have ⟨x0, hx0, hp⟩ := hx
      have h1 := mem_pos (fun x => bv (Pf (key x)) * 1) A x0 hx0 (by rw [hp]; exact Nat.le_refl 1)
      exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans h1 hk))
  | k + 1, Pf, hk => by
    cases find_or (fun x => Pf (key x)) A with
    | inr hz =>
      rw [sum_zero _ a A hz, sum_zero _ b A hz]
      exact Nat.le_refl 0
    | inl hx =>
      have ⟨x0, hx0, hp⟩ := hx
      rw [split_sum key Pf (key x0) hp a A, split_sum key Pf (key x0) hp b A]
      have hc := split_sum key Pf (key x0) hp (fun _ => 1) A
      have h1 := mem_pos (fun x => bv (beqL (key x) (key x0)) * 1) A x0 hx0
        (by rw [beqL_refl]; exact Nat.le_refl 1)
      rw [hc] at hk
      have hk' : sumL (fun x => bv (Pd Pf (key x0) (key x)) * 1) A <= k := by
        have e := Nat.le_trans (Nat.add_le_add_right h1 _) hk
        rw [Nat.add_comm] at e
        exact Nat.le_of_succ_le_succ e
      exact Nat.add_le_add (h x0 hx0) (class_sum A key a b h k (Pd Pf (key x0)) hk')

theorem class_all (A : List (List Bool)) (key : List Bool -> List Bool) (a b : List Bool -> Nat)
    (h : forall x0, InL x0 A ->
      sumL (fun x => bv (beqL (key x) (key x0)) * a x) A <= sumL (fun x => bv (beqL (key x) (key x0)) * b x) A)
    (Pf : List Bool -> Bool) :
    sumL (fun x => bv (Pf (key x)) * a x) A <= sumL (fun x => bv (Pf (key x)) * b x) A :=
  class_sum A key a b h _ Pf (Nat.le_refl _)

end Found.Owf396

#print axioms Found.Owf396.find_or
#print axioms Found.Owf396.mem_pos
#print axioms Found.Owf396.sum_zero
#print axioms Found.Owf396.split_cls
#print axioms Found.Owf396.split_sum
#print axioms Found.Owf396.class_sum
#print axioms Found.Owf396.class_all
