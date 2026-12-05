/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 431. found/Owf431 -- choosing the layer
  (T332, Liu--Pass forward for general one-way functions, B6-f 14).

  jb f n is the layer j <= n with the most inputs (best: a computed argmax).  If every fibre
  at length n has at least 2^13 points then every input has lay >= 13, so the layer of
  Owf360.reg_layer is some j + 1 and
      2^n <= (n + 1) #layer(jb),   12 <= jb.
    * pow2_le_inv, best, best_le, best_max, count_pos, fib_le, lay_ge, jb, jb_big, jb_ge.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf430

namespace Found.Owf431

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf364 (ql)

theorem pow2_lt (b : Nat) : pow2 b < pow2 (b + 1) := by
  show pow2 b < pow2 b + pow2 b
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Found.Owf1.pow2_pos b) _)

theorem pow2_le_inv (a b : Nat) (h : pow2 a <= pow2 b) : a <= b := by
  cases Nat.lt_or_ge b a with
  | inl hlt =>
    have h1 : pow2 (b + 1) <= pow2 a := Found.Owf5.pow2_mono _ _ hlt
    exact absurd (Nat.lt_of_lt_of_le (pow2_lt b) (Nat.le_trans h1 h)) (Nat.lt_irrefl _)
  | inr hge => exact hge

def best (F : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | j + 1 => match Nat.ble (F (j + 1)) (F (best F j)) with
    | true => best F j
    | false => j + 1

theorem best_le (F : Nat -> Nat) : forall j, best F j <= j
  | 0 => Nat.le_refl 0
  | j + 1 => by
    show (match Nat.ble (F (j + 1)) (F (best F j)) with | true => best F j | false => j + 1) <= j + 1
    cases Nat.ble (F (j + 1)) (F (best F j)) with
    | true => exact Nat.le_trans (best_le F j) (Nat.le_succ j)
    | false => exact Nat.le_refl _

theorem best_max (F : Nat -> Nat) : forall j i, i <= j -> F i <= F (best F j)
  | 0, i, h => by rw [Nat.le_antisymm h (Nat.zero_le i)]; exact Nat.le_refl _
  | j + 1, i, h => by
    show F i <= F (match Nat.ble (F (j + 1)) (F (best F j)) with | true => best F j | false => j + 1)
    cases e : Nat.ble (F (j + 1)) (F (best F j)) with
    | true =>
      cases Nat.lt_or_ge i (j + 1) with
      | inl hl => exact best_max F j i (Nat.le_of_lt_succ hl)
      | inr hg =>
        rw [Nat.le_antisymm h hg]
        exact Found.Owf48.ble_t _ _ e
    | false =>
      cases Nat.lt_or_ge i (j + 1) with
      | inl hl =>
        exact Nat.le_trans (best_max F j i (Nat.le_of_lt_succ hl)) (Nat.le_of_lt (Found.Owf48.ble_f _ _ e))
      | inr hg => rw [Nat.le_antisymm h hg]; exact Nat.le_refl _

theorem count_pos (g : List Bool -> Bool) : forall A : List (List Bool), 1 <= count g A ->
    Exists fun v => InL v A /\ g v = true
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | q :: qs, h => by
    cases e : g q with
    | true => exact Exists.intro q (And.intro (Or.inl rfl) e)
    | false =>
      have h' : 1 <= count g qs := by
        have : count g (q :: qs) = count g qs + 0 := by
          show count g qs + (match g q with | true => 1 | false => 0) = count g qs + 0
          rw [e]
        rw [this] at h
        exact h
      have ⟨v, hv, hg⟩ := count_pos g qs h'
      exact Exists.intro v (And.intro (Or.inr hv) hg)

section
variable (f : List Bool -> List Bool) (n : Nat)

theorem fib_le (x : List Bool) : Found.Owf360.fib f n x <= pow2 n := Found.Owf105.count_le_all _ n

theorem lay_ge (x : List Bool) (h : pow2 13 <= Found.Owf360.fib f n x) : 13 <= Found.Owf360.lay f n x := by
  have h1 : Found.Owf360.fib f n x <= pow2 (Found.Owf360.lay f n x) :=
    Found.Owf360.lgS_up _ n 0 (Nat.le_trans (fib_le f n x) (Nat.le_of_eq (congrArg pow2 (Nat.zero_add n).symm)))
  exact pow2_le_inv _ _ (Nat.le_trans h h1)

def jb : Nat := best (fun j => count (fun x => ql f n j (f x)) (allBits n)) n

theorem jb_big (hfib : forall x, x.length = n -> pow2 13 <= Found.Owf360.fib f n x) :
    pow2 n <= (n + 1) * count (fun x => ql f n (jb f n) (f x)) (allBits n) := by
  have ⟨r, hr, hc⟩ := Found.Owf360.reg_layer f n
  cases r with
  | zero =>
    have hpos : 1 <= count (fun x => Nat.beq (Found.Owf360.lay f n x) 0) (allBits n) := by
      cases e : count (fun x => Nat.beq (Found.Owf360.lay f n x) 0) (allBits n) with
      | zero =>
        rw [e, Nat.mul_zero] at hc
        exact absurd (Nat.le_trans (Found.Owf1.pow2_pos n) hc) (Nat.not_succ_le_zero 0)
      | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
    have ⟨v, hv, hg⟩ := count_pos _ _ hpos
    have h13 := lay_ge f n v (hfib v (allBits_len n v hv))
    rw [Found.Owf71.beq_true _ _ hg] at h13
    exact absurd h13 (Nat.not_succ_le_zero 12)
  | succ j =>
    have e : count (fun x => Nat.beq (Found.Owf360.lay f n x) (j + 1)) (allBits n) =
        count (fun x => ql f n j (f x)) (allBits n) := Found.Owf3.count_ext _ _ (fun _ => rfl) _
    rw [e] at hc
    exact Nat.le_trans hc (Nat.mul_le_mul_left _
      (best_max (fun j => count (fun x => ql f n j (f x)) (allBits n)) n j (Nat.le_trans (Nat.le_succ j) hr)))

theorem jb_ge (hfib : forall x, x.length = n -> pow2 13 <= Found.Owf360.fib f n x) : 12 <= jb f n := by
  have hc := jb_big f n hfib
  have hpos : 1 <= count (fun x => ql f n (jb f n) (f x)) (allBits n) := by
    cases e : count (fun x => ql f n (jb f n) (f x)) (allBits n) with
    | zero =>
      rw [e, Nat.mul_zero] at hc
      exact absurd (Nat.le_trans (Found.Owf1.pow2_pos n) hc) (Nat.not_succ_le_zero 0)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  have ⟨v, hv, hg⟩ := count_pos _ _ hpos
  have h13 := lay_ge f n v (hfib v (allBits_len n v hv))
  rw [Found.Owf364.lay_of f n _ v hg] at h13
  exact Nat.le_of_succ_le_succ h13

end

end Found.Owf431

#print axioms Found.Owf431.pow2_lt
#print axioms Found.Owf431.pow2_le_inv
#print axioms Found.Owf431.best_le
#print axioms Found.Owf431.best_max
#print axioms Found.Owf431.count_pos
#print axioms Found.Owf431.fib_le
#print axioms Found.Owf431.lay_ge
#print axioms Found.Owf431.jb_big
#print axioms Found.Owf431.jb_ge
