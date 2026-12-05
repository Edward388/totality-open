/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 105. found/Pnp105 -- integers as pairs and floor division (proof complexity
  ladder, step 2: cutting planes; tools for the monotone interpolant of Pudlak 1997).

  The interpolant of a cutting planes refutation computes an integer per line. An integer is
  a pair (a, b) of natural numbers standing for a - b; (a, b) <= (a', b') when a + b' <= a' + b.
  Floor division by c' + 1 of (a, b) is (divN (a + c' b) (c' + 1), b). divN is defined by
  structural recursion. Proved:
    * divN_spec: (c' + 1) * divN x (c' + 1) <= x < (c' + 1) * (divN x (c' + 1) + 1);
    * divN_mono: x <= y -> divN x c <= divN y c;
    * quot_unique, divN_shift: the quotient is unique, and shifts by multiples of c;
    * zle_refl, zle_trans: the order;
    * zdiv_low, zdiv_high: (c' + 1) * floor(v / (c' + 1)) <= v < (c' + 1) * (floor + 1), on pairs;
    * zdiv_mono: floor division is monotone.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp104

namespace Found.Pnp105

open Found.Pnp98 (mul_add' add_mul' mul_le_r)
open Found.Pnp99 (add_cancel_r' mul_le_l' mul_assoc')
open Found.Pnp101 (add_cancel_l')

/-- Floor division of x by c (c >= 1), by structural recursion on x. -/
def divN : Nat -> Nat -> Nat
  | 0, _ => 0
  | x + 1, c => Found.Pnp65.selN (Nat.ble (c * (divN x c + 1)) (x + 1)) (divN x c + 1) (divN x c)

theorem lt_add_succ (n c' : Nat) : n < n + (c' + 1) := Nat.lt_succ_of_le (Nat.le_add_right n c')

theorem divN_spec (c' : Nat) : forall x, (c' + 1) * divN x (c' + 1) <= x /\ x < (c' + 1) * (divN x (c' + 1) + 1)
  | 0 => And.intro (Nat.le_refl 0) (by
      show 0 < (c' + 1) * (0 + 1)
      rw [Nat.zero_add, Nat.mul_one]; exact Nat.succ_pos c')
  | x + 1 => by
    have ih := divN_spec c' x
    show (c' + 1) * Found.Pnp65.selN (Nat.ble ((c' + 1) * (divN x (c' + 1) + 1)) (x + 1)) (divN x (c' + 1) + 1) (divN x (c' + 1)) <= x + 1 /\
      x + 1 < (c' + 1) * (Found.Pnp65.selN (Nat.ble ((c' + 1) * (divN x (c' + 1) + 1)) (x + 1)) (divN x (c' + 1) + 1) (divN x (c' + 1)) + 1)
    cases e : Nat.ble ((c' + 1) * (divN x (c' + 1) + 1)) (x + 1) with
    | true =>
      have l := Nat.le_of_ble_eq_true e
      refine And.intro l ?_
      show x + 1 < (c' + 1) * (divN x (c' + 1) + 1 + 1)
      rw [mul_add' (c' + 1) (divN x (c' + 1) + 1) 1, Nat.mul_one]
      exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ih.2) (lt_add_succ _ c')
    | false =>
      refine And.intro (Nat.le_trans ih.1 (Nat.le_succ x)) ?_
      show x + 1 < (c' + 1) * (divN x (c' + 1) + 1)
      cases Nat.lt_or_ge (x + 1) ((c' + 1) * (divN x (c' + 1) + 1)) with
      | inl l => exact l
      | inr r => rw [Nat.ble_eq_true_of_le r] at e; exact Bool.noConfusion e

/-- Uniqueness of the quotient. -/
theorem quot_unique (c q q' y : Nat) (h1 : c * q <= y) (h2 : y < c * (q + 1)) (h1' : c * q' <= y) (h2' : y < c * (q' + 1)) :
    q = q' := by
  cases Nat.lt_or_ge q q' with
  | inl l => exact absurd (Nat.lt_of_lt_of_le h2 (Nat.le_trans (mul_le_l' l c) h1')) (Nat.lt_irrefl y)
  | inr r =>
    cases Nat.lt_or_ge q' q with
    | inl l => exact absurd (Nat.lt_of_lt_of_le h2' (Nat.le_trans (mul_le_l' l c) h1)) (Nat.lt_irrefl y)
    | inr r' => exact Nat.le_antisymm r' r

theorem divN_shift (c' x t : Nat) : divN (x + (c' + 1) * t) (c' + 1) = divN x (c' + 1) + t := by
  have s1 := divN_spec c' x
  have s2 := divN_spec c' (x + (c' + 1) * t)
  refine quot_unique (c' + 1) _ _ (x + (c' + 1) * t) s2.1 s2.2 ?_ ?_
  · rw [mul_add']; exact Nat.add_le_add_right s1.1 _
  · rw [Nat.add_right_comm, mul_add']; exact Nat.add_lt_add_right s1.2 _

theorem divN_mono (c' x y : Nat) (h : x <= y) : divN x (c' + 1) <= divN y (c' + 1) := by
  cases Nat.lt_or_ge (divN y (c' + 1)) (divN x (c' + 1)) with
  | inr r => exact r
  | inl l =>
    have a := (divN_spec c' x).1
    have b := (divN_spec c' y).2
    exact absurd (Nat.lt_of_lt_of_le b (Nat.le_trans (mul_le_l' l (c' + 1)) (Nat.le_trans a h))) (Nat.lt_irrefl y)

/-- Integers as pairs: (a, b) stands for a - b. -/
def zle (v w : Nat × Nat) : Prop := v.1 + w.2 <= w.1 + v.2

/-- Floor division by c' + 1. -/
def zdiv (c' : Nat) (v : Nat × Nat) : Nat × Nat := (divN (v.1 + c' * v.2) (c' + 1), v.2)

theorem zle_refl (v : Nat × Nat) : zle v v := Nat.le_refl _

theorem zle_trans (u v w : Nat × Nat) (h1 : zle u v) (h2 : zle v w) : zle u w := by
  have s := Nat.add_le_add h1 h2
  have e1 : (u.1 + v.2) + (v.1 + w.2) = (u.1 + w.2) + (v.2 + v.1) := by
    rw [Nat.add_comm v.1 w.2, Found.Pnp93.add4]
  have e2 : (v.1 + u.2) + (w.1 + v.2) = (w.1 + u.2) + (v.2 + v.1) := by
    rw [Nat.add_comm v.1 u.2, Found.Pnp93.add4, Nat.add_comm u.2 w.1, Nat.add_comm v.2 v.1, Nat.add_comm v.1 v.2]
  rw [e1, e2] at s
  exact add_cancel_r' _ s

theorem zdiv_low (c' : Nat) (v : Nat × Nat) :
    (c' + 1) * (zdiv c' v).1 + v.2 <= v.1 + (c' + 1) * v.2 := by
  have s := (divN_spec c' (v.1 + c' * v.2)).1
  have e : v.1 + (c' + 1) * v.2 = v.1 + c' * v.2 + v.2 := by rw [add_mul', Nat.one_mul, Nat.add_assoc]
  rw [e]
  exact Nat.add_le_add_right s _

theorem zdiv_high (c' : Nat) (v : Nat × Nat) :
    v.1 + (c' + 1) * v.2 < (c' + 1) * ((zdiv c' v).1 + 1) + v.2 := by
  have s := (divN_spec c' (v.1 + c' * v.2)).2
  have e : v.1 + (c' + 1) * v.2 = v.1 + c' * v.2 + v.2 := by rw [add_mul', Nat.one_mul, Nat.add_assoc]
  rw [e]
  exact Nat.add_lt_add_right s _

theorem zdiv_mono (c' : Nat) (v w : Nat × Nat) (h : zle v w) : zle (zdiv c' v) (zdiv c' w) := by
  show divN (v.1 + c' * v.2) (c' + 1) + w.2 <= divN (w.1 + c' * w.2) (c' + 1) + v.2
  rw [<- divN_shift c' (v.1 + c' * v.2) w.2, <- divN_shift c' (w.1 + c' * w.2) v.2]
  apply divN_mono
  -- v1 + c' v2 + (c'+1) w2 <= w1 + c' w2 + (c'+1) v2
  have e1 : v.1 + c' * v.2 + (c' + 1) * w.2 = (v.1 + w.2) + c' * (v.2 + w.2) := by
    rw [add_mul', Nat.one_mul, mul_add', Nat.add_comm (c' * w.2) w.2]
    exact Found.Pnp93.add4 _ _ _ _
  have e2 : w.1 + c' * w.2 + (c' + 1) * v.2 = (w.1 + v.2) + c' * (v.2 + w.2) := by
    rw [add_mul', Nat.one_mul, mul_add', Nat.add_comm (c' * v.2) v.2, Found.Pnp93.add4, Nat.add_comm (c' * w.2) (c' * v.2)]
  rw [e1, e2]
  exact Nat.add_le_add_right h _

end Found.Pnp105

#print axioms Found.Pnp105.lt_add_succ
#print axioms Found.Pnp105.divN_spec
#print axioms Found.Pnp105.quot_unique
#print axioms Found.Pnp105.divN_shift
#print axioms Found.Pnp105.divN_mono
#print axioms Found.Pnp105.zle_refl
#print axioms Found.Pnp105.zle_trans
#print axioms Found.Pnp105.zdiv_low
#print axioms Found.Pnp105.zdiv_high
#print axioms Found.Pnp105.zdiv_mono
