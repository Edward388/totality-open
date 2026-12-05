/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 23. found/Owf23 -- the second-moment count (Chebyshev in counting form) for
  pairwise independent indicator families.

  Seeds A, selections Ts (M of them), indicators Z t s.  If each Z t is true on a c/q share of
  the seeds, each pair Z t, Z t' (t != t') on a (c/q)^2 share, every t occurs at most once in Ts,
  c <= q, and q + 2d <= 2c, then the seeds on which at most half of the indicators are true
  (bad seeds) number at most N q^2 / (4 M d^2):

    * id_sq, sq_gap, amgm: a^2 + b^2 >= 2ab (+ k^2 if a + k <= b);
    * sq_expand: (sum f)^2 is the double sum;
    * row_ar, row: the row bound sum_t' q^2 sum_s Z_t Z_t' + N c^2 <= N c q + M N c^2;
    * second, first: second and first moments;
    * cheb: 4 #bad M d^2 <= N q^2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf22

namespace Found.Owf23

open Found.Pnp8 (InL)
open Found.Owf1 (beqL count)
open Found.Owf2 (bv beqL_eq)
open Found.Owf3 (add_mul' add_cancel_le)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr mul_comm' mul_assoc' mul_cancel_le exists_add)
open Found.Owf12 (swap4)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (sumL_const_eq)

theorem ac4 (x y w : Nat) : x + ((x + y) + (y + w)) = (x + y) + (x + y) + w := by
  rw [Nat.add_assoc (x + y) (x + y) w, Nat.add_assoc x y ((x + y) + w), Nat.add_left_comm y (x + y) w]

theorem id_sq (a K : Nat) : a * a + (a + K) * (a + K) = a * (a + K) + a * (a + K) + K * K := by
  rw [add_mul' a K (a + K), Nat.mul_add K a K, Nat.mul_add a a K, mul_comm' K a]
  exact ac4 (a * a) (a * K) (K * K)

theorem sq_gap (a b k : Nat) (h : a + k <= b) : a * b + a * b + k * k <= a * a + b * b := by
  cases exists_add a b (Nat.le_trans (Nat.le_add_right a k) h) with
  | intro K hK =>
    rw [← hK, id_sq a K]
    refine Nat.add_le_add_left (Nat.mul_le_mul ?_ ?_) _
    · rw [← hK] at h; exact add_cancel_le a k K h
    · rw [← hK] at h; exact add_cancel_le a k K h

theorem amgm (a b : Nat) : a * b + a * b <= a * a + b * b := by
  cases Nat.le_total a b with
  | inl h =>
    have t := sq_gap a b 0 (by rw [Nat.add_zero]; exact h)
    rw [Nat.mul_zero, Nat.add_zero] at t
    exact t
  | inr h =>
    have t := sq_gap b a 0 (by rw [Nat.add_zero]; exact h)
    rw [Nat.mul_zero, Nat.add_zero, mul_comm' b a, Nat.add_comm (b * b)] at t
    exact t

theorem bv_sq (b : Bool) : bv b * bv b = bv b := by
  cases b with
  | false => rfl
  | true => rfl

theorem sq_expand (f : List Bool -> Nat) (Ts : List (List Bool)) :
    sumL f Ts * sumL f Ts = sumL (fun t => sumL (fun t' => f t * f t') Ts) Ts := by
  rw [← sumL_mulR f (sumL f Ts) Ts]
  exact sumL_congr _ _ (fun t => (Found.Owf13.count_blocks.sumL_mulL (f t) f Ts).symm) Ts

theorem row_ar (k j X Y M : Nat) (hk : k <= 1) (hY : Y <= X) (hM : j + k = M) : k * X + j * Y + Y <= X + M * Y := by
  cases k with
  | zero =>
    rw [← hM, Nat.add_zero, Nat.zero_mul, Nat.zero_add, Nat.add_comm X]
    exact Nat.add_le_add_left hY _
  | succ k =>
    cases k with
    | zero =>
      rw [← hM]
      show 1 * X + j * Y + Y <= X + (j + 1) * Y
      rw [Nat.one_mul, Nat.succ_mul, Nat.add_assoc]
      exact Nat.le_refl _
    | succ k => exact absurd (Nat.le_of_succ_le_succ hk) (Nat.not_succ_le_zero k)

section
variable (A Ts : List (List Bool)) (Z : List Bool -> List Bool -> Bool) (c q : Nat)

/-- The row bound for one selection t. -/
theorem row (hq : c <= q)
    (H1 : forall t, InL t Ts -> sumL (fun s => bv (Z t s)) A * q = count (fun _ => true) A * c)
    (H2 : forall t, InL t Ts -> forall t', InL t' Ts -> beqL t' t = false ->
      sumL (fun s => bv (Z t s) * bv (Z t' s)) A * (q * q) = count (fun _ => true) A * (c * c))
    (H3 : forall t, count (fun t' => beqL t' t) Ts <= 1)
    (t : List Bool) (ht : InL t Ts) :
    sumL (fun t' => sumL (fun s => bv (Z t s) * bv (Z t' s)) A * (q * q)) Ts + count (fun _ => true) A * (c * c) <=
      count (fun _ => true) A * c * q + count (fun _ => true) Ts * (count (fun _ => true) A * (c * c)) := by
  let N := count (fun _ => true) A
  have hF : forall t', InL t' Ts -> sumL (fun s => bv (Z t s) * bv (Z t' s)) A * (q * q) <=
      bv (beqL t' t) * (N * c * q) + bv (!(beqL t' t)) * (N * (c * c)) := by
    intro t' ht'
    cases eb : beqL t' t with
    | true =>
      have e := beqL_eq t' t eb
      rw [e]
      show _ <= 1 * (N * c * q) + 0 * (N * (c * c))
      rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero, sumL_congr _ _ (fun s => bv_sq (Z t s)), ← mul_assoc', H1 t ht]
      exact Nat.le_refl _
    | false =>
      show _ <= 0 * (N * c * q) + 1 * (N * (c * c))
      rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      exact Nat.le_of_eq (H2 t ht t' ht' eb)
  refine Nat.le_trans (Nat.add_le_add_right (sumL_mono _ _ Ts hF) _) ?_
  rw [sumL_add, sumL_mulR (fun t' => bv (beqL t' t)), sumL_mulR (fun t' => bv (!(beqL t' t))), sumL_bv, sumL_bv]
  have hY : N * (c * c) <= N * c * q := by
    rw [mul_assoc']
    exact Nat.mul_le_mul_left N (Nat.mul_le_mul_left c hq)
  exact row_ar _ _ _ _ _ (H3 t) hY (Found.Owf16.count_not (fun t' => beqL t' t) Ts)

/-- Second moment: q^2 sum_s S(s)^2 is the double sum of pair counts. -/
theorem second :
    sumL (fun s => sumL (fun t => bv (Z t s)) Ts * sumL (fun t => bv (Z t s)) Ts) A * (q * q) =
      sumL (fun t => sumL (fun t' => sumL (fun s => bv (Z t s) * bv (Z t' s)) A * (q * q)) Ts) Ts := by
  rw [sumL_congr _ _ (fun s => sq_expand (fun t => bv (Z t s)) Ts) A,
    sumL_swap (fun s t => sumL (fun t' => bv (Z t s) * bv (Z t' s)) Ts) Ts A,
    sumL_congr _ _ (fun t => sumL_swap (fun s t' => bv (Z t s) * bv (Z t' s)) Ts A) Ts,
    ← sumL_mulR]
  exact sumL_congr _ _ (fun t => (sumL_mulR _ (q * q) Ts).symm) Ts

/-- First moment. -/
theorem first (H1 : forall t, InL t Ts -> sumL (fun s => bv (Z t s)) A * q = count (fun _ => true) A * c) :
    sumL (fun s => sumL (fun t => bv (Z t s)) Ts) A * q = count (fun _ => true) Ts * (count (fun _ => true) A * c) := by
  rw [sumL_swap (fun s t => bv (Z t s)) Ts A, ← sumL_mulR, sumL_congr_mem _ _ Ts H1, sumL_const_eq]

end

theorem le_half {x y : Nat} (h : x + x <= y + y) : x <= y := by
  cases Nat.lt_or_ge y x with
  | inr h' => exact h'
  | inl h' => exact absurd h (Nat.not_le_of_lt (Nat.add_lt_add h' h'))

/-- A bad seed is far from the mean. -/
theorem bad_gap (S M c q d : Nat) (hS : S + S <= M) (hd : q + (d + d) <= c + c) :
    S * q + M * d <= M * c := by
  refine le_half ?_
  have e1 : S * q + M * d + (S * q + M * d) = (S + S) * q + (M * d + M * d) := by
    rw [add_mul', Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (M * d) (S * q) (M * d)]
  rw [e1, ← Nat.mul_add M c c]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right q hS) _) ?_
  rw [← Nat.mul_add M d d, ← Nat.mul_add M q (d + d)]
  exact Nat.mul_le_mul_left M hd


theorem add_swap4 (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c d, ← Nat.add_assoc]

theorem add4 (a b : Nat) : (a + b) + (a + b) + ((a + b) + (a + b)) = (a + a + (a + a)) + (b + b + (b + b)) := by
  rw [add_swap4 a b a b, add_swap4 (a + a) (b + b) (a + a) (b + b)]

/-- From D + Y <= X with Y = N c^2, X = N c q: four D are at most N q^2. -/
theorem four_ar (D N c q : Nat) (key : D + N * (c * c) <= N * c * q) : D + D + (D + D) <= N * (q * q) := by
  have h1 := Nat.mul_le_mul_left N (amgm q (c + c))
  have eX : N * (q * (c + c)) = N * c * q + N * c * q := by
    rw [Nat.mul_add q c c, Nat.mul_add N, mul_comm' q c, ← mul_assoc']
  have eY : N * ((c + c) * (c + c)) = N * (c * c) + N * (c * c) + (N * (c * c) + N * (c * c)) := by
    rw [Nat.mul_add (c + c) c c, add_mul' c c c, Nat.mul_add N, Nat.mul_add N]
  rw [Nat.mul_add N, Nat.mul_add N, eX, eY] at h1
  have h2 : (D + N * (c * c)) + (D + N * (c * c)) + ((D + N * (c * c)) + (D + N * (c * c))) <=
      (N * c * q + N * c * q) + (N * c * q + N * c * q) :=
    Nat.add_le_add (Nat.add_le_add key key) (Nat.add_le_add key key)
  rw [add4] at h2
  have h3 := Nat.le_trans h2 h1
  rw [Nat.add_comm (N * (q * q)), Nat.add_comm (D + D + (D + D))] at h3
  exact add_cancel_le _ _ _ h3

/-- Chebyshev in counting form. -/
theorem cheb (A Ts : List (List Bool)) (Z : List Bool -> List Bool -> Bool) (c q d : Nat) (hq : c <= q)
    (hd : q + (d + d) <= c + c)
    (H1 : forall t, InL t Ts -> sumL (fun s => bv (Z t s)) A * q = count (fun _ => true) A * c)
    (H2 : forall t, InL t Ts -> forall t', InL t' Ts -> beqL t' t = false ->
      sumL (fun s => bv (Z t s) * bv (Z t' s)) A * (q * q) = count (fun _ => true) A * (c * c))
    (H3 : forall t, count (fun t' => beqL t' t) Ts <= 1) :
    let M := count (fun _ => true) Ts
    let D := count (fun s => Nat.ble (sumL (fun t => bv (Z t s)) Ts + sumL (fun t => bv (Z t s)) Ts) M) A * (M * (d * d))
    D + D + (D + D) <= count (fun _ => true) A * (q * q) := by
  intro M D
  let N := count (fun _ => true) A
  let Y := N * (c * c)
  let X := N * c * q
  let W := M * (M * Y)
  let S : List Bool -> Nat := fun s => sumL (fun t => bv (Z t s)) Ts
  let bad : List Bool -> Bool := fun s => Nat.ble (S s + S s) M
  let K2 := (M * d) * (M * d)
  let TT := sumL (fun t => sumL (fun t' => sumL (fun s => bv (Z t s) * bv (Z t' s)) A * (q * q)) Ts) Ts
  -- per seed
  have hs : forall s, (S s * q) * (M * c) + (S s * q) * (M * c) + bv (bad s) * K2 <=
      (S s * q) * (S s * q) + (M * c) * (M * c) := by
    intro s
    cases eb : bad s with
    | true =>
      have hS : S s + S s <= M := Nat.le_of_ble_eq_true eb
      show _ + 1 * K2 <= _
      rw [Nat.one_mul]
      exact sq_gap _ _ _ (bad_gap (S s) M c q d hS hd)
    | false =>
      show _ + 0 * K2 <= _
      rw [Nat.zero_mul, Nat.add_zero]
      exact amgm _ _
  have hsum := sumL_mono _ _ A (fun s _ => hs s)
  rw [sumL_add, sumL_add, sumL_add, sumL_mulR (fun s => bv (bad s)) K2, sumL_bv,
    sumL_mulR (fun s => S s * q) (M * c), sumL_mulR S q, first A Ts Z c q H1,
    sumL_const_eq] at hsum
  have eW : M * (N * c) * (M * c) = W := by
    show M * (N * c) * (M * c) = M * (M * (N * (c * c)))
    rw [mul_assoc', swap4 N c M c, mul_comm' N M, mul_assoc']
  have eW2 : N * (M * c * (M * c)) = W := by
    show N * (M * c * (M * c)) = M * (M * (N * (c * c)))
    rw [swap4 M c M c, mul_comm' N, mul_assoc', mul_assoc', mul_comm' (c * c) N]
  have eT : sumL (fun s => S s * q * (S s * q)) A = TT := by
    refine Eq.trans ?_ (second A Ts Z q)
    rw [← sumL_mulR]
    exact sumL_congr _ _ (fun s => swap4 (S s) q (S s) q) A
  rw [eW, eW2, eT] at hsum
  -- rows
  have hrow := sumL_mono _ _ Ts (fun t ht => row A Ts Z c q hq H1 H2 H3 t ht)
  rw [sumL_add, sumL_const_eq, sumL_const_eq] at hrow
  -- hsum : W + W + count bad A * K2 <= TT + W ; hrow : TT + M * Y <= M * (X + M * Y)
  have hc : W + W + (count bad A * K2 + M * Y) <= W + W + M * X := by
    have t1 : W + W + count bad A * K2 + M * Y <= TT + W + M * Y := Nat.add_le_add_right hsum _
    have t2 : TT + W + M * Y <= M * X + W + W := by
      rw [Nat.add_right_comm TT W (M * Y)]
      refine Nat.add_le_add_right (Nat.le_trans hrow (Nat.le_of_eq ?_)) W
      show M * (X + M * Y) = M * X + M * (M * Y)
      rw [Nat.mul_add]
    rw [← Nat.add_assoc]
    refine Nat.le_trans t1 (Nat.le_trans t2 (Nat.le_of_eq ?_))
    rw [Nat.add_assoc, Nat.add_comm (M * X)]
  have hc2 := add_cancel_le _ _ _ hc
  have eK : count bad A * K2 = M * D := by
    show count bad A * (M * d * (M * d)) = M * (count bad A * (M * (d * d)))
    rw [swap4 M d M d, mul_assoc' M M (d * d), ← mul_assoc', mul_comm' (count bad A) M, mul_assoc']
  rw [eK, ← Nat.mul_add] at hc2
  have key : D + Y <= X := by
    cases Nat.lt_or_ge 0 M with
    | inl hp => exact mul_cancel_le _ _ _ hp hc2
    | inr h =>
      have h0 : M = 0 := Nat.le_antisymm h (Nat.zero_le _)
      show count bad A * (M * (d * d)) + N * (c * c) <= N * c * q
      rw [h0, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, mul_assoc']
      exact Nat.mul_le_mul_left N (Nat.mul_le_mul_left c hq)
  exact four_ar D N c q key

end Found.Owf23

#print axioms Found.Owf23.ac4
#print axioms Found.Owf23.id_sq
#print axioms Found.Owf23.sq_gap
#print axioms Found.Owf23.amgm
#print axioms Found.Owf23.bv_sq
#print axioms Found.Owf23.sq_expand
#print axioms Found.Owf23.row_ar
#print axioms Found.Owf23.row
#print axioms Found.Owf23.second
#print axioms Found.Owf23.first
#print axioms Found.Owf23.le_half
#print axioms Found.Owf23.bad_gap
#print axioms Found.Owf23.add_swap4
#print axioms Found.Owf23.add4
#print axioms Found.Owf23.four_ar
#print axioms Found.Owf23.cheb
