/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 84. found/Owf84 -- the first two moments of a block sum over t independent blocks
  (for the second-moment concentration of category counts):
      sum_w B(w) * 2^N = t * A1 * 2^(bl N t),
      sum_w B(w)^2 * 2^N * 2^N + t * A1^2 * 2^(bl N t) = (t * A2 * 2^N + t * t * A1^2) * 2^(bl N t),
  where B(w) = h(w_1) + ... + h(w_t), A1 = sum_u h u and A2 = sum_u (h u)^2 over the N-bit strings.

    * mom1, mom2: the two identities;
    * sq_gap: (b + D <= a) or (a + D <= b) gives D^2 + 2ab <= a^2 + b^2; amgm: 2ab <= a^2 + b^2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf83

namespace Found.Owf84

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR sumL_add)
open Found.Owf10 (sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (sumL_const_eq)
open Found.Owf21 (sumL_split)
open Found.Owf33 (sumL_mulL)
open Found.Owf37 (tk dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf83 (bl bsum)

theorem split_bsum (N : Nat) (h : List Bool -> Nat) (t : Nat) (F : Nat -> Nat -> Nat) :
    sumL (fun w => F (h (tk N w)) (bsum N h t (dp N w))) (allBits (bl N (t + 1))) =
      sumL (fun r => sumL (fun s => F (h r) (bsum N h t s)) (allBits (bl N t))) (allBits N) := by
  show sumL _ (allBits (N + bl N t)) = _
  rw [sumL_split (bl N t) N]
  refine sumL_congr_mem _ _ _ (fun r hr => sumL_congr _ _ (fun s => ?_) _)
  have hl := allBits_len N r hr
  show F (h (tk N (r ++ s))) (bsum N h t (dp N (r ++ s))) = F (h r) (bsum N h t s)
  rw [tk_app' N r s hl, dp_app' N r s hl]

theorem pow_bl (N : Nat) (t : Nat) : pow2 (bl N (t + 1)) = pow2 N * pow2 (bl N t) :=
  Found.Owf5.pow2_add N (bl N t)

theorem cnt_all (j : Nat) : Found.Owf1.count (fun _ => true) (allBits j) = pow2 j := Found.Owf8.len_allBits j

/-- The first moment. -/
theorem mom1 (N : Nat) (h : List Bool -> Nat) : forall t,
    sumL (bsum N h t) (allBits (bl N t)) * pow2 N = t * sumL h (allBits N) * pow2 (bl N t)
  | 0 => by
    have z : sumL (bsum N h 0) (allBits (bl N 0)) = 0 := rfl
    rw [z]
    generalize pow2 N = P
    generalize sumL h (allBits N) = A
    generalize pow2 (bl N 0) = H
    lib_nat
  | t + 1 => by
    have e := split_bsum N h t (fun a b => a + b)
    show sumL (fun w => h (tk N w) + bsum N h t (dp N w)) (allBits (bl N (t + 1))) * pow2 N = _
    rw [e]
    have e2 : forall r, sumL (fun s => h r + bsum N h t s) (allBits (bl N t)) =
        h r * pow2 (bl N t) + sumL (bsum N h t) (allBits (bl N t)) := by
      intro r
      rw [sumL_add, sumL_const_eq, cnt_all, Nat.mul_comm (pow2 (bl N t))]
    rw [sumL_congr _ _ e2, sumL_add, sumL_mulR, sumL_const_eq, cnt_all, pow_bl]
    have ih := mom1 N h t
    generalize sumL (bsum N h t) (allBits (bl N t)) = S at ih ⊢
    generalize sumL h (allBits N) = A at ih ⊢
    generalize pow2 N = P at ih ⊢
    generalize pow2 (bl N t) = H at ih ⊢
    have e3 : (A * H + P * S) * P = A * H * P + P * (S * P) := by lib_nat
    rw [e3, ih]
    lib_nat

/-- The second moment. -/
theorem mom2 (N : Nat) (h : List Bool -> Nat) : forall t,
    sumL (fun w => bsum N h t w * bsum N h t w) (allBits (bl N t)) * pow2 N * pow2 N +
        t * (sumL h (allBits N) * sumL h (allBits N)) * pow2 (bl N t) =
      (t * sumL (fun u => h u * h u) (allBits N) * pow2 N + t * t * (sumL h (allBits N) * sumL h (allBits N))) *
        pow2 (bl N t)
  | 0 => by
    have z : sumL (fun w => bsum N h 0 w * bsum N h 0 w) (allBits (bl N 0)) = 0 := rfl
    rw [z]
    generalize pow2 N = P
    generalize sumL h (allBits N) = A
    generalize sumL (fun u => h u * h u) (allBits N) = A2
    generalize pow2 (bl N 0) = H
    lib_nat
  | t + 1 => by
    have e := split_bsum N h t (fun a b => (a + b) * (a + b))
    show sumL (fun w => (h (tk N w) + bsum N h t (dp N w)) * (h (tk N w) + bsum N h t (dp N w)))
        (allBits (bl N (t + 1))) * pow2 N * pow2 N + _ = _
    rw [e]
    have e2 : forall r, sumL (fun s => (h r + bsum N h t s) * (h r + bsum N h t s)) (allBits (bl N t)) =
        h r * h r * pow2 (bl N t) + (h r + h r) * sumL (bsum N h t) (allBits (bl N t)) +
          sumL (fun s => bsum N h t s * bsum N h t s) (allBits (bl N t)) := by
      intro r
      have e4 : forall s, (h r + bsum N h t s) * (h r + bsum N h t s) =
          h r * h r + ((h r + h r) * bsum N h t s + bsum N h t s * bsum N h t s) := by
        intro s
        generalize h r = a
        generalize bsum N h t s = b
        lib_nat
      rw [sumL_congr _ _ e4, sumL_add, sumL_add, sumL_mulL (bsum N h t) (h r + h r), sumL_const_eq (h r * h r),
        cnt_all, Nat.mul_comm (pow2 (bl N t)), Nat.add_assoc]
    rw [sumL_congr _ _ e2, sumL_add, sumL_add, sumL_mulR (fun r => h r * h r) (pow2 (bl N t)),
      sumL_mulR (fun r => h r + h r), sumL_add,
      sumL_const_eq, cnt_all, pow_bl]
    have ih := mom2 N h t
    have i1 := mom1 N h t
    generalize sumL (bsum N h t) (allBits (bl N t)) = S at ih i1 ⊢
    generalize sumL (fun s => bsum N h t s * bsum N h t s) (allBits (bl N t)) = Q at ih i1 ⊢
    generalize sumL h (allBits N) = A at ih i1 ⊢
    generalize sumL (fun u => h u * h u) (allBits N) = A2 at ih i1 ⊢
    generalize pow2 N = P at ih i1 ⊢
    generalize pow2 (bl N t) = H at ih i1 ⊢
    apply Found.Owf58.add_rcancel _ _ (P * (t * (A * A) * H))
    have e5 : (A2 * H + (A + A) * S + P * Q) * P * P + (t + 1) * (A * A) * (P * H) + P * (t * (A * A) * H) =
        A2 * H * P * P + (A + A) * P * (S * P) + P * (Q * P * P + t * (A * A) * H) + (t + 1) * (A * A) * (P * H) := by
      lib_nat
    rw [e5, ih, i1]
    lib_nat

theorem sq_gap (a b D : Nat) (h : b + D <= a \/ a + D <= b) : D * D + (a * b + a * b) <= a * a + b * b := by
  cases h with
  | inl h1 =>
    have ⟨e, he⟩ := Found.Owf10.exists_add _ _ h1
    subst he
    have q : (b + D + e) * (b + D + e) + b * b = D * D + ((b + D + e) * b + (b + D + e) * b) + (e * e + (D * e + D * e)) := by
      lib_nat
    rw [q]
    exact Nat.le_add_right _ _
  | inr h2 =>
    have ⟨e, he⟩ := Found.Owf10.exists_add _ _ h2
    subst he
    have q : a * a + (a + D + e) * (a + D + e) = D * D + (a * (a + D + e) + a * (a + D + e)) + (e * e + (D * e + D * e)) := by
      lib_nat
    rw [q]
    exact Nat.le_add_right _ _

theorem amgm (a b : Nat) : a * b + a * b <= a * a + b * b := by
  cases Nat.lt_or_ge a b with
  | inl hl =>
    have h := sq_gap a b 0 (Or.inr (Nat.le_of_lt hl))
    rw [Nat.zero_mul, Nat.zero_add] at h
    exact h
  | inr hg =>
    have h := sq_gap a b 0 (Or.inl hg)
    rw [Nat.zero_mul, Nat.zero_add] at h
    exact h

end Found.Owf84

#print axioms Found.Owf84.split_bsum
#print axioms Found.Owf84.pow_bl
#print axioms Found.Owf84.cnt_all
#print axioms Found.Owf84.mom1
#print axioms Found.Owf84.mom2
#print axioms Found.Owf84.sq_gap
#print axioms Found.Owf84.amgm
