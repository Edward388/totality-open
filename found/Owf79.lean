/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 79. found/Owf79 -- the inversion bound for the known-layer seeded function
  F(s, x) = s ++ f x ++ rT (kv x) x s (seeds of length N = (n+1) n, kv x = clog(pc x) + 1), with no
  regularity assumption on f:
      R^2 * 2^(n+1) <= 6 * U* * (2^n * 2^N),
  where R counts the pairs (s, x) accepted by a test ok(s, f x, rT (kv x) x s), and
  U* = sum_{j <= n} sum_s sum_x #{v in {0,1}^(n+1) : ok(s, f x, take (j+1) v)} is the success of
  the f-inverters that guess the layer index j and draw a uniform hash value.

    * pc_pos, take_self, take_count, sumN_ge, sumN_congr, sumN_mulR, sumN_mulL, lay_rw: tools;
    * lay_zero: the layer c = 0 is empty;
    * per_layer: the bound on one layer c >= 1 (layer_invT with r = (n - clog c) n);
    * var_inv: the bound summed over all layers (aggN).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf78

namespace Found.Owf79

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL count_split)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT sumL_const_eq)
open Found.Owf33 (sumL_mulL)
open Found.Owf55 (filt sumL_filt)
open Found.Owf68 (InL_filt_p)
open Found.Owf71 (pc Lay len_Lay flat_Lay reg_Lay beq_true)
open Found.Owf72 (sumN sumN_swap layer_sum pc_le beq_gt)
open Found.Owf73 (clog clog_up clog_dn)
open Found.Owf77 (clog_le take_app kv)
open Found.Owf78 (layer_invT aggN)

theorem pc_pos (f : List Bool -> List Bool) (n : Nat) (x : List Bool) (hx : x.length = n) : 1 <= pc f n x := by
  have h1 := Found.Owf2.count_one n x hx
  have h2 : count (fun y => beqL y x) (allBits n) <= pc f n x := by
    show count (fun y => beqL y x) (allBits n) <= count (fun y => beqL (f y) (f x)) (allBits n)
    rw [← sumL_bv, ← sumL_bv]
    refine sumL_mono _ _ _ (fun y _ => ?_)
    cases e : beqL y x with
    | false => exact Nat.zero_le _
    | true =>
      rw [Found.Owf2.beqL_eq y x e, Found.Owf2.beqL_refl]
      exact Nat.le_refl _
  rw [h1] at h2
  exact h2

theorem take_self : forall r : List Bool, List.take r.length r = r
  | [] => rfl
  | b :: r => congrArg (List.cons b) (take_self r)

theorem take_count (j d : Nat) (g : List Bool -> Bool) :
    count (fun v => g (List.take j v)) (allBits (j + d)) = count g (allBits j) * pow2 d := by
  rw [count_split d j]
  have e : forall r, InL r (allBits j) -> count (fun s => g (List.take j (r ++ s))) (allBits d) = bv (g r) * pow2 d := by
    intro r hr
    have hl := allBits_len j r hr
    rw [Found.Owf3.count_ext_len d _ (fun _ => g r) (fun s _ => by
      rw [take_app j r s (Nat.le_of_eq hl.symm), ← hl, take_self])]
    exact Found.Owf6.count_const _ d
  rw [sumL_congr_mem _ _ _ e, sumL_mulR, sumL_bv]

theorem sumN_ge (F : Nat -> Nat) (j : Nat) : forall M, j <= M -> F j <= sumN F M
  | 0, h => by cases h; exact Nat.le_refl _
  | M + 1, h => by
    show F j <= sumN F M + F (M + 1)
    cases Nat.lt_or_ge M j with
    | inl hl =>
      have hj : j = M + 1 := Nat.le_antisymm h hl
      rw [hj]
      exact Nat.le_add_left _ _
    | inr hg => exact Nat.le_trans (sumN_ge F j M hg) (Nat.le_add_right _ _)

theorem sumN_congr (F G : Nat -> Nat) : forall M, (forall c, c <= M -> F c = G c) -> sumN F M = sumN G M
  | 0, h => h 0 (Nat.le_refl 0)
  | M + 1, h => by
    show sumN F M + F (M + 1) = sumN G M + G (M + 1)
    rw [sumN_congr F G M (fun c hc => h c (Nat.le_trans hc (Nat.le_succ M))), h (M + 1) (Nat.le_refl _)]

theorem sumN_mono (F G : Nat -> Nat) : forall M, (forall c, c <= M -> F c <= G c) -> sumN F M <= sumN G M
  | 0, h => h 0 (Nat.le_refl 0)
  | M + 1, h => Nat.add_le_add (sumN_mono F G M (fun c hc => h c (Nat.le_trans hc (Nat.le_succ M))))
      (h (M + 1) (Nat.le_refl _))

theorem sumN_mulR (F : Nat -> Nat) (P : Nat) : forall M, sumN (fun c => F c * P) M = sumN F M * P
  | 0 => rfl
  | M + 1 => by
    show sumN (fun c => F c * P) M + F (M + 1) * P = (sumN F M + F (M + 1)) * P
    rw [sumN_mulR F P M, Found.Owf3.add_mul']

theorem sumN_mulL (F : Nat -> Nat) (P : Nat) (M : Nat) : sumN (fun c => P * F c) M = P * sumN F M := by
  rw [sumN_congr (fun c => P * F c) (fun c => F c * P) M (fun c _ => Nat.mul_comm _ _), sumN_mulR, Nat.mul_comm]

theorem lay_pc (f : List Bool -> List Bool) (n c : Nat) (x : List Bool) (hx : InL x (Lay f n c)) : pc f n x = c :=
  beq_true _ _ (InL_filt_p _ x _ hx)

/-- Layer sums of a function of the layer index. -/
theorem lay_rw (f : List Bool -> List Bool) (n : Nat) (H : List Bool -> Nat -> Nat) :
    sumN (fun c => sumL (fun x => H x (clog c)) (Lay f n c)) (pow2 n) = sumL (fun x => H x (clog (pc f n x))) (allBits n) := by
  rw [sumN_congr _ (fun c => sumL (fun x => H x (clog (pc f n x))) (Lay f n c)) (pow2 n)
    (fun c _ => sumL_congr_mem _ _ _ (fun x hx => by rw [lay_pc f n c x hx]))]
  exact layer_sum f n _

theorem lay_zero (f : List Bool -> List Bool) (n : Nat) (g : List Bool -> Nat) : sumL g (Lay f n 0) = 0 := by
  show sumL g (filt (fun x => Nat.beq (pc f n x) 0) (allBits n)) = 0
  rw [sumL_filt]
  have e : forall x, InL x (allBits n) -> bv (Nat.beq (pc f n x) 0) * g x = 0 := by
    intro x hx
    rw [beq_gt _ 0 (pc_pos f n x (allBits_len n x hx))]
    exact Nat.zero_mul _
  rw [sumL_congr_mem _ (fun _ => 0) _ e, sumL_const_eq, Nat.mul_zero]

/-- The bound on one layer c >= 1. -/
theorem per_layer (f : List Bool -> List Bool) (n L c : Nat) (hc : 1 <= c) (hcn : c <= pow2 n)
    (hlf : forall x, x.length = n -> (f x).length = L) (ok : List Bool -> List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (clog c + 1) x s))) (Lay f n c)) (allBits ((n + 1) * n)) *
        sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (clog c + 1) x s))) (Lay f n c)) (allBits ((n + 1) * n)) *
        pow2 (n + 1) <=
      6 * sumL (fun s => sumL (fun x => count (fun v => ok s (f x) (List.take (clog c + 1) v)) (allBits (n + 1)))
          (Lay f n c)) (allBits ((n + 1) * n)) *
        (count (fun _ => true) (Lay f n c) * pow2 ((n + 1) * n)) := by
  have ⟨d, hd0⟩ := Found.Owf10.exists_add _ _ (Nat.succ_le_succ (clog_le c n hcn))
  have hd : clog c + 1 + d = n + 1 := hd0
  have hN : (n + 1) * n = (clog c + 1) * n + d * n := by
    rw [← hd]
    generalize clog c + 1 = m
    lib_nat
  have h := layer_invT f n (clog c) L (d * n) (Lay f n c) c hc (clog_up c) (clog_dn c hc)
    (len_Lay f n c) (flat_Lay f n c) (reg_Lay f n c) hlf ok
  rw [← hN] at h
  have eW : sumL (fun s => sumL (fun x => count (fun v => ok s (f x) (List.take (clog c + 1) v)) (allBits (n + 1)))
        (Lay f n c)) (allBits ((n + 1) * n)) =
      sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits (clog c + 1))) (Lay f n c))
        (allBits ((n + 1) * n)) * pow2 d := by
    rw [← sumL_mulR]
    refine sumL_congr _ _ (fun s => ?_) _
    rw [← sumL_mulR]
    refine sumL_congr _ _ (fun x => ?_) _
    rw [← hd]
    exact take_count (clog c + 1) d (fun v => ok s (f x) v)
  rw [eW]
  have hP : pow2 (n + 1) = pow2 (clog c + 1) * pow2 d := by rw [← hd]; exact Found.Owf5.pow2_add _ _
  rw [hP]
  generalize sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (clog c + 1) x s))) (Lay f n c))
    (allBits ((n + 1) * n)) = R at h ⊢
  generalize sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits (clog c + 1))) (Lay f n c))
    (allBits ((n + 1) * n)) = U at h ⊢
  generalize pow2 (clog c + 1) = P at h ⊢
  generalize pow2 d = Q
  generalize count (fun _ => true) (Lay f n c) * pow2 ((n + 1) * n) = Z at h ⊢
  have t := Nat.mul_le_mul_right Q h
  have e1 : R * R * P * Q = R * R * (P * Q) := by lib_nat
  have e2 : 6 * U * Z * Q = 6 * (U * Q) * Z := by lib_nat
  rw [e1, e2] at t
  exact t

/-- The inversion bound for the known-layer seeded function. -/
theorem var_inv (f : List Bool -> List Bool) (n L : Nat) (hlf : forall x, x.length = n -> (f x).length = L)
    (ok : List Bool -> List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (kv f n x) x s))) (allBits n)) (allBits ((n + 1) * n)) *
        sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (kv f n x) x s))) (allBits n)) (allBits ((n + 1) * n)) *
        pow2 (n + 1) <=
      6 * sumN (fun j => sumL (fun s => sumL (fun x => count (fun v => ok s (f x) (List.take (j + 1) v))
          (allBits (n + 1))) (allBits n)) (allBits ((n + 1) * n))) n *
        (pow2 n * pow2 ((n + 1) * n)) := by
  -- the layer form of R
  have eR : sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (kv f n x) x s))) (allBits n)) (allBits ((n + 1) * n)) =
      sumN (fun c => sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (clog c + 1) x s))) (Lay f n c))
        (allBits ((n + 1) * n))) (pow2 n) := by
    rw [sumN_congr _ (fun c => sumL (fun x => (fun x k => sumL (fun s => bv (ok s (f x) (rT (k + 1) x s)))
        (allBits ((n + 1) * n))) x (clog c)) (Lay f n c)) (pow2 n)
      (fun c _ => sumL_swap _ (Lay f n c) (allBits ((n + 1) * n))),
      lay_rw f n (fun x k => sumL (fun s => bv (ok s (f x) (rT (k + 1) x s))) (allBits ((n + 1) * n)))]
    exact sumL_swap _ (allBits n) (allBits ((n + 1) * n))
  -- the layer form of U*, and the domination
  have eW : sumN (fun c => sumL (fun s => sumL (fun x => count (fun v => ok s (f x) (List.take (clog c + 1) v))
        (allBits (n + 1))) (Lay f n c)) (allBits ((n + 1) * n))) (pow2 n) <=
      sumN (fun j => sumL (fun s => sumL (fun x => count (fun v => ok s (f x) (List.take (j + 1) v))
        (allBits (n + 1))) (allBits n)) (allBits ((n + 1) * n))) n := by
    rw [sumN_congr _ (fun c => sumL (fun x => (fun x k => sumL (fun s => count (fun v => ok s (f x)
        (List.take (k + 1) v)) (allBits (n + 1))) (allBits ((n + 1) * n))) x (clog c)) (Lay f n c)) (pow2 n)
      (fun c _ => sumL_swap _ (Lay f n c) (allBits ((n + 1) * n))),
      lay_rw f n (fun x k => sumL (fun s => count (fun v => ok s (f x)
        (List.take (k + 1) v)) (allBits (n + 1))) (allBits ((n + 1) * n)))]
    rw [sumN_congr _ (fun j => sumL (fun x => sumL (fun s => count (fun v => ok s (f x) (List.take (j + 1) v))
        (allBits (n + 1))) (allBits ((n + 1) * n))) (allBits n)) n
      (fun j _ => sumL_swap _ (allBits n) (allBits ((n + 1) * n))),
      sumN_swap (fun j x => sumL (fun s => count (fun v => ok s (f x) (List.take (j + 1) v))
        (allBits (n + 1))) (allBits ((n + 1) * n))) (allBits n) n]
    refine sumL_mono _ _ _ (fun x hx => ?_)
    exact sumN_ge (fun j => sumL (fun s => count (fun v => ok s (f x) (List.take (j + 1) v))
        (allBits (n + 1))) (allBits ((n + 1) * n))) _ n (clog_le _ n (pc_le f n x))
  -- the layer count
  have eC : sumN (fun c => count (fun _ => true) (Lay f n c)) (pow2 n) = pow2 n := by
    rw [sumN_congr _ (fun c => sumL (fun _ => 1) (Lay f n c)) (pow2 n)
      (fun c _ => Found.Owf40.cnt_sum (Lay f n c)), layer_sum f n (fun _ => 1), sumL_const_eq,
      Found.Owf8.len_allBits, Nat.mul_one]
  -- the aggregation
  have hA := aggN
    (fun c => sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (clog c + 1) x s))) (Lay f n c))
      (allBits ((n + 1) * n)) * pow2 (n + 1))
    (fun c => 6 * sumL (fun s => sumL (fun x => count (fun v => ok s (f x) (List.take (clog c + 1) v))
      (allBits (n + 1))) (Lay f n c)) (allBits ((n + 1) * n)))
    (fun c => count (fun _ => true) (Lay f n c) * (pow2 ((n + 1) * n) * pow2 (n + 1))) (pow2 n)
    (fun c hcn => by
      cases Nat.lt_or_ge c 1 with
      | inl h0 =>
        have hc0 : c = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h0) (Nat.zero_le c)
        subst hc0
        show sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (clog 0 + 1) x s))) (Lay f n 0))
            (allBits ((n + 1) * n)) * pow2 (n + 1) * _ <= _
        rw [sumL_congr _ (fun _ => 0) (fun s => lay_zero f n _), sumL_const_eq, Nat.mul_zero, Nat.zero_mul,
          Nat.zero_mul]
        exact Nat.zero_le _
      | inr h1 =>
        have h := per_layer f n L c h1 hcn hlf ok
        generalize sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (clog c + 1) x s))) (Lay f n c))
          (allBits ((n + 1) * n)) = R at h ⊢
        generalize sumL (fun s => sumL (fun x => count (fun v => ok s (f x) (List.take (clog c + 1) v))
          (allBits (n + 1))) (Lay f n c)) (allBits ((n + 1) * n)) = W at h ⊢
        generalize pow2 (n + 1) = P at h ⊢
        generalize count (fun _ => true) (Lay f n c) = K at h ⊢
        generalize pow2 ((n + 1) * n) = H at h ⊢
        have t := Nat.mul_le_mul_right P h
        have e1 : R * R * P * P = R * P * (R * P) := by lib_nat
        have e2 : 6 * W * (K * H) * P = 6 * W * (K * (H * P)) := by lib_nat
        rw [e1, e2] at t
        exact t)
  rw [sumN_mulR, sumN_mulL, sumN_mulR (fun c => count (fun _ => true) (Lay f n c)), eC, ← eR] at hA
  have hP := Found.Owf1.pow2_pos (n + 1)
  generalize sumL (fun s => sumL (fun x => bv (ok s (f x) (rT (kv f n x) x s))) (allBits n))
    (allBits ((n + 1) * n)) = R at hA ⊢
  generalize sumN (fun j => sumL (fun s => sumL (fun x => count (fun v => ok s (f x) (List.take (j + 1) v))
    (allBits (n + 1))) (allBits n)) (allBits ((n + 1) * n))) n = U at eW ⊢
  generalize sumN (fun c => sumL (fun s => sumL (fun x => count (fun v => ok s (f x) (List.take (clog c + 1) v))
    (allBits (n + 1))) (Lay f n c)) (allBits ((n + 1) * n))) (pow2 n) = W at hA eW
  generalize pow2 (n + 1) = P at hA hP ⊢
  generalize pow2 n = Z at hA ⊢
  generalize pow2 ((n + 1) * n) = H at hA ⊢
  apply Found.Owf10.mul_cancel_le P _ _ hP
  have t := Nat.le_trans hA (Nat.mul_le_mul_right (Z * (H * P)) (Nat.mul_le_mul_left 6 eW))
  have e1 : R * P * (R * P) = P * (R * R * P) := by lib_nat
  have e2 : 6 * U * (Z * (H * P)) = P * (6 * U * (Z * H)) := by lib_nat
  rw [e1, e2] at t
  exact t

end Found.Owf79

#print axioms Found.Owf79.pc_pos
#print axioms Found.Owf79.take_self
#print axioms Found.Owf79.take_count
#print axioms Found.Owf79.sumN_ge
#print axioms Found.Owf79.sumN_congr
#print axioms Found.Owf79.sumN_mono
#print axioms Found.Owf79.sumN_mulR
#print axioms Found.Owf79.sumN_mulL
#print axioms Found.Owf79.lay_pc
#print axioms Found.Owf79.lay_rw
#print axioms Found.Owf79.lay_zero
#print axioms Found.Owf79.per_layer
#print axioms Found.Owf79.var_inv
