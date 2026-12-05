/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 17. found/Owf17 -- every polynomial is eventually below 2^n (needed to pick the
  length of Yao's direct product independently of the adversary's polynomial).

    * poly_bound: for every PE e there are c, d with pe e n + 1 <= c (n + 1)^d for all n;
    * step_pow: (k + 1)^(E+1) <= k^(E+1) + (E + 1)(k + 1)^E;
    * half_step: if 2E <= k + 1 then (k + 1)^E <= 2 k^E (E >= 1);
    * iter_step: then (k + t)^E <= 2^t k^E;
    * sq_le: X X <= Y Y gives X <= Y;
    * pow2_ge: n + 1 <= 2^n;
    * eventually_pow2: for every PE e there is n0 with pe e n <= 2^n for all n >= n0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf16

namespace Found.Owf17

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Owf3 (add_mul' add_cancel_le)
open Found.Owf5 (pow2_add pow2_mono)
open Found.Owf10 (mul_comm' mul_assoc' mul_cancel_le)
open Found.Owf12 (pow_add' pow_mul' mul_pow' pow_le_base)

theorem pow_mono_exp (b : Nat) (hb : 1 <= b) : forall d d', d <= d' -> b ^ d <= b ^ d'
  | d, 0, h => by
    rw [Nat.le_antisymm h (Nat.zero_le d)]
    exact Nat.le_refl _
  | d, d' + 1, h => by
    cases Nat.lt_or_ge d (d' + 1) with
    | inl hl => exact Nat.le_trans (pow_mono_exp b hb d d' (Nat.le_of_lt_succ hl)) (Nat.le_mul_of_pos_right _ hb)
    | inr hg =>
      rw [Nat.le_antisymm h hg]
      exact Nat.le_refl _

theorem poly_bound : forall e : PE, Exists fun c => Exists fun d => forall n, pe e n + 1 <= c * (n + 1) ^ d
  | .x => Exists.intro 1 (Exists.intro 1 (fun n => by
      show n + 1 <= 1 * (1 * (n + 1))
      rw [Nat.one_mul, Nat.one_mul]
      exact Nat.le_refl _))
  | .c k => Exists.intro (k + 1) (Exists.intro 0 (fun n => by
      show k + 1 <= (k + 1) * 1
      rw [Nat.mul_one]
      exact Nat.le_refl _))
  | .add a b => by
    cases poly_bound a with
    | intro ca ha =>
      cases ha with
      | intro da ha =>
        cases poly_bound b with
        | intro cb hb =>
          cases hb with
          | intro db hb =>
            refine Exists.intro (ca + cb) (Exists.intro (da + db) (fun n => ?_))
            have h1 : 1 <= n + 1 := Nat.succ_pos n
            show pe a n + pe b n + 1 <= (ca + cb) * (n + 1) ^ (da + db)
            rw [add_mul']
            refine Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ 1)) ?_
            refine Nat.le_trans (Nat.add_le_add (Nat.le_succ (pe a n)) (Nat.le_refl _)) ?_
            refine Nat.le_trans (Nat.add_le_add (ha n) (hb n)) ?_
            exact Nat.add_le_add (Nat.mul_le_mul_left _ (pow_mono_exp _ h1 _ _ (Nat.le_add_right _ _)))
              (Nat.mul_le_mul_left _ (pow_mono_exp _ h1 _ _ (Nat.le_add_left _ _)))
  | .mul a b => by
    cases poly_bound a with
    | intro ca ha =>
      cases ha with
      | intro da ha =>
        cases poly_bound b with
        | intro cb hb =>
          cases hb with
          | intro db hb =>
            refine Exists.intro (ca * cb) (Exists.intro (da + db) (fun n => ?_))
            show pe a n * pe b n + 1 <= ca * cb * (n + 1) ^ (da + db)
            have h1 : pe a n * pe b n + 1 <= (pe a n + 1) * (pe b n + 1) := by
              rw [add_mul', Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
              exact Nat.add_le_add_left (Nat.le_add_left _ _) _
            refine Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul (ha n) (hb n)) (Nat.le_of_eq ?_))
            rw [pow_add', Found.Owf12.swap4]

theorem step_pow (k : Nat) : forall E, (k + 1) ^ (E + 1) <= k ^ (E + 1) + (E + 1) * (k + 1) ^ E
  | 0 => by
    show 1 * (k + 1) <= 1 * k + 1 * 1
    rw [Nat.one_mul, Nat.one_mul, Nat.one_mul]
    exact Nat.le_refl _
  | E + 1 => by
    have ih := step_pow k E
    have hk : k ^ (E + 1) <= (k + 1) ^ E * (k + 1) := pow_le_base (Nat.le_succ k) (E + 1)
    show (k + 1) ^ (E + 1) * (k + 1) <= k ^ (E + 1) * k + (E + 1 + 1) * ((k + 1) ^ E * (k + 1))
    calc (k + 1) ^ (E + 1) * (k + 1) <= (k ^ (E + 1) + (E + 1) * (k + 1) ^ E) * (k + 1) := Nat.mul_le_mul_right _ ih
      _ = k ^ (E + 1) * (k + 1) + (E + 1) * ((k + 1) ^ E * (k + 1)) := by rw [add_mul', mul_assoc']
      _ <= k ^ (E + 1) * k + (k + 1) ^ E * (k + 1) + (E + 1) * ((k + 1) ^ E * (k + 1)) :=
          Nat.add_le_add_right (Nat.add_le_add_left hk (k ^ (E + 1) * k)) _
      _ = k ^ (E + 1) * k + (E + 1 + 1) * ((k + 1) ^ E * (k + 1)) := by
          rw [Nat.add_assoc, add_mul' (E + 1) 1, Nat.one_mul, Nat.add_comm ((k + 1) ^ E * (k + 1))]

theorem half_step (k E : Nat) (h : 2 * (E + 1) <= k + 1) : (k + 1) ^ (E + 1) <= 2 * k ^ (E + 1) := by
  have h1 := step_pow k E
  have h2 : 2 * ((E + 1) * (k + 1) ^ E) <= (k + 1) ^ (E + 1) := by
    rw [← mul_assoc']
    exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_of_eq (mul_comm' _ _))
  have h3 : 2 * (k + 1) ^ (E + 1) <= 2 * k ^ (E + 1) + (k + 1) ^ (E + 1) := by
    refine Nat.le_trans (Nat.mul_le_mul_left 2 h1) ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add_left h2 _
  rw [mul_comm' 2 ((k + 1) ^ (E + 1)), Found.Owf5.mul_two', Nat.add_comm (2 * k ^ (E + 1))] at h3
  exact add_cancel_le _ _ _ h3

theorem iter_step (k E : Nat) (h : 2 * (E + 1) <= k + 1) : forall t, (k + t) ^ (E + 1) <= pow2 t * k ^ (E + 1)
  | 0 => by rw [Nat.add_zero]; exact Nat.le_of_eq (Nat.one_mul _).symm
  | t + 1 => by
    have h' : 2 * (E + 1) <= k + t + 1 := Nat.le_trans h (Nat.succ_le_succ (Nat.le_add_right k t))
    refine Nat.le_trans (half_step (k + t) E h') ?_
    show 2 * (k + t) ^ (E + 1) <= (pow2 t + pow2 t) * k ^ (E + 1)
    rw [← Found.Owf5.mul_two', mul_comm' (pow2 t) 2, mul_assoc']
    exact Nat.mul_le_mul_left 2 (iter_step k E h t)

theorem sq_le (X Y : Nat) (h : X * X <= Y * Y) : X <= Y := by
  cases Nat.lt_or_ge Y X with
  | inr hge => exact hge
  | inl hlt =>
    exfalso
    have t : (Y + 1) * (Y + 1) <= X * X := Nat.mul_le_mul hlt hlt
    have t2 : Y * Y + 1 <= Y * Y := by
      refine Nat.le_trans ?_ (Nat.le_trans t h)
      rw [add_mul', Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.le_add_left 1 _) _
    exact Nat.not_succ_le_self _ t2

theorem pow2_ge : forall n, n + 1 <= pow2 n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.add_le_add (pow2_ge n) (Nat.le_trans (Nat.succ_pos 0) (Found.Owf1.pow2_pos n))

/-- Every polynomial is eventually at most 2^n. -/
theorem eventually_pow2 (e : PE) : Exists fun n0 => forall n, n0 <= n -> pe e n <= pow2 n := by
  cases poly_bound e with
  | intro c hc =>
    cases hc with
    | intro d hd =>
      let E := d + 1 + d
      let k0 := 2 * (E + 1)
      let C := c * c * k0 ^ (E + 1)
      refine Exists.intro (k0 + C) (fun n hn => ?_)
      cases Found.Owf10.exists_add k0 (n + 1) (Nat.le_trans (Nat.le_add_right k0 C) (Nat.le_succ_of_le hn)) with
      | intro t ht =>
        have hk : 2 * (E + 1) <= k0 + 1 := Nat.le_succ _
        have h1 : (n + 1) ^ (E + 1) <= pow2 t * k0 ^ (E + 1) := by
          rw [← ht]; exact iter_step k0 E hk t
        have hk1 : 1 <= k0 := Nat.le_add_left 1 (2 * E + 1)
        have htn : t <= n := by
          have t1 : 1 + t <= k0 + t := Nat.add_le_add_right hk1 t
          rw [ht, Nat.add_comm 1 t] at t1
          exact Nat.le_of_succ_le_succ t1
        have hC : C <= pow2 n := Nat.le_trans (Nat.le_trans (Nat.le_add_left C k0) hn) (Nat.le_trans (Nat.le_succ n) (pow2_ge n))
        -- (c (n+1)^(d+1))^2 = c c (n+1)^(E+1) <= c c 2^t k0^(E+1) <= 2^t 2^n <= 2^n 2^n
        have hsq : (c * (n + 1) ^ (d + 1)) * (c * (n + 1) ^ (d + 1)) <= pow2 n * pow2 n := by
          have e1 : (c * (n + 1) ^ (d + 1)) * (c * (n + 1) ^ (d + 1)) = c * c * (n + 1) ^ (E + 1) := by
            rw [Found.Owf12.swap4, ← pow_add']
            rfl
          rw [e1]
          refine Nat.le_trans (Nat.mul_le_mul_left _ h1) ?_
          rw [← mul_assoc' (c * c) (pow2 t), mul_comm' (c * c) (pow2 t), mul_assoc']
          exact Nat.mul_le_mul (pow2_mono t n htn) hC
        have h2 := sq_le _ _ hsq
        have h3 : pe e n + 1 <= c * (n + 1) ^ (d + 1) :=
          Nat.le_trans (hd n) (Nat.mul_le_mul_left c (pow_mono_exp _ (Nat.succ_pos n) d (d + 1) (Nat.le_succ d)))
        exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans h3 h2)

end Found.Owf17

#print axioms Found.Owf17.pow_mono_exp
#print axioms Found.Owf17.poly_bound
#print axioms Found.Owf17.step_pow
#print axioms Found.Owf17.half_step
#print axioms Found.Owf17.iter_step
#print axioms Found.Owf17.sq_le
#print axioms Found.Owf17.pow2_ge
#print axioms Found.Owf17.eventually_pow2
