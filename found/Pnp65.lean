/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 65. found/Pnp65 -- tools for the pigeonhole Delayer: the variable code
  x(i, j) = i n + j, bounded or, bounded counts and bounded minima, with monotonicity.

  Proved:
    * add_cancel_r, var_inj: i n + j = i' n + j' with j, j' < n gives i = i', j = j';
    * anyI_true, anyI_false, anyI_congr: bounded or;
    * cntI_le, cntI_le_one, cntI_zero: bounded counts; one exceptional index costs at most 1;
    * ble_false_le, mn_le_l, mn_le_r: minimum of two numbers;
    * minU_le, minU_mono: the minimum of av i over unmarked i < k (default n) is at most each
      such av i, and decreases by at most d when every index unmarked after a change was
      unmarked before and lost at most d.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp64

namespace Found.Pnp65

def selN : Bool -> Nat -> Nat -> Nat
  | true, x, _ => x
  | false, _, y => y

def bv (b : Bool) : Nat := match b with | true => 1 | false => 0

/-! ## The variable code -/

def var (n i j : Nat) : Nat := i * n + j

theorem add_cancel_r : forall n a b : Nat, a + n = b + n -> a = b := by
  intro n
  induction n with
  | zero => intro a b h; exact h
  | succ n ih => intro a b h; exact ih a b (Nat.succ.inj h)

theorem not_lt_ge {j n : Nat} (hj : j < n) (h : n <= j) : False :=
  Nat.not_succ_le_self j (Nat.le_trans hj h)

theorem var_inj (n : Nat) : forall i i' j j', j < n -> j' < n -> var n i j = var n i' j' -> i = i' /\ j = j' := by
  intro i
  induction i with
  | zero =>
    intro i' j j' hj hj' h
    cases i' with
    | zero =>
      have e : j = j' := by
        have h' : 0 * n + j = 0 * n + j' := h
        rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add] at h'
        exact h'
      exact And.intro rfl e
    | succ k =>
      have h' : 0 * n + j = (k + 1) * n + j' := h
      rw [Nat.zero_mul, Nat.zero_add, Nat.succ_mul] at h'
      exact absurd (Nat.le_trans (Nat.le_trans (Nat.le_add_left n (k * n)) (Nat.le_add_right _ j'))
        (Nat.le_of_eq h'.symm)) (fun hh => not_lt_ge hj hh)
  | succ k ih =>
    intro i' j j' hj hj' h
    cases i' with
    | zero =>
      have h' : (k + 1) * n + j = 0 * n + j' := h
      rw [Nat.zero_mul, Nat.zero_add, Nat.succ_mul] at h'
      exact absurd (Nat.le_trans (Nat.le_trans (Nat.le_add_left n (k * n)) (Nat.le_add_right _ j))
        (Nat.le_of_eq h')) (fun hh => not_lt_ge hj' hh)
    | succ k' =>
      have h' : (k + 1) * n + j = (k' + 1) * n + j' := h
      rw [Nat.succ_mul, Nat.succ_mul, Nat.add_right_comm (k * n) n j, Nat.add_right_comm (k' * n) n j'] at h'
      have r := ih k' j j' hj hj' (add_cancel_r n _ _ h')
      exact And.intro (congrArg Nat.succ r.1) r.2

/-! ## Bounded or -/

def anyI (g : Nat -> Bool) : Nat -> Bool
  | 0 => false
  | k + 1 => anyI g k || g k

theorem or_true_r (a : Bool) : (a || true) = true := by
  cases a with
  | false => rfl
  | true => rfl

theorem anyI_true (g : Nat -> Bool) (j : Nat) (hg : g j = true) : forall k, j < k -> anyI g k = true := by
  intro k
  induction k with
  | zero => intro h; exact absurd h (Nat.not_succ_le_zero j)
  | succ k ih =>
    intro h
    show (anyI g k || g k) = true
    have hle : j <= k := Nat.le_of_lt_succ h
    cases hle with
    | refl => rw [hg]; exact or_true_r _
    | step hm => rw [ih (Nat.succ_le_succ hm)]; rfl

theorem anyI_false (g : Nat -> Bool) : forall k, anyI g k = false -> forall j, j < k -> g j = false := by
  intro k
  induction k with
  | zero => intro _ j h; exact absurd h (Nat.not_succ_le_zero j)
  | succ k ih =>
    intro h j hj
    have h' : (anyI g k || g k) = false := h
    cases e1 : anyI g k with
    | true => rw [e1] at h'; exact Bool.noConfusion h'
    | false =>
      rw [e1] at h'
      have hle : j <= k := Nat.le_of_lt_succ hj
      cases hle with
      | refl => exact h'
      | step hm => exact ih e1 j (Nat.succ_le_succ hm)

theorem anyI_congr (g g' : Nat -> Bool) : forall k, (forall j, j < k -> g j = g' j) -> anyI g k = anyI g' k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    show (anyI g k || g k) = (anyI g' k || g' k)
    rw [ih (fun j hj => h j (Nat.le_trans hj (Nat.le_succ k))), h k (Nat.le_refl _)]

/-! ## Bounded counts -/

def cntI (g : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | k + 1 => cntI g k + bv (g k)

theorem bv_le (a b : Bool) (h : a = true -> b = true) : bv a <= bv b := by
  cases a with
  | false => exact Nat.zero_le _
  | true => rw [h rfl]; exact Nat.le_refl 1

theorem cntI_le (g g' : Nat -> Bool) : forall k, (forall j, j < k -> g j = true -> g' j = true) ->
    cntI g k <= cntI g' k := by
  intro k
  induction k with
  | zero => intro _; exact Nat.le_refl 0
  | succ k ih =>
    intro h
    exact Nat.add_le_add (ih (fun j hj => h j (Nat.le_trans hj (Nat.le_succ k))))
      (bv_le _ _ (h k (Nat.le_refl _)))

theorem cntI_zero (g : Nat -> Bool) : forall k, (forall j, j < k -> g j = false) -> cntI g k = 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    show cntI g k + bv (g k) = 0
    rw [ih (fun j hj => h j (Nat.le_trans hj (Nat.le_succ k))), h k (Nat.le_refl _)]
    rfl

/-- One exceptional index j0 costs at most one. -/
theorem cntI_le_one (g g' : Nat -> Bool) (j0 : Nat) : forall k,
    (forall j, j < k -> g j = true -> Nat.beq j j0 = false -> g' j = true) ->
    cntI g k <= cntI g' k + 1 := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le 1
  | succ k ih =>
    intro h
    show cntI g k + bv (g k) <= cntI g' k + bv (g' k) + 1
    cases e : Nat.beq k j0 with
    | false =>
      have a := ih (fun j hj => h j (Nat.le_trans hj (Nat.le_succ k)))
      have b := bv_le (g k) (g' k) (fun hg => h k (Nat.le_refl _) hg e)
      refine Nat.le_trans (Nat.add_le_add a b) (Nat.le_of_eq ?_)
      rw [Nat.add_right_comm]
    | true =>
      have ek : k = j0 := Found.Pnp2.beq_eq k j0 e
      have a : cntI g k <= cntI g' k := cntI_le g g' k (fun j hj hg => h j (Nat.le_trans hj (Nat.le_succ k)) hg
        (Found.Pnp2.beq_false_of_ne j j0 (fun ej => not_lt_ge hj (Nat.le_of_eq (ek.trans ej.symm)))))
      have b : bv (g k) <= 1 := by
        cases g k with
        | false => exact Nat.zero_le 1
        | true => exact Nat.le_refl 1
      exact Nat.le_trans (Nat.add_le_add a b) (Nat.add_le_add_right (Nat.le_add_right _ _) 1)

/-! ## Minima -/

def mn (a b : Nat) : Nat := selN (Nat.ble a b) a b

theorem ble_false_le : forall a b : Nat, Nat.ble a b = false -> b <= a := by
  intro a
  induction a with
  | zero => intro b h; exact Bool.noConfusion h
  | succ a ih =>
    intro b h
    cases b with
    | zero => exact Nat.zero_le _
    | succ b => exact Nat.succ_le_succ (ih b h)

theorem mn_le_l (a b : Nat) : mn a b <= a := by
  show selN (Nat.ble a b) a b <= a
  cases e : Nat.ble a b with
  | true => exact Nat.le_refl a
  | false => exact ble_false_le a b e

theorem mn_le_r (a b : Nat) : mn a b <= b := by
  show selN (Nat.ble a b) a b <= b
  cases e : Nat.ble a b with
  | true => exact Nat.le_of_ble_eq_true e
  | false => exact Nat.le_refl b

theorem mn_mono (a b a' b' d : Nat) (ha : a <= a' + d) (hb : b <= b' + d) : mn a b <= mn a' b' + d := by
  show mn a b <= selN (Nat.ble a' b') a' b' + d
  cases Nat.ble a' b' with
  | true => exact Nat.le_trans (mn_le_l a b) ha
  | false => exact Nat.le_trans (mn_le_r a b) hb

/-- The minimum of av i over the indices i < k with mt i = false; n if there are none. -/
def minU (n : Nat) (mt : Nat -> Bool) (av : Nat -> Nat) : Nat -> Nat
  | 0 => n
  | i + 1 => selN (mt i) (minU n mt av i) (mn (minU n mt av i) (av i))

theorem minU_step_le (n : Nat) (mt : Nat -> Bool) (av : Nat -> Nat) (i : Nat) :
    minU n mt av (i + 1) <= minU n mt av i := by
  show selN (mt i) (minU n mt av i) (mn (minU n mt av i) (av i)) <= minU n mt av i
  cases mt i with
  | true => exact Nat.le_refl _
  | false => exact mn_le_l _ _

theorem minU_le (n : Nat) (mt : Nat -> Bool) (av : Nat -> Nat) (i : Nat) (hm : mt i = false) :
    forall k, i < k -> minU n mt av k <= av i := by
  intro k
  induction k with
  | zero => intro h; exact absurd h (Nat.not_succ_le_zero i)
  | succ k ih =>
    intro h
    have hle : i <= k := Nat.le_of_lt_succ h
    cases hle with
    | refl =>
      show selN (mt i) (minU n mt av i) (mn (minU n mt av i) (av i)) <= av i
      rw [hm]
      exact mn_le_r _ _
    | step hm' => exact Nat.le_trans (minU_step_le n mt av _) (ih (Nat.succ_le_succ hm'))

theorem minU_mono (n d : Nat) (mt mt' : Nat -> Bool) (av av' : Nat -> Nat) : forall k,
    (forall i, i < k -> mt' i = false -> mt i = false /\ av i <= av' i + d) ->
    minU n mt av k <= minU n mt' av' k + d := by
  intro k
  induction k with
  | zero => intro _; exact Nat.le_add_right n d
  | succ k ih =>
    intro h
    have ih' := ih (fun i hi => h i (Nat.le_trans hi (Nat.le_succ k)))
    show minU n mt av (k + 1) <= selN (mt' k) (minU n mt' av' k) (mn (minU n mt' av' k) (av' k)) + d
    cases e' : mt' k with
    | true => exact Nat.le_trans (minU_step_le n mt av k) ih'
    | false =>
      have hk := h k (Nat.le_refl _) e'
      show selN (mt k) (minU n mt av k) (mn (minU n mt av k) (av k)) <= mn (minU n mt' av' k) (av' k) + d
      rw [hk.1]
      exact mn_mono _ _ _ _ d ih' hk.2

end Found.Pnp65

#print axioms Found.Pnp65.add_cancel_r
#print axioms Found.Pnp65.var_inj
#print axioms Found.Pnp65.anyI_true
#print axioms Found.Pnp65.anyI_false
#print axioms Found.Pnp65.anyI_congr
#print axioms Found.Pnp65.cntI_le
#print axioms Found.Pnp65.cntI_zero
#print axioms Found.Pnp65.cntI_le_one
#print axioms Found.Pnp65.ble_false_le
#print axioms Found.Pnp65.mn_le_l
#print axioms Found.Pnp65.mn_le_r
#print axioms Found.Pnp65.mn_mono
#print axioms Found.Pnp65.minU_step_le
#print axioms Found.Pnp65.minU_le
#print axioms Found.Pnp65.minU_mono
