/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 40. found/Pnp40 -- the time loop runs in polynomially many steps (CL3b, 21).

  Proved:
    * after one time round, registers 5, 6, 7 hold W - 1, W, W + 1 ones (rnd_regs);
    * one time round from a state with 2 empty, 3 = t, 4 = t + 1, t + 1 <= T and
      5, 6, 7 at most C0 ones costs at most RB, an explicit sum of terms linear in W, T,
      C0 and of W' (BB (W' + 2 + T) + 2), where BB is the window block bound (Pnp39);
    * the time loop over T rounds from t = 0 (5, 6, 7 at most W' + 2 ones) runs in at
      most T (RB + 2) + 1 steps.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp39

namespace Found.Pnp40

open Found.Pnp20
open Found.Pnp21
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr tr_len app_nil'')
open Found.Pnp26 (fB nbB)
open Found.Pnp29 (st5 st8 rndCost rndF rndF_keep)
open Found.Pnp39 (BB J steps_le_inv nbB_le jsteps_le)

theorem h82 (k : Nat) (delta : List Bool -> Nat -> Bool) (W' : Nat) (x : Nat -> List Bool) (h2 : x 2 = []) :
    st8 k delta W' x 2 = tr W' := by
  show tr W' ++ x 2 = tr W'
  rw [h2, app_nil'']

theorem rnd_regs (k : Nat) (delta : List Bool -> Nat -> Bool) (W' t : Nat) (x : Nat -> List Bool)
    (h2 : x 2 = []) (h3 : x 3 = tr t) (h4 : x 4 = tr (t + 1)) :
    (rndF k delta W' x 5).length = W' /\ (rndF k delta W' x 6).length = W' + 1 /\ (rndF k delta W' x 7).length = W' + 2 := by
  have sp := Found.Pnp26.iter_spec k delta (W' + 1) t W' 0 (st8 k delta W' x) (h82 k delta W' x h2) h3 h4 rfl rfl rfl
  refine And.intro ?_ (And.intro ?_ ?_)
  · show (iter 2 (fB k delta) (tr W') (st8 k delta W' x) 5).length = W'
    rw [sp.2.1, tr_len, Nat.zero_add]
  · show (iter 2 (fB k delta) (tr W') (st8 k delta W' x) 6).length = W' + 1
    rw [sp.2.2.1, tr_len, Nat.zero_add, Nat.add_comm 1 W']
  · show (iter 2 (fB k delta) (tr W') (st8 k delta W' x) 7).length = W' + 2
    rw [sp.2.2.2.1, tr_len, Nat.zero_add, Nat.add_comm 2 W']

/-- The bound of one round. -/
def RB (k : Nat) (delta : List Bool -> Nat -> Bool) (W' T' C0 : Nat) : Nat :=
  2 * C0 + 1 + (2 * C0 + 1) + (2 * C0 + 1) + (4 * (W' + 1) + 1 + (3 * (W' + 1) + 1)) + 1 +
    BB k delta (W' + 2 + T') + (2 * (W' + 2) + 1) + (4 * W' + 1 + (3 * W' + 1)) +
    (W' * (BB k delta (W' + 2 + T') + 2) + 1) + 2

theorem one_le (a b : Nat) : 1 <= a + 1 + b := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le a)) (Nat.le_add_right _ _)

theorem rnd_le (k : Nat) (delta : List Bool -> Nat -> Bool) (W' T' C0 t : Nat) (x : Nat -> List Bool)
    (h2 : x 2 = []) (h3 : x 3 = tr t) (h4 : x 4 = tr (t + 1)) (ht : t + 1 <= T')
    (h5 : (x 5).length <= C0) (h6 : (x 6).length <= C0) (h7 : (x 7).length <= C0) :
    rndCost k delta W' x <= RB k delta W' T' C0 := by
  have tT : t <= T' := Nat.le_trans (Nat.le_succ t) ht
  have M3 : T' <= W' + 2 + T' := Nat.le_add_left T' (W' + 2)
  have t1 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 2) h5) 1
  have t2 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 2) h6) 1
  have t3 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 2) h7) 1
  have t6 : nbB k delta (st5 W' x) <= BB k delta (W' + 2 + T') := by
    apply nbB_le
    · show (x 2).length <= _
      rw [h2]; exact Nat.zero_le _
    · show (x 3).length <= _
      rw [h3, tr_len]; exact Nat.le_trans tT M3
    · show (x 4).length <= _
      rw [h4, tr_len]; exact Nat.le_trans ht M3
    · show (tr (W' + 1) ++ []).length <= _
      rw [app_nil'', tr_len]; exact Nat.le_trans (Nat.le_succ (W' + 1)) (Nat.le_add_right _ _)
    · exact Nat.zero_le _
    · exact one_le (W' + 1) T'
  have t7 : 2 * (fB k delta (st5 W' x) 5).length + 1 <= 2 * (W' + 2) + 1 := Nat.le_of_eq (by
    show 2 * (tr (W' + 2) ++ []).length + 1 = 2 * (W' + 2) + 1
    rw [app_nil'', tr_len])
  have e8 : (tr W' ++ x 2).length = W' := by rw [h2, app_nil'', tr_len]
  have hJ : J (W' + 2) T' (st8 k delta W' x) := by
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
    · show (tr W' ++ x 2).length + 0 <= W' + 2
      exact Nat.le_trans (Nat.le_of_eq (congrArg (fun z => z + 0) e8)) (Nat.le_add_right W' 2)
    · show (tr W' ++ x 2).length + 1 <= W' + 2
      exact Nat.le_trans (Nat.le_of_eq (congrArg (fun z => z + 1) e8)) (Nat.le_succ (W' + 1))
    · show (tr W' ++ x 2).length + 2 <= W' + 2
      exact Nat.le_of_eq (congrArg (fun z => z + 2) e8)
    · show (x 3).length <= T'
      rw [h3, tr_len]; exact tT
    · show (x 4).length <= T'
      rw [h4, tr_len]; exact ht
  have t9 := jsteps_le k delta (W' + 2) T' W' (st8 k delta W' x) (h82 k delta W' x h2) hJ
  have a3 := Nat.add_le_add (Nat.add_le_add t1 t2) t3
  have a5 := Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right a3 (4 * (W' + 1) + 1 + (3 * (W' + 1) + 1))) 1) t6
  have a8 := Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add a5 t7) (4 * W' + 1 + (3 * W' + 1))) t9
  exact Nat.add_le_add_right a8 2

/-- The time loop invariant used for the step bound. -/
def PT (W' T : Nat) (y : Nat -> List Bool) : Prop :=
  y 1 = [] /\ y 2 = [] /\ (Exists fun t => y 3 = tr t /\ y 4 = tr (t + 1) /\ t + (y 11).length <= T) /\
  (y 5).length <= W' + 2 /\ (y 6).length <= W' + 2 /\ (y 7).length <= W' + 2

theorem tloop_steps_le (k : Nat) (delta : List Bool -> Nat -> Bool) (W' T : Nat) (x : Nat -> List Bool)
    (hx : PT W' T x) (h11 : x 11 = tr T) :
    steps 11 (rndCost k delta W') (rndF k delta W') (tr T) x <= T * (RB k delta W' T (W' + 2) + 2) + 1 := by
  have L := steps_le_inv 11 (rndCost k delta W') (rndF k delta W') (PT W' T) (RB k delta W' T (W' + 2))
    (fun y b l hy hy11 => Exists.elim hy.2.2.1 fun t ht => by
      have e : t + (l.length + 1) <= T := by
        have q := ht.2.2
        rw [hy11] at q
        exact q
      have ht1 : t + 1 <= T := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 l.length) t) e
      exact rnd_le k delta W' T (W' + 2) t (upd y 11 l) hy.2.1 ht.1 ht.2.1 ht1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2)
    (fun y b l hy hy11 => Exists.elim hy.2.2.1 fun t ht => by
      have e : t + (l.length + 1) <= T := by
        have q := ht.2.2
        rw [hy11] at q
        exact q
      have r := Found.Pnp30.rnd_facts k delta W' t (upd y 11 l) hy.1 hy.2.1 ht.1 ht.2.1
      have g := rnd_regs k delta W' t (upd y 11 l) hy.2.1 ht.1 ht.2.1
      have k11 : rndF k delta W' (upd y 11 l) 11 = l := (rndF_keep k delta W' _ 11 (Nat.le_of_ble_eq_true rfl)).trans (upd_same y 11 l)
      refine And.intro r.2.1 (And.intro r.2.2.1 (And.intro (Exists.intro (t + 1) (And.intro r.2.2.2.1 (And.intro r.2.2.2.2 ?_)))
        (And.intro ?_ (And.intro ?_ ?_))))
      · rw [k11]
        exact Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm t 1 l.length)) e
      · rw [g.1]; exact Nat.le_add_right W' 2
      · rw [g.2.1]; exact Nat.le_succ (W' + 1)
      · exact Nat.le_of_eq g.2.2)
    (fun y => rndF_keep k delta W' y 11 (Nat.le_of_ble_eq_true rfl)) (tr T) x h11 hx
  rw [tr_len] at L
  exact L

end Found.Pnp40

#print axioms Found.Pnp40.h82
#print axioms Found.Pnp40.rnd_regs
#print axioms Found.Pnp40.one_le
#print axioms Found.Pnp40.rnd_le
#print axioms Found.Pnp40.tloop_steps_le
