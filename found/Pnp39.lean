/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 39. found/Pnp39 -- the cost of one time round is bounded (CL3b, 20).

  Proved:
    * a loop whose body costs at most B on every state of an invariant runs in at most
      |l| (B + 2) + 1 steps (steps_le_inv);
    * the window block body costs at most BB M = esum ops + |ops| (7M + 3) + 3 when the
      registers 2..7 hold at most M ones (a machine constant plus a linear term in M);
    * the cell loop keeps "register 2 plus each of 5, 6, 7 is at most C" and "3, 4 at most
      T'", so its steps are at most m (BB (C + T') + 2) + 1;
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp38

namespace Found.Pnp39

open Found.Pnp20
open Found.Pnp21
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr tr_len app_nil'')
open Found.Pnp24 (Op cost)
open Found.Pnp26 (InR cntOf fB nbB ops unIn_ops)
open Found.Pnp29 (st5 st8 rndCost)
open Found.Pnp38 (esum UnBd cost_le unBd_of)

/-! ## Loops with a bounded body -/

theorem steps_le_inv (c : Nat) (nb : (Nat -> List Bool) -> Nat) (f : (Nat -> List Bool) -> (Nat -> List Bool))
    (P : (Nat -> List Bool) -> Prop) (B : Nat)
    (hB : forall y b l, P y -> y c = b :: l -> nb (upd y c l) <= B)
    (hP : forall y b l, P y -> y c = b :: l -> P (f (upd y c l)))
    (hk : forall y, f y c = y c) :
    forall (l : List Bool) (x : Nat -> List Bool), x c = l -> P x -> steps c nb f l x <= l.length * (B + 2) + 1 := by
  intro l
  induction l with
  | nil => intro x _ _; show 1 <= 0 * (B + 2) + 1; rw [Nat.zero_mul]; exact Nat.le_refl 1
  | cons b l ih =>
    intro x hx hPx
    show ((1 + nb (upd x c l)) + 1) + steps c nb f l (f (upd x c l)) <= (l.length + 1) * (B + 2) + 1
    have h1 : (1 + nb (upd x c l)) + 1 <= B + 2 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (hB x b l hPx hx) 1) 1)
        (Nat.le_of_eq ((Nat.add_right_comm 1 B 1).trans (Nat.add_comm (1 + 1) B)))
    have h2 := Nat.add_le_add h1 (ih (f (upd x c l)) ((hk _).trans (upd_same x c l)) (hP x b l hPx hx))
    have e : (B + 2) + (l.length * (B + 2) + 1) = (l.length + 1) * (B + 2) + 1 := by
      rw [Nat.succ_mul, Nat.add_comm (B + 2), Nat.add_right_comm]
    exact Nat.le_trans h2 (Nat.le_of_eq e)

/-! ## The window block body -/

def KK (M : Nat) : Nat := 4 * M + 1 + 1 + (3 * M + 1)

def BB (k : Nat) (delta : List Bool -> Nat -> Bool) (M : Nat) : Nat := esum (ops k delta) + (ops k delta).length * KK M + 3

theorem inr_cases (R : Nat) (h : InR R) :
    R = 2 \/ R = 3 \/ R = 4 \/ R = 5 \/ R = 6 \/ R = 7 := by
  match R, h with
  | 0, h => exact False.elim (Nat.not_succ_le_zero 1 h.1)
  | 1, h => exact False.elim (Nat.not_succ_le_self 1 h.1)
  | 2, _ => exact Or.inl rfl
  | 3, _ => exact Or.inr (Or.inl rfl)
  | 4, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | n + 8, h => exact False.elim (Nat.not_succ_le_self 7 (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left 7 n)) h.2))

theorem nbB_le (k : Nat) (delta : List Bool -> Nat -> Bool) (M : Nat) (y : Nat -> List Bool)
    (h2 : (y 2).length <= M) (h3 : (y 3).length <= M) (h4 : (y 4).length <= M)
    (h5 : (y 5).length <= M) (h6 : (y 6).length <= M) (h7 : (y 7).length <= M) :
    nbB k delta y <= BB k delta M := by
  have hu : UnBd (cntOf y) M (ops k delta) := unBd_of (cntOf y) M (fun R hR => by
    cases inr_cases R hR with
    | inl e => rw [e]; exact h2
    | inr e => cases e with
      | inl e => rw [e]; exact h3
      | inr e => cases e with
        | inl e => rw [e]; exact h4
        | inr e => cases e with
          | inl e => rw [e]; exact h5
          | inr e => cases e with
            | inl e => rw [e]; exact h6
            | inr e => rw [e]; exact h7) (ops k delta) (unIn_ops k delta)
  exact Nat.add_le_add_right (cost_le (cntOf y) M (ops k delta) hu) 3

/-! ## The cell loop -/

/-- The cell loop invariant: the counter plus each of 5, 6, 7 is at most C; 3, 4 at most T'. -/
def J (C T' : Nat) (y : Nat -> List Bool) : Prop :=
  (y 2).length + (y 5).length <= C /\ (y 2).length + (y 6).length <= C /\ (y 2).length + (y 7).length <= C /\
  (y 3).length <= T' /\ (y 4).length <= T'

theorem jsteps_le (k : Nat) (delta : List Bool -> Nat -> Bool) (C T' : Nat) :
    forall (m : Nat) (y : Nat -> List Bool), y 2 = tr m -> J C T' y ->
      steps 2 (nbB k delta) (fB k delta) (tr m) y <= m * (BB k delta (C + T') + 2) + 1 := by
  intro m y hy hJ
  have L := steps_le_inv 2 (nbB k delta) (fB k delta) (J C T') (BB k delta (C + T'))
    (fun z b l hz hz2 => by
      have a2 : l.length + 1 = (z 2).length := (congrArg List.length hz2).symm
      have b2 : l.length <= C + T' := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_of_eq a2)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hz.1 (Nat.le_add_right C T'))))
      have b5 : (z 5).length <= C + T' := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hz.1 (Nat.le_add_right C T'))
      have b6 : (z 6).length <= C + T' := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hz.2.1 (Nat.le_add_right C T'))
      have b7 : (z 7).length <= C + T' := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hz.2.2.1 (Nat.le_add_right C T'))
      have b3 : (z 3).length <= C + T' := Nat.le_trans hz.2.2.2.1 (Nat.le_add_left T' C)
      have b4 : (z 4).length <= C + T' := Nat.le_trans hz.2.2.2.2 (Nat.le_add_left T' C)
      exact nbB_le k delta (C + T') (upd z 2 l) b2 b3 b4 b5 b6 b7)
    (fun z b l hz hz2 => by
      have a2 : l.length + 1 = (z 2).length := (congrArg List.length hz2).symm
      have q : forall R, (l.length + 1) + (z R).length <= C -> (fB k delta (upd z 2 l) 2).length + ((z R).length + 1) <= C :=
        fun R h => Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc _ _ _).symm.trans (Nat.add_right_comm _ _ _))) h
      refine And.intro (q 5 ?_) (And.intro (q 6 ?_) (And.intro (q 7 ?_) (And.intro hz.2.2.2.1 hz.2.2.2.2)))
      · rw [a2]; exact hz.1
      · rw [a2]; exact hz.2.1
      · rw [a2]; exact hz.2.2.1)
    (fun _ => rfl) (tr m) y hy hJ
  rw [tr_len] at L
  exact L

end Found.Pnp39

#print axioms Found.Pnp39.steps_le_inv
#print axioms Found.Pnp39.inr_cases
#print axioms Found.Pnp39.nbB_le
#print axioms Found.Pnp39.jsteps_le
