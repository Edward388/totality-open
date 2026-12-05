/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 110. found/Pnp110 -- the coefficients of clause lines, and the test that sorts
  axiom lines into A-lines and B-lines (proof complexity ladder, step 2: cutting planes).

  The coefficient of x_i in the P side of the line of a clause C is the number of literals
  (true, i) in C, and in the N side the number of literals (false, i). isAt M Q R L checks below
  M that the P side vanishes on R and the N side vanishes off Q. Proved:
    * coefP, coefN: the coefficients are the literal counts posC, negC;
    * posC_zero, negC_zero: no such literal, coefficient 0;
    * posC_pos, negC_pos: a literal present, coefficient >= 1;
    * posC_big, negC_big: coefficients vanish at and above the variable bound;
    * isAt_P, isAt_N: what isAt = true gives at every index;
    * isAt_falseP, isAt_falseN: a witness index makes isAt false.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp109

namespace Found.Pnp110

open Found.RootComp (Lit Clause)
open Found.Pnp65 (bv)
open Found.Pnp90 (allI allI_true)
open Found.Pnp102 (nth0 addL unitL Line nth0_addL nth0_unit)
open Found.Pnp103 (lineOf VarsBelow)

def posC (i : Nat) : Clause -> Nat
  | [] => 0
  | (true, v) :: C => bv (Nat.beq i v) + posC i C
  | (false, _) :: C => posC i C

def negC (i : Nat) : Clause -> Nat
  | [] => 0
  | (true, _) :: C => negC i C
  | (false, v) :: C => bv (Nat.beq i v) + negC i C

theorem coefP (i : Nat) : forall C : Clause, nth0 (lineOf C).P i = posC i C
  | [] => rfl
  | (true, v) :: C => by
    show nth0 (addL (unitL v) (lineOf C).P) i = bv (Nat.beq i v) + posC i C
    rw [nth0_addL, nth0_unit, coefP i C]
  | (false, _) :: C => coefP i C

theorem coefN (i : Nat) : forall C : Clause, nth0 (lineOf C).N i = negC i C
  | [] => rfl
  | (true, _) :: C => coefN i C
  | (false, v) :: C => by
    show nth0 (addL (unitL v) (lineOf C).N) i = bv (Nat.beq i v) + negC i C
    rw [nth0_addL, nth0_unit, coefN i C]

theorem posC_zero (i : Nat) : forall C : Clause, (forall l, l ∈ C -> l.1 = true -> Nat.beq i l.2 = false) -> posC i C = 0
  | [], _ => rfl
  | (true, v) :: C, h => by
    show bv (Nat.beq i v) + posC i C = 0
    rw [h (true, v) (List.Mem.head _) rfl, posC_zero i C (fun l hl => h l (List.Mem.tail _ hl))]
    rfl
  | (false, _) :: C, h => posC_zero i C (fun l hl => h l (List.Mem.tail _ hl))

theorem negC_zero (i : Nat) : forall C : Clause, (forall l, l ∈ C -> l.1 = false -> Nat.beq i l.2 = false) -> negC i C = 0
  | [], _ => rfl
  | (true, _) :: C, h => negC_zero i C (fun l hl => h l (List.Mem.tail _ hl))
  | (false, v) :: C, h => by
    show bv (Nat.beq i v) + negC i C = 0
    rw [h (false, v) (List.Mem.head _) rfl, negC_zero i C (fun l hl => h l (List.Mem.tail _ hl))]
    rfl

theorem posC_pos (i : Nat) : forall C : Clause, (true, i) ∈ C -> 1 <= posC i C
  | [], h => by cases h
  | (true, v) :: C, h => by
    show 1 <= bv (Nat.beq i v) + posC i C
    cases h with
    | head => rw [Found.Pnp62.beq_refl]; exact Nat.le_add_right 1 _
    | tail _ h' => exact Nat.le_trans (posC_pos i C h') (Nat.le_add_left _ _)
  | (false, v) :: C, h => by
    cases h with
    | tail _ h' => exact posC_pos i C h'

theorem negC_pos (i : Nat) : forall C : Clause, (false, i) ∈ C -> 1 <= negC i C
  | [], h => by cases h
  | (false, v) :: C, h => by
    show 1 <= bv (Nat.beq i v) + negC i C
    cases h with
    | head => rw [Found.Pnp62.beq_refl]; exact Nat.le_add_right 1 _
    | tail _ h' => exact Nat.le_trans (negC_pos i C h') (Nat.le_add_left _ _)
  | (true, v) :: C, h => by
    cases h with
    | tail _ h' => exact negC_pos i C h'

theorem beq_big {i v m : Nat} (hv : v < m) (hi : m <= i) : Nat.beq i v = false :=
  Found.Pnp2.beq_false_of_ne i v (fun e => by rw [e] at hi; exact Nat.lt_irrefl v (Nat.lt_of_lt_of_le hv hi))

theorem posC_big (m i : Nat) (hi : m <= i) : forall C : Clause, VarsBelow m C -> posC i C = 0
  | [], _ => rfl
  | (true, v) :: C, h => by
    show bv (Nat.beq i v) + posC i C = 0
    rw [beq_big h.1 hi, posC_big m i hi C h.2]; rfl
  | (false, _) :: C, h => posC_big m i hi C h.2

theorem negC_big (m i : Nat) (hi : m <= i) : forall C : Clause, VarsBelow m C -> negC i C = 0
  | [], _ => rfl
  | (true, _) :: C, h => negC_big m i hi C h.2
  | (false, v) :: C, h => by
    show bv (Nat.beq i v) + negC i C = 0
    rw [beq_big h.1 hi, negC_big m i hi C h.2]; rfl

/-- The A-line test below M. -/
def isAt (M : Nat) (Q R : Nat -> Bool) (L : Line) : Bool :=
  allI (fun i => ((!(R i)) || Nat.beq (nth0 L.P i) 0) && (Q i || Nat.beq (nth0 L.N i) 0)) M

theorem isAt_P (M : Nat) (Q R : Nat -> Bool) (L : Line) (h : isAt M Q R L = true) (i : Nat) (hi : i < M)
    (hR : R i = true) : nth0 L.P i = 0 := by
  have t := Found.Pnp62.and_l (allI_true _ M h i hi)
  rw [hR] at t
  exact Found.Pnp2.beq_eq _ _ t

theorem isAt_N (M : Nat) (Q R : Nat -> Bool) (L : Line) (h : isAt M Q R L = true) (i : Nat) (hi : i < M)
    (hQ : Q i = false) : nth0 L.N i = 0 := by
  have t := Found.Pnp62.and_r (allI_true _ M h i hi)
  rw [hQ] at t
  exact Found.Pnp2.beq_eq _ _ t

theorem allI_false (g : Nat -> Bool) (i : Nat) (hg : g i = false) : forall M, i < M -> allI g M = false
  | 0, h => absurd h (Nat.not_lt_zero i)
  | M + 1, h => by
    show (allI g M && g M) = false
    cases Nat.lt_or_ge i M with
    | inl l => rw [allI_false g i hg M l]; rfl
    | inr r =>
      have e : i = M := Nat.le_antisymm (Nat.le_of_lt_succ h) r
      rw [<- e, hg]
      cases allI g i <;> rfl

theorem pos_ne_zero {x : Nat} (h : 1 <= x) : Nat.beq x 0 = false :=
  Found.Pnp2.beq_false_of_ne x 0 (fun e => by rw [e] at h; exact Nat.not_succ_le_zero 0 h)

theorem isAt_falseP (M : Nat) (Q R : Nat -> Bool) (L : Line) (i : Nat) (hi : i < M) (hR : R i = true)
    (hp : 1 <= nth0 L.P i) : isAt M Q R L = false := by
  refine allI_false _ i ?_ M hi
  show (((!(R i)) || Nat.beq (nth0 L.P i) 0) && (Q i || Nat.beq (nth0 L.N i) 0)) = false
  rw [hR, pos_ne_zero hp]; rfl

theorem isAt_falseN (M : Nat) (Q R : Nat -> Bool) (L : Line) (i : Nat) (hi : i < M) (hQ : Q i = false)
    (hn : 1 <= nth0 L.N i) : isAt M Q R L = false := by
  refine allI_false _ i ?_ M hi
  show (((!(R i)) || Nat.beq (nth0 L.P i) 0) && (Q i || Nat.beq (nth0 L.N i) 0)) = false
  rw [hQ, pos_ne_zero hn]
  cases ((!(R i)) || Nat.beq (nth0 L.P i) 0) <;> rfl

end Found.Pnp110

#print axioms Found.Pnp110.coefP
#print axioms Found.Pnp110.coefN
#print axioms Found.Pnp110.posC_zero
#print axioms Found.Pnp110.negC_zero
#print axioms Found.Pnp110.posC_pos
#print axioms Found.Pnp110.negC_pos
#print axioms Found.Pnp110.beq_big
#print axioms Found.Pnp110.posC_big
#print axioms Found.Pnp110.negC_big
#print axioms Found.Pnp110.isAt_P
#print axioms Found.Pnp110.isAt_N
#print axioms Found.Pnp110.allI_false
#print axioms Found.Pnp110.pos_ne_zero
#print axioms Found.Pnp110.isAt_falseP
#print axioms Found.Pnp110.isAt_falseN
