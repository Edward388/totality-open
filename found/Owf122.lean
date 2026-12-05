/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 122. found/Owf122 -- polynomial parameters meeting the conditions of piece 120.  With
  A = 2(n + n) + 1, Y = 8 A Dl, g = A j + ee + 1, R = 4 Dl, G = R g, L = G Y Y, d = 2 G Y and
  Lr = L g (Dl >= 1):
      2 L G <= d d,   L G <= Lr R,
      (2 (n + n)(G d + j L) + Lr + 4 ee + 3 + G d + j L) Dl <= L G.
  (Four quarters of L G: A G d Dl = L G / 4, A j L Dl <= L G / 4, Lr Dl = L G / 4 and
  (4 ee + 3) Dl <= L G / 4.)
    * pY, pg, pR, pG, pL, pd, pLr: the parameters;
    * cheb_ok, round_ok, part_ok: the three conditions; pred_succ: 1 <= x gives pred x + 1 = x.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf121

namespace Found.Owf122

def pA (n : Nat) : Nat := 2 * (n + n) + 1
def pY (n Dl : Nat) : Nat := 8 * (pA n * Dl)
def pg (n j ee : Nat) : Nat := pA n * j + ee + 1
def pR (Dl : Nat) : Nat := 4 * Dl
def pG (n j ee Dl : Nat) : Nat := pR Dl * pg n j ee
def pL (n j ee Dl : Nat) : Nat := pG n j ee Dl * pY n Dl * pY n Dl
def pd (n j ee Dl : Nat) : Nat := 2 * pG n j ee Dl * pY n Dl
def pLr (n j ee Dl : Nat) : Nat := pL n j ee Dl * pg n j ee

theorem pred_succ : forall x : Nat, 1 <= x -> Nat.pred x + 1 = x
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, _ => rfl

theorem cheb_ok (n j ee Dl : Nat) : 2 * pL n j ee Dl * pG n j ee Dl <= pd n j ee Dl * pd n j ee Dl := by
  unfold pL pd
  generalize pG n j ee Dl = G
  generalize pY n Dl = Y
  have e : 2 * G * Y * (2 * G * Y) = 2 * (G * Y * Y) * G + 2 * (G * Y * Y) * G := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem round_ok (n j ee Dl : Nat) : pL n j ee Dl * pG n j ee Dl <= pLr n j ee Dl * pR Dl := by
  unfold pLr pG
  generalize pL n j ee Dl = L
  generalize pR Dl = R
  generalize pg n j ee = g
  exact Nat.le_of_eq (by lib_nat)

theorem quarters (A Dl g j ee G Y : Nat) (hD : 1 <= Dl) (hY : Y = 8 * (A * Dl)) (hG : G = 4 * Dl * g)
    (hA : 1 <= A) (hg1 : A * j <= g) (hg2 : ee + 1 <= g) :
    A * (G * (2 * G * Y) + j * (G * Y * Y)) * Dl * 4 + G * Y * Y * g * Dl * 4 + (4 * ee + 3) * Dl * 4 <=
      4 * (G * Y * Y * G) := by
  have q1 : A * (G * (2 * G * Y)) * Dl * 4 = G * Y * Y * G := by
    have a1 : A * (G * (2 * G * Y)) * Dl * 4 = (8 * (A * Dl)) * (G * G * Y) := by lib_nat
    rw [a1, ← hY]
    lib_nat
  have q2 : A * (j * (G * Y * Y)) * Dl * 4 <= G * Y * Y * G := by
    have a1 : A * (j * (G * Y * Y)) * Dl * 4 = (G * Y * Y * (4 * Dl)) * (A * j) := by lib_nat
    have a2 : G * Y * Y * G = (G * Y * Y * (4 * Dl)) * g := by
      have a3 : (G * Y * Y * (4 * Dl)) * g = G * Y * Y * (4 * Dl * g) := by lib_nat
      rw [a3, ← hG]
    rw [a1, a2]
    exact Nat.mul_le_mul_left _ hg1
  have q3 : G * Y * Y * g * Dl * 4 = G * Y * Y * G := by
    have a1 : G * Y * Y * g * Dl * 4 = G * Y * Y * (4 * Dl * g) := by lib_nat
    rw [a1, ← hG]
  have q4 : (4 * ee + 3) * Dl * 4 <= G * Y * Y * G := by
    have hg : 1 <= g := Nat.le_trans (Nat.le_add_left 1 ee) hg2
    have b1 : (4 * ee + 3) * Dl * 4 <= 4 * G := by
      have c1 : (4 * ee + 3) * Dl * 4 <= (4 * (ee + 1)) * Dl * 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_succ 3) _))
      have c3 : (4 * (ee + 1)) * Dl * 4 = 4 * (4 * Dl) * (ee + 1) := by lib_nat
      have c4 : 4 * G = 4 * (4 * Dl) * g := by rw [hG]; lib_nat
      rw [c3] at c1
      rw [c4]
      exact Nat.le_trans c1 (Nat.mul_le_mul_left _ hg2)
    refine Nat.le_trans b1 ?_
    have hG1 : 1 <= G := by
      rw [hG]
      exact Found.Owf116.one_le_mul _ _ (Found.Owf116.one_le_mul _ _ (Nat.le_add_left 1 3) hD) hg
    have hY2 : 2 <= Y := by
      rw [hY]
      have h8 : 8 * 1 <= 8 * (A * Dl) := Nat.mul_le_mul_left 8 (Found.Owf116.one_le_mul _ _ hA hD)
      exact Nat.le_trans (Nat.le_add_left 2 6) h8
    have c5 : 4 * G <= Y * Y * G := Nat.mul_le_mul_right G (Nat.mul_le_mul hY2 hY2)
    have c6 : Y * Y * G <= G * Y * Y * G := by
      have a1 : G * Y * Y * G = G * (Y * Y * G) := by lib_nat
      rw [a1]
      exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hG1)
    exact Nat.le_trans c5 c6
  have sp : A * (G * (2 * G * Y) + j * (G * Y * Y)) * Dl * 4 =
      A * (G * (2 * G * Y)) * Dl * 4 + A * (j * (G * Y * Y)) * Dl * 4 := by lib_nat
  rw [sp, q1, q3]
  have e3 : 4 * (G * Y * Y * G) = G * Y * Y * G + G * Y * Y * G + G * Y * Y * G + G * Y * Y * G := by
    generalize G * Y * Y * G = Z
    lib_nat
  rw [e3]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left q2 _) (Nat.le_refl _)) q4

theorem part_ok (n j ee Dl : Nat) (hD : 1 <= Dl) :
    (2 * ((n + n) * (pG n j ee Dl * pd n j ee Dl + j * pL n j ee Dl)) + pLr n j ee Dl + 4 * ee + 3 +
        pG n j ee Dl * pd n j ee Dl + j * pL n j ee Dl) * Dl <= pL n j ee Dl * pG n j ee Dl := by
  refine Found.Owf10.mul_cancel_le 4 _ _ (Nat.le_add_left 1 3) ?_
  have hg1 : pA n * j <= pg n j ee := by
    unfold pg
    exact Nat.le_trans (Nat.le_add_right _ ee) (Nat.le_add_right _ 1)
  have hg2 : ee + 1 <= pg n j ee := by
    unfold pg
    rw [Nat.add_assoc]
    exact Nat.le_add_left _ _
  have hA : 1 <= pA n := Nat.le_add_left 1 _
  have eA : forall X : Nat, 2 * ((n + n) * X) + X = pA n * X := fun X => by unfold pA; lib_nat
  have hY : pY n Dl = 8 * (pA n * Dl) := rfl
  have hG : pG n j ee Dl = 4 * Dl * pg n j ee := rfl
  unfold pLr pL pd
  have q := quarters (pA n) Dl (pg n j ee) j ee (pG n j ee Dl) (pY n Dl) hD hY hG hA hg1 hg2
  generalize pG n j ee Dl = G at q ⊢
  generalize pY n Dl = Y at q ⊢
  generalize pg n j ee = g at q ⊢
  have e2 : 4 * ((2 * ((n + n) * (G * (2 * G * Y) + j * (G * Y * Y))) + G * Y * Y * g + 4 * ee + 3 +
        G * (2 * G * Y) + j * (G * Y * Y)) * Dl) =
      (2 * ((n + n) * (G * (2 * G * Y) + j * (G * Y * Y))) + (G * (2 * G * Y) + j * (G * Y * Y))) * Dl * 4 +
        G * Y * Y * g * Dl * 4 + (4 * ee + 3) * Dl * 4 := by
    generalize G * (2 * G * Y) = P
    generalize j * (G * Y * Y) = Q
    generalize G * Y * Y * g = Lr
    lib_nat
  rw [e2, eA]
  exact q

end Found.Owf122

#print axioms Found.Owf122.pred_succ
#print axioms Found.Owf122.cheb_ok
#print axioms Found.Owf122.round_ok
#print axioms Found.Owf122.quarters
#print axioms Found.Owf122.part_ok
