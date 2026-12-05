/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 107. found/Pnp107 -- partial values of lines and the arithmetic of the division
  step of the interpolant (proof complexity ladder, step 2: cutting planes; Pudlak 1997).

  vS m S l a is the part of the value of the coefficient list l on the variables selected by
  S. The interpolant splits each line into the part on the private variables of A (S = Q) and
  the rest. Proved:
    * vS_add, vS_mul, vS_nil, vS_unit_le, vS_unit_zero, val_split: partial values;
    * coef_vS: the coefficient identity of a division step holds on every part;
    * coreA, divA: the A-side invariant survives floor division of the interpolant;
    * coreB, divB: the B-side invariant survives it, with the rounded constant.
  Sums are rearranged with Pnp106.sL_perm. Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp106

namespace Found.Pnp107

open Found.Pnp65 (bv)
open Found.Pnp95 (sumI)
open Found.Pnp97 (sumI_add sumI_ext sumI_zero zero_mul')
open Found.Pnp98 (mul_add' add_mul' mul_le_r)
open Found.Pnp99 (add_cancel_r' mul_le_l' mul_assoc')
open Found.Pnp101 (add_cancel_l')
open Found.Pnp102 (nth0 addL mulL unitL val nth0_addL nth0_mulL nth0_unit mul_sumI sumI_le_one)
open Found.Pnp106 (sL sL_app sL_cons sL_perm)

def vS (m : Nat) (S : Nat -> Bool) (l : List Nat) (a : Nat -> Bool) : Nat :=
  sumI (fun i => bv (S i) * (nth0 l i * bv (a i))) m

theorem vS_add (m : Nat) (S : Nat -> Bool) (l l' : List Nat) (a : Nat -> Bool) :
    vS m S (addL l l') a = vS m S l a + vS m S l' a := by
  show sumI _ m = sumI _ m + sumI _ m
  rw [<- sumI_add]
  refine sumI_ext _ _ ?_ m
  intro i
  show bv (S i) * (nth0 (addL l l') i * bv (a i)) = bv (S i) * (nth0 l i * bv (a i)) + bv (S i) * (nth0 l' i * bv (a i))
  rw [nth0_addL, add_mul', mul_add']

theorem vS_mul (m : Nat) (S : Nat -> Bool) (k : Nat) (l : List Nat) (a : Nat -> Bool) :
    vS m S (mulL k l) a = k * vS m S l a := by
  show sumI _ m = k * sumI _ m
  rw [mul_sumI]
  refine sumI_ext _ _ ?_ m
  intro i
  show bv (S i) * (nth0 (mulL k l) i * bv (a i)) = k * (bv (S i) * (nth0 l i * bv (a i)))
  rw [nth0_mulL, mul_assoc', <- mul_assoc', Nat.mul_comm (bv (S i)) k, mul_assoc']

theorem vS_nil (m : Nat) (S : Nat -> Bool) (a : Nat -> Bool) : vS m S [] a = 0 := by
  show sumI (fun i => bv (S i) * (0 * bv (a i))) m = 0
  rw [sumI_ext _ (fun _ => 0) (fun i => by rw [zero_mul']; rfl) m]
  exact sumI_zero m

theorem bv_le1 (b : Bool) : bv b <= 1 := by cases b <;> first | exact Nat.zero_le 1 | exact Nat.le_refl 1

theorem bv_mul_le1 (x y : Bool) : bv x * bv y <= 1 := by
  cases x
  · show 0 * bv y <= 1
    rw [zero_mul']; exact Nat.zero_le 1
  · show 1 * bv y <= 1
    rw [Nat.one_mul]; exact bv_le1 y

theorem vS_unit_le (m : Nat) (S : Nat -> Bool) (i : Nat) (a : Nat -> Bool) : vS m S (unitL i) a <= 1 := by
  refine sumI_le_one _ i ?_ ?_ m
  · show bv (S i) * (nth0 (unitL i) i * bv (a i)) <= 1
    rw [nth0_unit, Found.Pnp62.beq_refl]
    show bv (S i) * (1 * bv (a i)) <= 1
    rw [Nat.one_mul]
    exact bv_mul_le1 _ _
  · intro j hj
    show bv (S j) * (nth0 (unitL i) j * bv (a j)) = 0
    rw [nth0_unit, hj]
    show bv (S j) * (0 * bv (a j)) = 0
    rw [zero_mul']
    rfl

theorem vS_unit_zero (m : Nat) (S : Nat -> Bool) (i : Nat) (a : Nat -> Bool) (hS : S i = false) :
    vS m S (unitL i) a = 0 := by
  show sumI _ m = 0
  rw [sumI_ext _ (fun _ => 0) ?_ m]
  · exact sumI_zero m
  · intro j
    show bv (S j) * (nth0 (unitL i) j * bv (a j)) = 0
    rw [nth0_unit]
    cases e : Nat.beq j i with
    | false => show bv (S j) * (0 * bv (a j)) = 0; rw [zero_mul']; rfl
    | true =>
      rw [Found.Pnp2.beq_eq j i e, hS]
      exact zero_mul' _

theorem val_split (m : Nat) (S : Nat -> Bool) (l : List Nat) (a : Nat -> Bool) :
    val m l a = vS m S l a + vS m (fun i => !(S i)) l a := by
  show sumI _ m = sumI _ m + sumI _ m
  rw [<- sumI_add]
  refine sumI_ext _ _ ?_ m
  intro i
  show nth0 l i * bv (a i) = bv (S i) * (nth0 l i * bv (a i)) + bv (!(S i)) * (nth0 l i * bv (a i))
  cases S i
  · show nth0 l i * bv (a i) = 0 * (nth0 l i * bv (a i)) + 1 * (nth0 l i * bv (a i))
    rw [zero_mul', Nat.one_mul, Nat.zero_add]
  · show nth0 l i * bv (a i) = 1 * (nth0 l i * bv (a i)) + 0 * (nth0 l i * bv (a i))
    rw [zero_mul', Nat.one_mul]; rfl

theorem coef_vS (m c : Nat) (S : Nat -> Bool) (AP AN BP BN : List Nat) (a : Nat -> Bool)
    (h : forall i, nth0 AP i + c * nth0 BN i = nth0 AN i + c * nth0 BP i) :
    vS m S AP a + c * vS m S BN a = vS m S AN a + c * vS m S BP a := by
  rw [<- vS_mul, <- vS_mul, <- vS_add, <- vS_add]
  refine sumI_ext _ _ ?_ m
  intro i
  show bv (S i) * (nth0 (addL AP (mulL c BN)) i * bv (a i)) = bv (S i) * (nth0 (addL AN (mulL c BP)) i * bv (a i))
  rw [nth0_addL, nth0_addL, nth0_mulL, nth0_mulL, h i]

theorem coreA (x y U V E1 E2 Qc F : Nat) (t1 : x + Qc <= y + F) (ia : V + E2 <= U + E1) (cv : U + y = V + x)
    (zh : E1 + F < Qc + E2) : False := by
  have s := Nat.add_le_add t1 ia
  let env := nth0 [x, Qc, V, E2, y, F, U, E1]
  have p1 : sL env ([0, 1] ++ [2, 3]) = sL env ([2, 0] ++ [1, 3]) := sL_perm env 8 _ _ rfl rfl rfl
  have p2 : sL env ([4, 5] ++ [6, 7]) = sL env ([6, 4] ++ [7, 5]) := sL_perm env 8 _ _ rfl rfl rfl
  rw [sL_app, sL_app] at p1
  rw [sL_app, sL_app] at p2
  have s2 : (V + x) + (Qc + E2) <= (U + y) + (E1 + F) :=
    Nat.le_trans (Nat.le_of_eq p1.symm) (Nat.le_trans s (Nat.le_of_eq p2))
  rw [cv] at s2
  exact absurd (Nat.lt_of_lt_of_le zh (add_cancel_l' s2)) (Nat.lt_irrefl _)

/-- A side of the division step. -/
theorem divA (c' X Y U V E1 E2 q : Nat) (cv : U + (c' + 1) * Y = V + (c' + 1) * X) (ia : V + E2 <= U + E1)
    (zh : E1 + (c' + 1) * E2 < (c' + 1) * (q + 1) + E2) : Y + E2 <= X + q := by
  cases Nat.lt_or_ge (X + q) (Y + E2) with
  | inr r => exact r
  | inl l =>
    have t1 : (c' + 1) * X + (c' + 1) * (q + 1) <= (c' + 1) * Y + (c' + 1) * E2 := by
      rw [<- mul_add', <- mul_add']
      exact mul_le_l' l (c' + 1)
    exact (coreA _ _ U V E1 E2 _ _ t1 ia cv zh).elim

theorem coreB (x y D F Q G c U V e d E1 E2 : Nat) (H1 : x + (D + (F + c)) <= y + (G + Q)) (zl : Q + E2 <= E1 + F)
    (cst : G + (d + 1) <= D + (e + c)) (ib : V + (e + E1) <= U + (d + E2)) (cv : U + y = V + x) : False := by
  have s := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add H1 zl) cst) ib
  let env := nth0 [x, y, D, F, Q, G, c, U, V, e, d, E1, E2, 1]
  have p1 : sL env ((([0, 2, 3, 6] ++ [4, 12]) ++ [5, 10, 13]) ++ [8, 9, 11]) =
      sL env ([8, 0] ++ [13, 2, 3, 6, 4, 12, 5, 10, 9, 11]) := sL_perm env 14 _ _ rfl rfl rfl
  have p2 : sL env ((([1, 5, 4] ++ [11, 3]) ++ [2, 9, 6]) ++ [7, 10, 12]) =
      sL env ([7, 1] ++ [2, 3, 6, 4, 12, 5, 10, 9, 11]) := sL_perm env 14 _ _ rfl rfl rfl
  rw [sL_app, sL_app, sL_app, sL_app] at p1
  rw [sL_app, sL_app, sL_app, sL_app] at p2
  have s2 : (V + x) + sL env [13, 2, 3, 6, 4, 12, 5, 10, 9, 11] <= (U + y) + sL env [2, 3, 6, 4, 12, 5, 10, 9, 11] :=
    Nat.le_trans (Nat.le_of_eq p1.symm) (Nat.le_trans s (Nat.le_of_eq p2))
  rw [cv, sL_cons] at s2
  have s3 := add_cancel_l' s2
  have s4 : sL env [2, 3, 6, 4, 12, 5, 10, 9, 11] + 1 <= sL env [2, 3, 6, 4, 12, 5, 10, 9, 11] + 0 := by
    rw [Nat.add_comm _ 1]; exact s3
  exact Nat.not_succ_le_self _ s4

/-- B side of the division step. -/
theorem divB (c' X Y U V E1 E2 q d e d' e' : Nat) (cv : U + (c' + 1) * Y = V + (c' + 1) * X)
    (ib : V + e + E1 <= U + d + E2) (cst : (c' + 1) * e' + d + 1 <= (c' + 1) * d' + e + (c' + 1))
    (zl : (c' + 1) * q + E2 <= E1 + (c' + 1) * E2) : Y + e' + q <= X + d' + E2 := by
  cases Nat.lt_or_ge (X + d' + E2) (Y + e' + q) with
  | inr r => exact r
  | inl l =>
    have l' : X + (d' + (E2 + 1)) <= Y + (e' + q) := by
      rw [<- Nat.add_assoc, <- Nat.add_assoc, <- Nat.add_assoc]; exact l
    have t1 := mul_le_l' l' (c' + 1)
    rw [mul_add', mul_add', mul_add', Nat.mul_one, mul_add', mul_add'] at t1
    rw [Nat.add_assoc] at ib
    rw [Nat.add_assoc] at ib
    rw [Nat.add_assoc, Nat.add_assoc] at cst
    exact (coreB _ _ _ _ _ _ _ U V e d E1 E2 t1 zl cst ib cv).elim

end Found.Pnp107

#print axioms Found.Pnp107.vS_add
#print axioms Found.Pnp107.vS_mul
#print axioms Found.Pnp107.vS_nil
#print axioms Found.Pnp107.bv_le1
#print axioms Found.Pnp107.bv_mul_le1
#print axioms Found.Pnp107.vS_unit_le
#print axioms Found.Pnp107.vS_unit_zero
#print axioms Found.Pnp107.val_split
#print axioms Found.Pnp107.coef_vS
#print axioms Found.Pnp107.coreA
#print axioms Found.Pnp107.divA
#print axioms Found.Pnp107.coreB
#print axioms Found.Pnp107.divB
