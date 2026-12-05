/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 228. found/Pnp228 -- Nechiporuk's method, part 1: subfunctions of a formula on a
  block are described by few unary labels (O1 route, formulas over the full binary basis).

    * Fb, evb, lvb: formulas whose gates are arbitrary two-input Boolean functions;
    * Y : Nat -> Bool marks a block of variables; lY counts the leaves in the block;
    * mixY Y y s: the block variables from y, the others from s;
    * uF, labsC, slC, Ec: every maximal path with one child free of block variables computes one
      of the four unary functions; the labels of these paths (labs, of length slC + 1, which
      does not depend on s) determine the subfunction:
        evb (mixY Y y s) F = Ef Y F (labs Y s F) y;
    * slC_le: slC + 2 <= 2 lY, so at most 2 lY labels.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp227

namespace Found.Pnp228

open Found.Owf2 (bv)

inductive Fb where
  | var : Nat -> Fb
  | cst : Bool -> Fb
  | gate : (Bool -> Bool -> Bool) -> Fb -> Fb -> Fb

def evb (a : Nat -> Bool) : Fb -> Bool
  | .var i => a i
  | .cst b => b
  | .gate op A B => op (evb a A) (evb a B)

def lvb : Fb -> Nat
  | .var _ => 1
  | .cst _ => 0
  | .gate _ A B => lvb A + lvb B

def lY (Y : Nat -> Bool) : Fb -> Nat
  | .var i => bv (Y i)
  | .cst _ => 0
  | .gate _ A B => lY Y A + lY Y B

def hasY (Y : Nat -> Bool) : Fb -> Bool
  | .var i => Y i
  | .cst _ => false
  | .gate _ A B => hasY Y A || hasY Y B

def mixY (Y : Nat -> Bool) (y s : Nat -> Bool) (i : Nat) : Bool := cond (Y i) (y i) (s i)

/-! ## Unary labels -/

abbrev U := Bool × Bool

def app (u : U) (x : Bool) : Bool := cond x u.2 u.1

def idU : U := (false, true)

def cmp1 (op : Bool -> Bool -> Bool) (u : U) (c : Bool) : U := (op (app u false) c, op (app u true) c)

def cmp2 (op : Bool -> Bool -> Bool) (c : Bool) (u : U) : U := (op c (app u false), op c (app u true))

theorem app_cmp1 (op : Bool -> Bool -> Bool) (u : U) (c x : Bool) : app (cmp1 op u c) x = op (app u x) c := by
  cases x <;> rfl

theorem app_cmp2 (op : Bool -> Bool -> Bool) (c : Bool) (u : U) (x : Bool) : app (cmp2 op c u) x = op c (app u x) := by
  cases x <;> rfl

theorem app_id (x : Bool) : app idU x = x := by cases x <;> rfl

def uF (Y : Nat -> Bool) (s : Nat -> Bool) : Fb -> U
  | .var _ => idU
  | .cst _ => idU
  | .gate op A B => cond (hasY Y A) (cond (hasY Y B) idU (cmp1 op (uF Y s A) (evb s B)))
      (cond (hasY Y B) (cmp2 op (evb s A) (uF Y s B)) idU)

def labsC (Y : Nat -> Bool) (s : Nat -> Bool) : Fb -> List U
  | .var _ => []
  | .cst _ => []
  | .gate _ A B => cond (hasY Y A) (cond (hasY Y B) (uF Y s A :: (labsC Y s A ++ (uF Y s B :: labsC Y s B))) (labsC Y s A))
      (cond (hasY Y B) (labsC Y s B) [])

def slC (Y : Nat -> Bool) : Fb -> Nat
  | .var _ => 0
  | .cst _ => 0
  | .gate _ A B => cond (hasY Y A) (cond (hasY Y B) (slC Y A + slC Y B + 2) (slC Y A)) (cond (hasY Y B) (slC Y B) 0)

/-! ## Lists -/

def hdU : List U -> U
  | [] => idU
  | u :: _ => u

def tlL : List U -> List U
  | [] => []
  | _ :: l => l

def tkL : Nat -> List U -> List U
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, u :: l => u :: tkL n l

def drL : Nat -> List U -> List U
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => drL n l

theorem tk_app : forall (l1 l2 : List U), tkL l1.length (l1 ++ l2) = l1
  | [], l2 => by
    show tkL 0 l2 = []
    cases l2 <;> rfl
  | u :: l1, l2 => congrArg (u :: ·) (tk_app l1 l2)

theorem dr_app : forall (l1 l2 : List U), drL l1.length (l1 ++ l2) = l2
  | [], _ => rfl
  | _ :: l1, l2 => dr_app l1 l2

def Ec (Y : Nat -> Bool) : Fb -> List U -> (Nat -> Bool) -> Bool
  | .var i, _, y => y i
  | .cst b, _, _ => b
  | .gate op A B, l, y => cond (hasY Y A)
      (cond (hasY Y B)
        (op (app (hdU l) (Ec Y A (tkL (slC Y A) (tlL l)) y))
            (app (hdU (drL (slC Y A) (tlL l))) (Ec Y B (tlL (drL (slC Y A) (tlL l))) y)))
        (Ec Y A l y))
      (cond (hasY Y B) (Ec Y B l y) false)

def labs (Y : Nat -> Bool) (s : Nat -> Bool) (F : Fb) : List U := uF Y s F :: labsC Y s F

def Ef (Y : Nat -> Bool) (F : Fb) (l : List U) (y : Nat -> Bool) : Bool := app (hdU l) (Ec Y F (tlL l) y)

/-! ## The representation -/

theorem noY (Y : Nat -> Bool) (y s : Nat -> Bool) : forall F : Fb, hasY Y F = false -> evb (mixY Y y s) F = evb s F
  | .var i, h => by
    show cond (Y i) (y i) (s i) = s i
    have h' : Y i = false := h
    rw [h']
    rfl
  | .cst _, _ => rfl
  | .gate op A B, h => by
    have h' : (hasY Y A || hasY Y B) = false := h
    cases ha : hasY Y A with
    | true => rw [ha] at h'; exact Bool.noConfusion h'
    | false =>
      rw [ha] at h'
      show op (evb (mixY Y y s) A) (evb (mixY Y y s) B) = op (evb s A) (evb s B)
      rw [noY Y y s A ha, noY Y y s B h']

theorem len_labsC (Y : Nat -> Bool) (s : Nat -> Bool) : forall F : Fb, (labsC Y s F).length = slC Y F
  | .var _ => rfl
  | .cst _ => rfl
  | .gate _ A B => by
    show (cond (hasY Y A) (cond (hasY Y B) (uF Y s A :: (labsC Y s A ++ (uF Y s B :: labsC Y s B))) (labsC Y s A))
      (cond (hasY Y B) (labsC Y s B) [])).length =
      cond (hasY Y A) (cond (hasY Y B) (slC Y A + slC Y B + 2) (slC Y A)) (cond (hasY Y B) (slC Y B) 0)
    cases hasY Y A <;> cases hasY Y B
    · rfl
    · exact len_labsC Y s B
    · exact len_labsC Y s A
    · show (labsC Y s A ++ (uF Y s B :: labsC Y s B)).length + 1 = slC Y A + slC Y B + 2
      rw [Found.Pnp192.len_app, len_labsC Y s A]
      show slC Y A + ((labsC Y s B).length + 1) + 1 = slC Y A + slC Y B + 2
      rw [len_labsC Y s B]
      lib_nat

theorem rep_core (Y : Nat -> Bool) (y s : Nat -> Bool) : forall F : Fb, hasY Y F = true ->
    evb (mixY Y y s) F = app (uF Y s F) (Ec Y F (labsC Y s F) y)
  | .var i, h => by
    show cond (Y i) (y i) (s i) = app idU (y i)
    have h' : Y i = true := h
    rw [h', app_id]
    rfl
  | .cst _, h => Bool.noConfusion h
  | .gate op A B, h => by
    have h' : (hasY Y A || hasY Y B) = true := h
    show op (evb (mixY Y y s) A) (evb (mixY Y y s) B) =
      app (cond (hasY Y A) (cond (hasY Y B) idU (cmp1 op (uF Y s A) (evb s B)))
        (cond (hasY Y B) (cmp2 op (evb s A) (uF Y s B)) idU))
      (Ec Y (.gate op A B) (cond (hasY Y A) (cond (hasY Y B) (uF Y s A :: (labsC Y s A ++ (uF Y s B :: labsC Y s B))) (labsC Y s A))
        (cond (hasY Y B) (labsC Y s B) [])) y)
    cases ha : hasY Y A with
    | true =>
      cases hb : hasY Y B with
      | true =>
        show op (evb (mixY Y y s) A) (evb (mixY Y y s) B) = app idU (cond (hasY Y A) (cond (hasY Y B)
          (op (app (hdU (uF Y s A :: (labsC Y s A ++ (uF Y s B :: labsC Y s B))))
            (Ec Y A (tkL (slC Y A) (tlL (uF Y s A :: (labsC Y s A ++ (uF Y s B :: labsC Y s B))))) y))
            (app (hdU (drL (slC Y A) (tlL (uF Y s A :: (labsC Y s A ++ (uF Y s B :: labsC Y s B))))))
              (Ec Y B (tlL (drL (slC Y A) (tlL (uF Y s A :: (labsC Y s A ++ (uF Y s B :: labsC Y s B)))))) y)))
          (Ec Y A _ y)) (cond (hasY Y B) (Ec Y B _ y) false))
        rw [ha, hb, app_id]
        show op (evb (mixY Y y s) A) (evb (mixY Y y s) B) =
          op (app (uF Y s A) (Ec Y A (tkL (slC Y A) (labsC Y s A ++ (uF Y s B :: labsC Y s B))) y))
            (app (hdU (drL (slC Y A) (labsC Y s A ++ (uF Y s B :: labsC Y s B))))
              (Ec Y B (tlL (drL (slC Y A) (labsC Y s A ++ (uF Y s B :: labsC Y s B)))) y))
        rw [← len_labsC Y s A, tk_app, dr_app, rep_core Y y s A ha, rep_core Y y s B hb]
        rfl
      | false =>
        show op (evb (mixY Y y s) A) (evb (mixY Y y s) B) = app (cmp1 op (uF Y s A) (evb s B))
          (cond (hasY Y A) (cond (hasY Y B) _ (Ec Y A (labsC Y s A) y)) (cond (hasY Y B) (Ec Y B (labsC Y s A) y) false))
        rw [ha, hb, app_cmp1, noY Y y s B hb, rep_core Y y s A ha]
        rfl
    | false =>
      cases hb : hasY Y B with
      | true =>
        show op (evb (mixY Y y s) A) (evb (mixY Y y s) B) = app (cmp2 op (evb s A) (uF Y s B))
          (cond (hasY Y A) (cond (hasY Y B) _ (Ec Y A (labsC Y s B) y)) (cond (hasY Y B) (Ec Y B (labsC Y s B) y) false))
        rw [ha, hb, app_cmp2, noY Y y s A ha, rep_core Y y s B hb]
        rfl
      | false =>
        rw [ha, hb] at h'
        exact Bool.noConfusion h'

/-- The subfunction on the block is determined by the labels. -/
theorem rep (Y : Nat -> Bool) (y s : Nat -> Bool) (F : Fb) (h : hasY Y F = true) :
    evb (mixY Y y s) F = Ef Y F (labs Y s F) y := rep_core Y y s F h

theorem len_labs (Y : Nat -> Bool) (s : Nat -> Bool) (F : Fb) : (labs Y s F).length = slC Y F + 1 :=
  congrArg (· + 1) (len_labsC Y s F)

theorem slC_le (Y : Nat -> Bool) : forall F : Fb, hasY Y F = true -> slC Y F + 2 <= 2 * lY Y F
  | .var i, h => by
    show 0 + 2 <= 2 * bv (Y i)
    have h' : Y i = true := h
    rw [h']
    exact Nat.le_refl 2
  | .cst _, h => Bool.noConfusion h
  | .gate _ A B, h => by
    have h' : (hasY Y A || hasY Y B) = true := h
    show cond (hasY Y A) (cond (hasY Y B) (slC Y A + slC Y B + 2) (slC Y A)) (cond (hasY Y B) (slC Y B) 0) + 2 <=
      2 * (lY Y A + lY Y B)
    cases ha : hasY Y A with
    | true =>
      cases hb : hasY Y B with
      | true =>
        have t := Nat.add_le_add (slC_le Y A ha) (slC_le Y B hb)
        exact Nat.le_trans (Nat.le_of_eq (by show slC Y A + slC Y B + 2 + 2 = slC Y A + 2 + (slC Y B + 2); lib_nat))
          (Nat.le_trans t (Nat.le_of_eq (by lib_nat)))
      | false =>
        exact Nat.le_trans (slC_le Y A ha) (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))
    | false =>
      cases hb : hasY Y B with
      | true =>
        exact Nat.le_trans (slC_le Y B hb) (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _))
      | false =>
        rw [ha, hb] at h'
        exact Bool.noConfusion h'

theorem lY_le (Y : Nat -> Bool) : forall F : Fb, lY Y F <= lvb F
  | .var i => by
    show bv (Y i) <= 1
    cases Y i
    · exact Nat.zero_le 1
    · exact Nat.le_refl 1
  | .cst _ => Nat.le_refl 0
  | .gate _ A B => Nat.add_le_add (lY_le Y A) (lY_le Y B)

end Found.Pnp228

#print axioms Found.Pnp228.noY
#print axioms Found.Pnp228.len_labsC
#print axioms Found.Pnp228.rep
#print axioms Found.Pnp228.len_labs
#print axioms Found.Pnp228.slC_le
#print axioms Found.Pnp228.lY_le
