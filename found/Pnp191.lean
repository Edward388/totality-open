/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 191. found/Pnp191 -- truth tables of functions and formulas (first part of the
  Shannon--Riordan counting lemma O2).

    * asg x: the assignment of a bit list (false beyond its length); read_asg;
    * tt g n: the truth table of g on the bit lists of length n (in the order of allBits);
    * fT n p: the function with table p (halves of p for the first bit); tt_fT;
    * cut n F: the formula F with every variable from n on replaced by false; same gates, and
      the same value under asg x for x of length n; VarsLt n (cut n F).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp190
import found.Pnp17

namespace Found.Pnp191

open Found.Pnp1 (Fm ev gates read)
open Found.Pnp8 (allBits mapC)

def asg : List Bool -> Nat -> Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: x, i + 1 => asg x i

theorem read_shift (a : Nat -> Bool) : forall n k, read a (k + 1) n = read (fun i => a (i + 1)) k n
  | 0, _ => rfl
  | n + 1, k => by
    show a (k + 1) :: read a (k + 1 + 1) n = a (k + 1) :: read (fun i => a (i + 1)) (k + 1) n
    rw [read_shift a n (k + 1)]

theorem read_asg : forall x : List Bool, read (asg x) 0 x.length = x
  | [] => rfl
  | b :: x => by
    show asg (b :: x) 0 :: read (asg (b :: x)) (0 + 1) x.length = b :: x
    rw [read_shift]
    exact congrArg (List.cons b) (read_asg x)

theorem asg_ge : forall (x : List Bool) (i : Nat), x.length <= i -> asg x i = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: x, i + 1, h => asg_ge x i (Nat.le_of_succ_le_succ h)

def mapB (g : List Bool -> Bool) : List (List Bool) -> List Bool
  | [] => []
  | x :: A => g x :: mapB g A

theorem mapB_app (g : List Bool -> Bool) (B : List (List Bool)) : forall A, mapB g (A ++ B) = mapB g A ++ mapB g B
  | [] => rfl
  | x :: A => congrArg (List.cons (g x)) (mapB_app g B A)

theorem mapB_mapC (g : List Bool -> Bool) (b : Bool) : forall A, mapB g (mapC b A) = mapB (fun x => g (b :: x)) A
  | [] => rfl
  | x :: A => congrArg (List.cons (g (b :: x))) (mapB_mapC g b A)

theorem mapB_congr (g h : List Bool -> Bool) (e : forall x, g x = h x) : forall A, mapB g A = mapB h A
  | [] => rfl
  | x :: A => by
    show g x :: mapB g A = h x :: mapB h A
    rw [e x, mapB_congr g h e A]

/-- The truth table. -/
def tt (g : List Bool -> Bool) (n : Nat) : List Bool := mapB g (allBits n)

def takeN : Nat -> List Bool -> List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, b :: p => b :: takeN k p

def dropN : Nat -> List Bool -> List Bool
  | 0, p => p
  | _ + 1, [] => []
  | k + 1, _ :: p => dropN k p

theorem take_drop : forall (k : Nat) (p : List Bool), takeN k p ++ dropN k p = p
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, b :: p => congrArg (List.cons b) (take_drop k p)

theorem len_take : forall (k : Nat) (p : List Bool), k <= p.length -> (takeN k p).length = k
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, _ :: p, h => congrArg Nat.succ (len_take k p (Nat.le_of_succ_le_succ h))

theorem len_drop : forall (k : Nat) (p : List Bool), k <= p.length -> k + (dropN k p).length = p.length
  | 0, _, _ => Nat.zero_add _
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, _ :: p, h => by
    show k + 1 + (dropN k p).length = p.length + 1
    rw [Nat.add_right_comm, len_drop k p (Nat.le_of_succ_le_succ h)]

theorem add_cancel : forall (a b c : Nat), a + b = a + c -> b = c
  | 0, b, c, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact add_cancel a b c (Nat.succ.inj h)

def headB : List Bool -> Bool
  | [] => false
  | b :: _ => b

/-- The function with truth table p. -/
def fT : Nat -> List Bool -> List Bool -> Bool
  | 0, p, _ => headB p
  | _ + 1, _, [] => false
  | n + 1, p, b :: x => fT n (cond b (dropN (Found.Pnp9.pow2 n) p) (takeN (Found.Pnp9.pow2 n) p)) x

theorem tt_fT : forall (n : Nat) (p : List Bool), p.length = Found.Pnp9.pow2 n -> tt (fT n p) n = p
  | 0, p, h => by
    cases p with
    | nil => exact Nat.noConfusion h
    | cons b q =>
      cases q with
      | nil => rfl
      | cons c r => exact Nat.noConfusion (Nat.succ.inj h)
  | n + 1, p, h => by
    have hk : Found.Pnp9.pow2 n <= p.length := by
      rw [h]
      exact Nat.le_add_right _ _
    have h1 : (takeN (Found.Pnp9.pow2 n) p).length = Found.Pnp9.pow2 n := len_take _ p hk
    have h2 : (dropN (Found.Pnp9.pow2 n) p).length = Found.Pnp9.pow2 n := by
      have t0 := len_drop _ p hk
      rw [h] at t0
      exact add_cancel _ _ _ t0
    show mapB (fT (n + 1) p) (mapC false (allBits n) ++ mapC true (allBits n)) = p
    rw [mapB_app, mapB_mapC, mapB_mapC]
    have e1 : mapB (fun x => fT (n + 1) p (false :: x)) (allBits n) = takeN (Found.Pnp9.pow2 n) p :=
      tt_fT n _ h1
    have e2 : mapB (fun x => fT (n + 1) p (true :: x)) (allBits n) = dropN (Found.Pnp9.pow2 n) p :=
      tt_fT n _ h2
    rw [e1, e2, take_drop]

/-- Replace the variables from n on by false. -/
def cut (n : Nat) : Fm -> Fm
  | .var i => cond (Nat.blt i n) (.var i) (.cst false)
  | .cst b => .cst b
  | .neg f => .neg (cut n f)
  | .and f g => .and (cut n f) (cut n g)
  | .or f g => .or (cut n f) (cut n g)

theorem gates_cut (n : Nat) : forall F : Fm, gates (cut n F) = gates F
  | .var i => by
    show gates (cond (Nat.blt i n) (.var i) (.cst false)) = 0
    cases Nat.blt i n <;> rfl
  | .cst _ => rfl
  | .neg f => gates_cut n f
  | .and f g => by
    show gates (cut n f) + gates (cut n g) + 1 = gates f + gates g + 1
    rw [gates_cut n f, gates_cut n g]
  | .or f g => by
    show gates (cut n f) + gates (cut n g) + 1 = gates f + gates g + 1
    rw [gates_cut n f, gates_cut n g]

theorem ev_cut (x : List Bool) : forall F : Fm, ev (asg x) (cut x.length F) = ev (asg x) F
  | .var i => by
    show ev (asg x) (cond (Nat.blt i x.length) (.var i) (.cst false)) = asg x i
    cases e : Nat.blt i x.length with
    | true => rfl
    | false =>
      have t : x.length <= i := by
        cases Nat.lt_or_ge i x.length with
        | inl lt =>
          have t : Nat.blt i x.length = true := Nat.ble_eq_true_of_le lt
          rw [t] at e
          exact Bool.noConfusion e
        | inr ge => exact ge
      exact (asg_ge x i t).symm
  | .cst _ => rfl
  | .neg f => by
    show (!(ev (asg x) (cut x.length f))) = !(ev (asg x) f)
    rw [ev_cut x f]
  | .and f g => by
    show (ev (asg x) (cut x.length f) && ev (asg x) (cut x.length g)) = (ev (asg x) f && ev (asg x) g)
    rw [ev_cut x f, ev_cut x g]
  | .or f g => by
    show (ev (asg x) (cut x.length f) || ev (asg x) (cut x.length g)) = (ev (asg x) f || ev (asg x) g)
    rw [ev_cut x f, ev_cut x g]

/-- All variables below n. -/
def VarsLt (n : Nat) : Fm -> Prop
  | .var i => i < n
  | .cst _ => True
  | .neg f => VarsLt n f
  | .and f g => VarsLt n f /\ VarsLt n g
  | .or f g => VarsLt n f /\ VarsLt n g

theorem vars_cut (n : Nat) : forall F : Fm, VarsLt n (cut n F)
  | .var i => by
    show VarsLt n (cond (Nat.blt i n) (.var i) (.cst false))
    cases e : Nat.blt i n with
    | true => exact Nat.le_of_ble_eq_true e
    | false => exact True.intro
  | .cst _ => True.intro
  | .neg f => vars_cut n f
  | .and f g => And.intro (vars_cut n f) (vars_cut n g)
  | .or f g => And.intro (vars_cut n f) (vars_cut n g)

end Found.Pnp191

#print axioms Found.Pnp191.read_shift
#print axioms Found.Pnp191.read_asg
#print axioms Found.Pnp191.asg_ge
#print axioms Found.Pnp191.mapB_app
#print axioms Found.Pnp191.mapB_mapC
#print axioms Found.Pnp191.mapB_congr
#print axioms Found.Pnp191.take_drop
#print axioms Found.Pnp191.len_take
#print axioms Found.Pnp191.len_drop
#print axioms Found.Pnp191.add_cancel
#print axioms Found.Pnp191.tt_fT
#print axioms Found.Pnp191.gates_cut
#print axioms Found.Pnp191.ev_cut
#print axioms Found.Pnp191.vars_cut
