/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 236. found/Pnp236 -- the Karchmer--Wigderson game (O1 route; formula depth equals
  the communication depth of finding a differing literal).

    * Pt: protocol trees -- Alice (holding x) or Bob (holding y) sends one bit, leaves name a
      literal (i, b); run, ptD (depth);
    * Solves A B P: for x in the list A and y in the list B the leaf reached has x_i = b and
      y_i = !b;
    * to_formula: a protocol solving the game for A and B gives a form of at most the same depth
      that is 1 on A and 0 on B (tf: empty sides become constants);
    * to_protocol: a form that is 1 on x and 0 on y leads its protocol tp to a differing literal;
    * kw: both directions, with depths preserved.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp235

namespace Found.Pnp236

open Found.Pnp212 (G evG lv)
open Found.Pnp235 (dG mx mx_le)

inductive Pt where
  | leaf : Nat -> Bool -> Pt
  | alice : ((Nat -> Bool) -> Bool) -> Pt -> Pt -> Pt
  | bob : ((Nat -> Bool) -> Bool) -> Pt -> Pt -> Pt

def run (x y : Nat -> Bool) : Pt -> Nat × Bool
  | .leaf i b => (i, b)
  | .alice m L R => cond (m x) (run x y R) (run x y L)
  | .bob m L R => cond (m y) (run x y R) (run x y L)

def ptD : Pt -> Nat
  | .leaf _ _ => 0
  | .alice _ L R => mx (ptD L) (ptD R) + 1
  | .bob _ L R => mx (ptD L) (ptD R) + 1

def Solves (A B : List (Nat -> Bool)) (P : Pt) : Prop :=
  forall x y, x ∈ A -> y ∈ B -> x (run x y P).1 = (run x y P).2 /\ y (run x y P).1 = !(run x y P).2

def isNil (A : List (Nat -> Bool)) : Bool :=
  match A with
  | [] => true
  | _ :: _ => false

def filt (m : (Nat -> Bool) -> Bool) : List (Nat -> Bool) -> List (Nat -> Bool)
  | [] => []
  | x :: A => cond (m x) (x :: filt m A) (filt m A)

theorem mem_filt (m : (Nat -> Bool) -> Bool) (x : Nat -> Bool) : forall A, x ∈ A -> m x = true -> x ∈ filt m A
  | [], h, _ => by cases h
  | z :: A, h, hm => by
    show x ∈ cond (m z) (z :: filt m A) (filt m A)
    cases h with
    | head => rw [hm]; exact List.Mem.head _
    | tail _ h2 =>
      cases m z
      · exact mem_filt m x A h2 hm
      · exact List.Mem.tail _ (mem_filt m x A h2 hm)

theorem filt_sub (m : (Nat -> Bool) -> Bool) (x : Nat -> Bool) : forall A, x ∈ filt m A -> x ∈ A
  | [], h => by cases h
  | z :: A, h => by
    have h' : x ∈ cond (m z) (z :: filt m A) (filt m A) := h
    cases e : m z with
    | false => rw [e] at h'; exact List.Mem.tail _ (filt_sub m x A h')
    | true =>
      rw [e] at h'
      cases h' with
      | head => exact List.Mem.head _
      | tail _ h2 => exact List.Mem.tail _ (filt_sub m x A h2)

/-- The formula built from a protocol for finite lists A and B. -/
def tf : Pt -> List (Nat -> Bool) -> List (Nat -> Bool) -> G
  | .leaf i b, A, B => cond (isNil B) (.cst true) (cond (isNil A) (.cst false) (.lit i b))
  | .alice m L R, A, B => .or (tf L (filt (fun x => !(m x)) A) B) (tf R (filt m A) B)
  | .bob m L R, A, B => .and (tf L A (filt (fun y => !(m y)) B)) (tf R A (filt m B))

theorem dG_tf : forall (P : Pt) (A B : List (Nat -> Bool)), dG (tf P A B) <= ptD P
  | .leaf i b, A, B => by
    show dG (cond (isNil B) (.cst true) (cond (isNil A) (.cst false) (.lit i b))) <= 0
    cases isNil B <;> cases isNil A <;> exact Nat.le_refl 0
  | .alice m L R, A, B => Nat.succ_le_succ (mx_le _ _ _
      (Nat.le_trans (dG_tf L _ B) (le_mx_l _ _)) (Nat.le_trans (dG_tf R _ B) (le_mx_r _ _)))
  | .bob m L R, A, B => Nat.succ_le_succ (mx_le _ _ _
      (Nat.le_trans (dG_tf L A _) (le_mx_l _ _)) (Nat.le_trans (dG_tf R A _) (le_mx_r _ _)))
where
  le_mx_l (a b : Nat) : a <= mx a b := by
    show a <= cond (Nat.ble a b) b a
    cases e : Nat.ble a b
    · exact Nat.le_refl a
    · exact Nat.le_of_ble_eq_true e
  le_mx_r (a b : Nat) : b <= mx a b := by
    show b <= cond (Nat.ble a b) b a
    cases e : Nat.ble a b
    · cases Nat.lt_or_ge b a with
      | inl l => exact Nat.le_of_lt l
      | inr g => rw [Nat.ble_eq_true_of_le g] at e; exact Bool.noConfusion e
    · exact Nat.le_refl b

theorem filt_prop (m : (Nat -> Bool) -> Bool) (x : Nat -> Bool) : forall A, x ∈ filt m A -> m x = true
  | [], h => by cases h
  | z :: A, h => by
    have h' : x ∈ cond (m z) (z :: filt m A) (filt m A) := h
    cases e : m z with
    | false => rw [e] at h'; exact filt_prop m x A h'
    | true =>
      rw [e] at h'
      cases h' with
      | head => exact e
      | tail _ h2 => exact filt_prop m x A h2

theorem lit_vals (x : Nat -> Bool) (i : Nat) (b : Bool) (h : x i = b) : evG x (.lit i b) = true := by
  show cond b (x i) (!(x i)) = true
  rw [h]
  cases b <;> rfl

theorem lit_vals0 (y : Nat -> Bool) (i : Nat) (b : Bool) (h : y i = !b) : evG y (.lit i b) = false := by
  show cond b (y i) (!(y i)) = false
  rw [h]
  cases b <;> rfl

theorem isNil_false (A : List (Nat -> Bool)) (x : Nat -> Bool) (h : x ∈ A) : isNil A = false := by
  cases A with
  | nil => cases h
  | cons _ _ => rfl

theorem head_mem (A : List (Nat -> Bool)) (h : isNil A = false) : Exists fun x => x ∈ A := by
  cases A with
  | nil => exact Bool.noConfusion h
  | cons x _ => exact Exists.intro x (List.Mem.head _)

/-- From a protocol to a formula of the same depth. -/
theorem to_formula : forall (P : Pt) (A B : List (Nat -> Bool)), Solves A B P ->
    (forall x, x ∈ A -> evG x (tf P A B) = true) /\ (forall y, y ∈ B -> evG y (tf P A B) = false)
  | .leaf i b, A, B, h => by
    refine And.intro (fun x hx => ?_) (fun y hy => ?_)
    · show evG x (cond (isNil B) (.cst true) (cond (isNil A) (.cst false) (.lit i b))) = true
      cases e : isNil B with
      | true => rfl
      | false =>
        rw [isNil_false A x hx]
        cases head_mem B e with
        | intro y hy => exact lit_vals x i b (h x y hx hy).1
    · show evG y (cond (isNil B) (.cst true) (cond (isNil A) (.cst false) (.lit i b))) = false
      rw [isNil_false B y hy]
      cases e : isNil A with
      | true => rfl
      | false =>
        cases head_mem A e with
        | intro x hx => exact lit_vals0 y i b (h x y hx hy).2
  | .alice m L R, A, B, h => by
    have hL := to_formula L (filt (fun x => !(m x)) A) B (fun x y hx hy => by
      have t := h x y (filt_sub _ x A hx) hy
      have u := filt_prop _ x A hx
      have e : m x = false := by
        revert u
        cases m x
        · intro _; rfl
        · intro u; exact Bool.noConfusion u
      have r : run x y (.alice m L R) = run x y L := by
        show cond (m x) (run x y R) (run x y L) = run x y L
        rw [e]
        rfl
      rw [r] at t
      exact t)
    have hR := to_formula R (filt m A) B (fun x y hx hy => by
      have t := h x y (filt_sub _ x A hx) hy
      have e : m x = true := filt_prop _ x A hx
      have r : run x y (.alice m L R) = run x y R := by
        show cond (m x) (run x y R) (run x y L) = run x y R
        rw [e]
        rfl
      rw [r] at t
      exact t)
    refine And.intro (fun x hx => ?_) (fun y hy => ?_)
    · show (evG x (tf L (filt (fun x => !(m x)) A) B) || evG x (tf R (filt m A) B)) = true
      cases e : m x with
      | true =>
        rw [hR.1 x (mem_filt m x A hx e)]
        cases evG x (tf L (filt (fun x => !(m x)) A) B) <;> rfl
      | false =>
        rw [hL.1 x (mem_filt _ x A hx (by show (!(m x)) = true; rw [e]; rfl))]
        rfl
    · show (evG y (tf L (filt (fun x => !(m x)) A) B) || evG y (tf R (filt m A) B)) = false
      rw [hL.2 y hy, hR.2 y hy]
      rfl
  | .bob m L R, A, B, h => by
    have hL := to_formula L A (filt (fun y => !(m y)) B) (fun x y hx hy => by
      have t := h x y hx (filt_sub _ y B hy)
      have u := filt_prop _ y B hy
      have e : m y = false := by
        revert u
        cases m y
        · intro _; rfl
        · intro u; exact Bool.noConfusion u
      have r : run x y (.bob m L R) = run x y L := by
        show cond (m y) (run x y R) (run x y L) = run x y L
        rw [e]
        rfl
      rw [r] at t
      exact t)
    have hR := to_formula R A (filt m B) (fun x y hx hy => by
      have t := h x y hx (filt_sub _ y B hy)
      have e : m y = true := filt_prop _ y B hy
      have r : run x y (.bob m L R) = run x y R := by
        show cond (m y) (run x y R) (run x y L) = run x y R
        rw [e]
        rfl
      rw [r] at t
      exact t)
    refine And.intro (fun x hx => ?_) (fun y hy => ?_)
    · show (evG x (tf L A (filt (fun y => !(m y)) B)) && evG x (tf R A (filt m B))) = true
      rw [hL.1 x hx, hR.1 x hx]
      rfl
    · show (evG y (tf L A (filt (fun y => !(m y)) B)) && evG y (tf R A (filt m B))) = false
      cases e : m y with
      | true =>
        rw [hR.2 y (mem_filt m y B hy e)]
        cases evG y (tf L A (filt (fun y => !(m y)) B)) <;> rfl
      | false =>
        rw [hL.2 y (mem_filt _ y B hy (by show (!(m y)) = true; rw [e]; rfl))]
        rfl

/-! ## From a formula to a protocol -/

def tp : G -> Pt
  | .lit i b => .leaf i b
  | .cst _ => .leaf 0 true
  | .and A B => .bob (fun y => evG y A) (tp A) (tp B)
  | .or A B => .alice (fun x => !(evG x A)) (tp A) (tp B)

theorem ptD_tp : forall F : G, ptD (tp F) = dG F
  | .lit _ _ => rfl
  | .cst _ => rfl
  | .and A B => by
    show mx (ptD (tp A)) (ptD (tp B)) + 1 = mx (dG A) (dG B) + 1
    rw [ptD_tp A, ptD_tp B]
  | .or A B => by
    show mx (ptD (tp A)) (ptD (tp B)) + 1 = mx (dG A) (dG B) + 1
    rw [ptD_tp A, ptD_tp B]

theorem and_t (a b : Bool) (h : (a && b) = true) : a = true /\ b = true := by
  cases a <;> cases b <;> first | exact And.intro rfl rfl | exact Bool.noConfusion h

theorem or_f (a b : Bool) (h : (a || b) = false) : a = false /\ b = false := by
  cases a <;> cases b <;> first | exact And.intro rfl rfl | exact Bool.noConfusion h

/-- A formula 1 on x and 0 on y leads the protocol to a literal true on x and false on y. -/
theorem to_protocol (x y : Nat -> Bool) : forall F : G, evG x F = true -> evG y F = false ->
    x (run x y (tp F)).1 = (run x y (tp F)).2 /\ y (run x y (tp F)).1 = !(run x y (tp F)).2
  | .lit i b, hx, hy => by
    have hx' : cond b (x i) (!(x i)) = true := hx
    have hy' : cond b (y i) (!(y i)) = false := hy
    show x i = b /\ y i = !b
    revert hx' hy'
    cases b <;> cases x i <;> cases y i <;> intro h1 h2 <;>
      first | exact And.intro rfl rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2
  | .cst c, hx, hy => by
    have hx' : c = true := hx
    have hy' : c = false := hy
    rw [hx'] at hy'
    exact Bool.noConfusion hy'
  | .and A B, hx, hy => by
    have ax := and_t _ _ hx
    show x (cond (evG y A) (run x y (tp B)) (run x y (tp A))).1 = (cond (evG y A) (run x y (tp B)) (run x y (tp A))).2 /\
      y (cond (evG y A) (run x y (tp B)) (run x y (tp A))).1 = !(cond (evG y A) (run x y (tp B)) (run x y (tp A))).2
    have hy' : (evG y A && evG y B) = false := hy
    cases e : evG y A with
    | true =>
      rw [e] at hy'
      exact to_protocol x y B ax.2 hy'
    | false => exact to_protocol x y A ax.1 e
  | .or A B, hx, hy => by
    have oy := or_f _ _ hy
    show x (cond (!(evG x A)) (run x y (tp B)) (run x y (tp A))).1 = (cond (!(evG x A)) (run x y (tp B)) (run x y (tp A))).2 /\
      y (cond (!(evG x A)) (run x y (tp B)) (run x y (tp A))).1 = !(cond (!(evG x A)) (run x y (tp B)) (run x y (tp A))).2
    have hx' : (evG x A || evG x B) = true := hx
    cases e : evG x A with
    | true => exact to_protocol x y A e oy.1
    | false =>
      rw [e] at hx'
      exact to_protocol x y B hx' oy.2

/-- Karchmer--Wigderson: separating forms of depth d and protocols of depth d go both ways. -/
theorem kw (A B : List (Nat -> Bool)) :
    (forall P : Pt, Solves A B P -> Exists fun F : G => dG F <= ptD P /\
      (forall x, x ∈ A -> evG x F = true) /\ (forall y, y ∈ B -> evG y F = false)) /\
    (forall F : G, (forall x, x ∈ A -> evG x F = true) -> (forall y, y ∈ B -> evG y F = false) ->
      Solves A B (tp F) /\ ptD (tp F) = dG F) :=
  And.intro
    (fun P h => Exists.intro (tf P A B) (And.intro (dG_tf P A B) (to_formula P A B h)))
    (fun F h1 h0 => And.intro (fun x y hx hy => to_protocol x y F (h1 x hx) (h0 y hy)) (ptD_tp F))

end Found.Pnp236

#print axioms Found.Pnp236.dG_tf
#print axioms Found.Pnp236.to_formula
#print axioms Found.Pnp236.to_protocol
#print axioms Found.Pnp236.kw
