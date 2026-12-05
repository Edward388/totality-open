/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 215. found/Pnp215 -- one step of Subbotovskaya's shrinkage (O1 route).

    * sumV, cntL: sums over a list V of variables; sum_cnt: if every variable of F occurs
      once in V, then the sum over V of cnt_i F is lv F;
    * exists_min, len_min, min2: a smallest term is at most the average;
    * cubic: m (f + f) + 3 L <= 2 m L gives f^2 m^3 <= L^2 (m - 1)^3;
    * step1: for a clean F whose variables occur once in V (|V| = q + 1) there is a variable
      i in V and a value c with lv (F|x_i=c)^2 (q+1)^3 <= lv F^2 q^3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp214
import lib.Semi

namespace Found.Pnp215

open Found.Owf2 (bv)
open Found.Owf10 (mul_cancel_le)
open Found.Owf3 (add_mul')
open Found.Pnp211 (one_mul1)
open Found.Pnp212 (G lv rst men cnt add4 or_intro_l or_intro_r)
open Found.Pnp213 (Cl beq_self)
open Found.Pnp214 (litI tri shrink1 rst_lit_self)

def sumV (f : Nat -> Nat) : List Nat -> Nat
  | [] => 0
  | i :: V => f i + sumV f V

def cntL (j : Nat) (V : List Nat) : Nat := sumV (fun i => bv (Nat.beq j i)) V

theorem sumV_add (f g : Nat -> Nat) : forall V : List Nat, sumV (fun i => f i + g i) V = sumV f V + sumV g V
  | [] => rfl
  | i :: V => by
    show (f i + g i) + sumV (fun i => f i + g i) V = (f i + sumV f V) + (g i + sumV g V)
    rw [sumV_add f g V, add4]

theorem sumV_zero : forall V : List Nat, sumV (fun _ => 0) V = 0
  | [] => rfl
  | _ :: V => by
    show 0 + sumV (fun _ => 0) V = 0
    rw [sumV_zero V]

theorem sumV_le (f g : Nat -> Nat) : forall V : List Nat, (forall i, i ∈ V -> f i <= g i) -> sumV f V <= sumV g V
  | [], _ => Nat.le_refl 0
  | i :: V, h => Nat.add_le_add (h i (List.Mem.head V)) (sumV_le f g V (fun j hj => h j (List.Mem.tail i hj)))

theorem sumV_const (c : Nat) : forall V : List Nat, sumV (fun _ => c) V = V.length * c
  | [] => (Nat.zero_mul c).symm
  | _ :: V => by
    show c + sumV (fun _ => c) V = (V.length + 1) * c
    rw [sumV_const c V, add_mul', one_mul1, Nat.add_comm]

theorem sumV_tri (h : Nat -> Nat) (V : List Nat) : sumV (fun i => tri (h i)) V = tri (sumV h V) := by
  show sumV (fun i => h i + h i + h i) V = sumV h V + sumV h V + sumV h V
  rw [sumV_add (fun i => h i + h i) h, sumV_add h h]

theorem sum_cnt (V : List Nat) : forall F : G, (forall j, men j F = true -> cntL j V = 1) ->
    sumV (fun i => cnt i F) V = lv F
  | .lit j _, h => h j (beq_self j)
  | .cst _, _ => sumV_zero V
  | .and A B, h => by
    show sumV (fun i => cnt i A + cnt i B) V = lv A + lv B
    rw [sumV_add, sum_cnt V A (fun j t => h j (or_intro_l _ _ t)), sum_cnt V B (fun j t => h j (or_intro_r _ _ t))]
  | .or A B, h => by
    show sumV (fun i => cnt i A + cnt i B) V = lv A + lv B
    rw [sumV_add, sum_cnt V A (fun j t => h j (or_intro_l _ _ t)), sum_cnt V B (fun j t => h j (or_intro_r _ _ t))]

theorem mem_of_cnt (j : Nat) : forall V : List Nat, 1 <= cntL j V -> j ∈ V
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | i :: V, h => by
    have h' : 1 <= bv (Nat.beq j i) + cntL j V := h
    cases e : Nat.beq j i with
    | true =>
      rw [Found.Pnp2.beq_eq j i e]
      exact List.Mem.head V
    | false =>
      rw [e] at h'
      exact List.Mem.tail i (mem_of_cnt j V (Nat.le_trans h' (Nat.le_of_eq (Nat.zero_add _))))

/-! ## Minimum below the average -/

theorem exists_min (g : Nat -> Nat) : forall (W : List Nat) (v : Nat),
    Exists fun i => i ∈ v :: W /\ forall x, x ∈ v :: W -> g i <= g x
  | [], v => Exists.intro v (And.intro (List.Mem.head []) (fun x hx => by
      cases hx with
      | head => exact Nat.le_refl _
      | tail _ h => cases h))
  | w :: W, v => by
    cases exists_min g W w with
    | intro i' hi =>
      cases Nat.le_total (g v) (g i') with
      | inl h =>
        refine Exists.intro v (And.intro (List.Mem.head _) (fun x hx => ?_))
        cases hx with
        | head => exact Nat.le_refl _
        | tail _ h2 => exact Nat.le_trans h (hi.2 x h2)
      | inr h =>
        refine Exists.intro i' (And.intro (List.Mem.tail v hi.1) (fun x hx => ?_))
        cases hx with
        | head => exact h
        | tail _ h2 => exact hi.2 x h2

theorem len_min (g : Nat -> Nat) (i : Nat) : forall V : List Nat, (forall x, x ∈ V -> g i <= g x) ->
    V.length * g i <= sumV g V
  | [], _ => Nat.le_of_eq (Nat.zero_mul _)
  | x :: V, h => by
    show (V.length + 1) * g i <= g x + sumV g V
    rw [add_mul', one_mul1, Nat.add_comm]
    exact Nat.add_le_add (h x (List.Mem.head V)) (len_min g i V (fun y hy => h y (List.Mem.tail x hy)))

theorem min2 (f : Bool -> Nat) : Exists fun c => f c + f c <= f false + f true := by
  cases Nat.le_total (f false) (f true) with
  | inl h => exact Exists.intro false (Nat.add_le_add_left h _)
  | inr h => exact Exists.intro true (Nat.add_le_add_right h _)

/-! ## The cubic estimate -/

theorem add_cancel_r (a b : Nat) : forall c, a + c <= b + c -> a <= b
  | 0, h => h
  | c + 1, h => add_cancel_r a b c (Nat.le_of_succ_le_succ h)

theorem cubic (q f L : Nat) (h : (q + 1) * (f + f) + (L + L + L) <= (q + 1) * (L + L)) :
    f * f * ((q + 1) * (q + 1) * (q + 1)) <= L * L * (q * q * q) := by
  cases q with
  | zero =>
    cases f with
    | zero =>
      exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.zero_le _)
    | succ k =>
      exfalso
      have e1 : (0 + 1) * (k + 1 + (k + 1)) + (L + L + L) = (L + L) + (k + 1 + (k + 1 + L)) := by lib_nat
      have e2 : (0 + 1) * (L + L) = (L + L) + 0 := by lib_nat
      rw [e1, e2] at h
      have h2 := Found.Owf3.add_cancel_le _ _ _ h
      exact Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right (k + 1) _) h2)
  | succ r =>
    have e1 : (r + 1 + 1) * (L + L) = (2 * r + 1) * L + (L + L + L) := by lib_nat
    rw [e1] at h
    have hY : (r + 1 + 1) * (f + f) <= (2 * r + 1) * L := add_cancel_r _ _ _ h
    have h2 : (r + 1 + 1) * (f + f) * ((r + 1 + 1) * (f + f)) * (r + 1 + 1) <=
        (2 * r + 1) * L * ((2 * r + 1) * L) * (r + 1 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hY hY)
    have e2 : (r + 1 + 1) * (f + f) * ((r + 1 + 1) * (f + f)) * (r + 1 + 1) =
        4 * (f * f * ((r + 1 + 1) * (r + 1 + 1) * (r + 1 + 1))) := by lib_nat
    have e3 : (2 * r + 1) * L * ((2 * r + 1) * L) * (r + 1 + 1) + (3 * r + 2) * (L * L) =
        4 * (L * L * ((r + 1) * (r + 1) * (r + 1))) := by lib_nat
    rw [e2] at h2
    have h3 := Nat.le_trans h2 (Nat.le_trans (Nat.le_add_right _ ((3 * r + 2) * (L * L))) (Nat.le_of_eq e3))
    exact mul_cancel_le 4 _ _ (Nat.succ_le_succ (Nat.zero_le 3)) h3

/-! ## One step -/

theorem stepG (F : G) (hC : Cl F) (hflag : forall i, litI i F = false) (V : List Nat) (q : Nat)
    (hlen : V.length = q + 1) (hV : forall j, men j F = true -> cntL j V = 1) :
    Exists fun i => Exists fun c => i ∈ V /\
      lv (rst i c F) * lv (rst i c F) * ((q + 1) * (q + 1) * (q + 1)) <= lv F * lv F * (q * q * q) := by
  let g : Nat -> Nat := fun i => lv (rst i false F) + lv (rst i true F)
  have hs : forall i, i ∈ V -> g i + tri (cnt i F) <= lv F + lv F := fun i _ => by
    have t := shrink1 i F hC
    rw [hflag i] at t
    exact t
  have hsum := sumV_le _ _ V hs
  rw [sumV_add g (fun i => tri (cnt i F)), sumV_tri, sum_cnt V F hV, sumV_const, hlen] at hsum
  cases V with
  | nil => exact absurd hlen (fun e => Nat.noConfusion e)
  | cons v W =>
    cases exists_min g W v with
    | intro i hi =>
      have hm := len_min g i (v :: W) hi.2
      rw [hlen] at hm
      cases min2 (fun c => lv (rst i c F)) with
      | intro c hc =>
        refine Exists.intro i (Exists.intro c (And.intro hi.1 (cubic q _ _ ?_)))
        exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left _ hc) hm) _) hsum

theorem lit_free (i : Nat) (b : Bool) (c : Bool) (X : Nat) : lv (rst i c (.lit i b)) * lv (rst i c (.lit i b)) * X = 0 := by
  rw [rst_lit_self]
  exact Nat.zero_mul X

/-- One step of Subbotovskaya's shrinkage. -/
theorem step1 (F : G) (hC : Cl F) (V : List Nat) (q : Nat) (hlen : V.length = q + 1)
    (hV : forall j, men j F = true -> cntL j V = 1) :
    Exists fun i => Exists fun c => i ∈ V /\
      lv (rst i c F) * lv (rst i c F) * ((q + 1) * (q + 1) * (q + 1)) <= lv F * lv F * (q * q * q) := by
  cases F with
  | lit j b =>
    have hj : j ∈ V := mem_of_cnt j V (Nat.le_of_eq (hV j (beq_self j)).symm)
    refine Exists.intro j (Exists.intro false (And.intro hj ?_))
    rw [lit_free]
    exact Nat.zero_le _
  | cst b =>
    cases V with
    | nil => exact absurd hlen (fun e => Nat.noConfusion e)
    | cons v W =>
      refine Exists.intro v (Exists.intro false (And.intro (List.Mem.head W) ?_))
      exact Nat.le_trans (Nat.le_of_eq (Nat.zero_mul _)) (Nat.zero_le _)
  | and A B => exact stepG _ hC (fun _ => rfl) V q hlen hV
  | or A B => exact stepG _ hC (fun _ => rfl) V q hlen hV

end Found.Pnp215

#print axioms Found.Pnp215.sum_cnt
#print axioms Found.Pnp215.mem_of_cnt
#print axioms Found.Pnp215.exists_min
#print axioms Found.Pnp215.len_min
#print axioms Found.Pnp215.cubic
#print axioms Found.Pnp215.stepG
#print axioms Found.Pnp215.step1
