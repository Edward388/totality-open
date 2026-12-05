/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 218. found/Pnp218 -- averaged shrinkage, part 1: the levels of all restriction
  sequences and the level-sum recurrence (O1 route, towards Andreev's bound).

    * bindL, sG, AllP: list tools (no core list lemmas);
    * cln X = cl (sz X) X; expand (F, V): for every i in V and c, the pair
      (cln (F|x_i=c), V without i); lvl e0 t: all sequences of t steps from e0;
    * Inv m e: e.1 is clean, e.2 has length m and no repetition, the variables of e.1 occur
      once in e.2; lvl_inv: the level t of an Inv (q + t) node consists of Inv q nodes;
    * flag_sum, expand_sum: Subbotovskaya summed over all choices of one node:
        sum lv (expand e) + 3 lv e.1 <= 2 m lv e.1 + 1;
    * level_sum, level_cnt: S_{t+1} + 3 S_t <= 2 m S_t + N_t and N_{t+1} = 2 m N_t for a
      level of Inv m nodes (S = sum of leaves, N = number of nodes).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp217

namespace Found.Pnp218

open Found.Owf2 (bv)
open Found.Pnp212 (G lv rst men cnt)
open Found.Pnp213 (Cl cl sz cl_lv cl_clean cl_men)
open Found.Pnp214 (litI tri shrink1)
open Found.Pnp215 (sumV cntL sumV_add sumV_le sumV_const sumV_tri sum_cnt sumV_zero)
open Found.Pnp216 (del cntL_del_ne cntL_del_le len_del cnt_of_mem)

def bindL {α β : Type} (f : α -> List β) : List α -> List β
  | [] => []
  | a :: l => f a ++ bindL f l

def sG {α : Type} (w : α -> Nat) : List α -> Nat
  | [] => 0
  | a :: l => w a + sG w l

def AllP {α : Type} (P : α -> Prop) : List α -> Prop
  | [] => True
  | a :: l => P a /\ AllP P l

theorem sG_app {α : Type} (w : α -> Nat) (B : List α) : forall A : List α, sG w (A ++ B) = sG w A + sG w B
  | [] => (Nat.zero_add _).symm
  | a :: A => by
    show w a + sG w (A ++ B) = w a + sG w A + sG w B
    rw [sG_app w B A, Nat.add_assoc]

theorem allP_app {α : Type} (P : α -> Prop) (B : List α) (hB : AllP P B) : forall A : List α, AllP P A -> AllP P (A ++ B)
  | [], _ => hB
  | _ :: A, h => And.intro h.1 (allP_app P B hB A h.2)

theorem sG_bind {α β : Type} (w : β -> Nat) (f : α -> List β) : forall l : List α,
    sG w (bindL f l) = sG (fun a => sG w (f a)) l
  | [] => rfl
  | a :: l => by
    show sG w (f a ++ bindL f l) = sG w (f a) + sG (fun a => sG w (f a)) l
    rw [sG_app, sG_bind w f l]

theorem allP_bind {α β : Type} (P : α -> Prop) (Q : β -> Prop) (f : α -> List β)
    (h : forall a, P a -> AllP Q (f a)) : forall l : List α, AllP P l -> AllP Q (bindL f l)
  | [], _ => True.intro
  | a :: l, hl => allP_app Q _ (allP_bind P Q f h l hl.2) (f a) (h a hl.1)

theorem sG_nat (w : Nat -> Nat) : forall l : List Nat, sG w l = sumV w l
  | [] => rfl
  | i :: l => congrArg (w i + ·) (sG_nat w l)

theorem sG_le {α : Type} (w w' : α -> Nat) : forall l : List α, AllP (fun a => w a <= w' a) l -> sG w l <= sG w' l
  | [], _ => Nat.le_refl 0
  | _ :: l, h => Nat.add_le_add h.1 (sG_le w w' l h.2)

/-! ## Levels -/

abbrev Nd := G × List Nat

def cln (X : G) : G := cl (sz X) X

def expand (e : Nd) : List Nd :=
  bindL (fun i => [(cln (rst i false e.1), del i e.2), (cln (rst i true e.1), del i e.2)]) e.2

def lvl (e0 : Nd) : Nat -> List Nd
  | 0 => [e0]
  | t + 1 => bindL expand (lvl e0 t)

def Inv (m : Nat) (e : Nd) : Prop :=
  Cl e.1 /\ e.2.length = m /\ (forall j, cntL j e.2 <= 1) /\ (forall j, men j e.1 = true -> cntL j e.2 = 1)

theorem allP_mem {α : Type} (P : α -> Prop) (f : Nat -> α) : forall V : List Nat, (forall i, i ∈ V -> P (f i)) ->
    AllP P (bindL (fun i => [f i]) V)
  | [], _ => True.intro
  | i :: V, h => And.intro (h i (List.Mem.head V)) (allP_mem P f V (fun j hj => h j (List.Mem.tail i hj)))

theorem child_inv (q : Nat) (F : G) (V : List Nat) (h : Inv (q + 1) (F, V)) (i : Nat) (hi : i ∈ V) (c : Bool) :
    Inv q (cln (rst i c F), del i V) := by
  have h0 : Cl F /\ V.length = q + 1 /\ (forall j, cntL j V <= 1) /\ (forall j, men j F = true -> cntL j V = 1) := h
  have hiV : cntL i V = 1 := Nat.le_antisymm (h0.2.2.1 i) (cnt_of_mem i V hi)
  refine And.intro (cl_clean _ _ (Nat.le_refl _)) (And.intro ?_ (And.intro ?_ ?_))
  · have e := len_del i V
    rw [hiV, h0.2.1] at e
    exact Nat.succ.inj e
  · exact fun j => Nat.le_trans (cntL_del_le i j V) (h0.2.2.1 j)
  · intro j t
    have r := Found.Pnp212.men_rst i j c F (cl_men _ _ j t)
    show cntL j (del i V) = 1
    rw [cntL_del_ne i j r.2 V]
    exact h0.2.2.2 j r.1

theorem expand_inv (q : Nat) (e : Nd) (h : Inv (q + 1) e) : AllP (Inv q) (expand e) := by
  show AllP (Inv q) (bindL (fun i => [(cln (rst i false e.1), del i e.2), (cln (rst i true e.1), del i e.2)]) e.2)
  have h' : Inv (q + 1) (e.1, e.2) := h
  generalize e.2 = V at h' ⊢
  generalize e.1 = F at h' ⊢
  have key : forall W : List Nat, (forall i, i ∈ W -> i ∈ V) ->
      AllP (Inv q) (bindL (fun i => [(cln (rst i false F), del i V), (cln (rst i true F), del i V)]) W) := by
    intro W
    induction W with
    | nil => intro _; exact True.intro
    | cons i W ih =>
      intro hW
      have hi : i ∈ V := hW i (List.Mem.head W)
      exact And.intro (child_inv q F V h' i hi false) (And.intro (child_inv q F V h' i hi true)
        (ih (fun j hj => hW j (List.Mem.tail i hj))))
  exact key V (fun _ t => t)

theorem lvl_inv (e0 : Nd) : forall (t q : Nat), Inv (q + t) e0 -> AllP (Inv q) (lvl e0 t)
  | 0, _, h => And.intro h True.intro
  | t + 1, q, h => by
    have h' : Inv ((q + 1) + t) e0 := by rw [Nat.add_right_comm]; exact h
    exact allP_bind (Inv (q + 1)) (Inv q) expand (fun e he => expand_inv q e he) (lvl e0 t) (lvl_inv e0 t (q + 1) h')

/-! ## Sums over one node -/

theorem flag_sum (F : G) (V : List Nat) (hV : forall j, men j F = true -> cntL j V = 1) :
    sumV (fun i => bv (litI i F)) V <= 1 := by
  cases F with
  | lit j b => exact Nat.le_of_eq (hV j (Found.Pnp213.beq_self j))
  | cst b => exact Nat.le_trans (Nat.le_of_eq (sumV_zero V)) (Nat.zero_le 1)
  | and A B => exact Nat.le_trans (Nat.le_of_eq (sumV_zero V)) (Nat.zero_le 1)
  | or A B => exact Nat.le_trans (Nat.le_of_eq (sumV_zero V)) (Nat.zero_le 1)

theorem sG_pair (w : Nd -> Nat) (f g : Nat -> Nd) : forall V : List Nat,
    sG w (bindL (fun i => [f i, g i]) V) = sumV (fun i => w (f i) + w (g i)) V
  | [] => rfl
  | i :: V => by
    show w (f i) + (w (g i) + sG w (bindL (fun i => [f i, g i]) V)) = (w (f i) + w (g i)) + sumV _ V
    rw [sG_pair w f g V]
    exact (Nat.add_assoc _ _ _).symm

theorem expand_sum (m : Nat) (e : Nd) (h : Inv m e) :
    sG (fun x => lv x.1) (expand e) + tri (lv e.1) <= m * (lv e.1 + lv e.1) + 1 := by
  have h0 : Cl e.1 /\ e.2.length = m /\ (forall j, cntL j e.2 <= 1) /\ (forall j, men j e.1 = true -> cntL j e.2 = 1) := h
  show sG (fun x => lv x.1) (bindL (fun i => [(cln (rst i false e.1), del i e.2), (cln (rst i true e.1), del i e.2)]) e.2) +
    tri (lv e.1) <= m * (lv e.1 + lv e.1) + 1
  rw [sG_pair]
  have hs : sumV (fun i => (lv (rst i false e.1) + lv (rst i true e.1)) + tri (cnt i e.1)) e.2 <=
      sumV (fun i => (lv e.1 + lv e.1) + bv (litI i e.1)) e.2 :=
    sumV_le _ _ e.2 (fun i _ => shrink1 i e.1 h0.1)
  rw [sumV_add (fun i => lv (rst i false e.1) + lv (rst i true e.1)) (fun i => tri (cnt i e.1)), sumV_tri,
    sum_cnt e.2 e.1 h0.2.2.2, sumV_add (fun _ => lv e.1 + lv e.1) (fun i => bv (litI i e.1)), sumV_const, h0.2.1] at hs
  have hc : sumV (fun i => lv (cln (rst i false e.1)) + lv (cln (rst i true e.1))) e.2 <=
      sumV (fun i => lv (rst i false e.1) + lv (rst i true e.1)) e.2 :=
    sumV_le _ _ e.2 (fun i _ => Nat.add_le_add (cl_lv _ _) (cl_lv _ _))
  exact Nat.le_trans (Nat.add_le_add_right hc _)
    (Nat.le_trans hs (Nat.add_le_add_left (flag_sum e.1 e.2 h0.2.2.2) _))

theorem expand_cnt (e : Nd) : sG (fun _ => 1) (expand e) = e.2.length * 2 := by
  show sG (fun _ => 1) (bindL (fun i => [(cln (rst i false e.1), del i e.2), (cln (rst i true e.1), del i e.2)]) e.2) = _
  rw [sG_pair]
  exact sumV_const 2 e.2

/-! ## Sums over a level -/

theorem level_sum (m : Nat) : forall l : List Nd, AllP (Inv m) l ->
    sG (fun x => lv x.1) (bindL expand l) + tri (sG (fun x => lv x.1) l) <=
      m * (sG (fun x => lv x.1) l + sG (fun x => lv x.1) l) + sG (fun _ => 1) l
  | [], _ => Nat.le_refl 0
  | e :: l, h => by
    show sG (fun x => lv x.1) (expand e ++ bindL expand l) + tri (lv e.1 + sG (fun x => lv x.1) l) <=
      m * ((lv e.1 + sG (fun x => lv x.1) l) + (lv e.1 + sG (fun x => lv x.1) l)) + (1 + sG (fun _ => 1) l)
    rw [sG_app]
    have hh : Inv m e /\ AllP (Inv m) l := h
    have h1 := expand_sum m e hh.1
    have h2 := level_sum m l hh.2
    have e1 : sG (fun x => lv x.1) (expand e) + sG (fun x => lv x.1) (bindL expand l) + tri (lv e.1 + sG (fun x => lv x.1) l) =
        (sG (fun x => lv x.1) (expand e) + tri (lv e.1)) +
        (sG (fun x => lv x.1) (bindL expand l) + tri (sG (fun x => lv x.1) l)) := by
      unfold tri; lib_nat
    have e2 : m * ((lv e.1 + sG (fun x => lv x.1) l) + (lv e.1 + sG (fun x => lv x.1) l)) + (1 + sG (fun _ => 1) l) =
        (m * (lv e.1 + lv e.1) + 1) + (m * (sG (fun x => lv x.1) l + sG (fun x => lv x.1) l) + sG (fun _ => 1) l) := by
      lib_nat
    rw [e1, e2]
    exact Nat.add_le_add h1 h2

theorem level_cnt (m : Nat) : forall l : List Nd, AllP (Inv m) l ->
    sG (fun _ => 1) (bindL expand l) = m * 2 * sG (fun _ => 1) l
  | [], _ => rfl
  | e :: l, h => by
    show sG (fun _ => 1) (expand e ++ bindL expand l) = m * 2 * (1 + sG (fun _ => 1) l)
    have hh : Inv m e /\ AllP (Inv m) l := h
    have hl : e.2.length = m := hh.1.2.1
    rw [sG_app, expand_cnt, level_cnt m l hh.2, hl]
    lib_nat

end Found.Pnp218

#print axioms Found.Pnp218.sG_bind
#print axioms Found.Pnp218.child_inv
#print axioms Found.Pnp218.expand_inv
#print axioms Found.Pnp218.lvl_inv
#print axioms Found.Pnp218.flag_sum
#print axioms Found.Pnp218.expand_sum
#print axioms Found.Pnp218.expand_cnt
#print axioms Found.Pnp218.level_sum
#print axioms Found.Pnp218.level_cnt
