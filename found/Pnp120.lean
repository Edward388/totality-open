/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 120. found/Pnp120 -- approximators for a whole monotone real circuit and the two
  error invariants (proof complexity ladder, step 2: Wigderson's argument).

  For a straight-line monotone real circuit (Pnp113), a list X of test inputs and parameters
  s, r, apx builds for every gate a family of threshold approximators: for an input gate x_i
  and a constant gate the exact CNF/DNF of the threshold function (no correction sets); for a
  gate phi(g, h) the approximators of Pnp119 over the values of g and h on X. allKL, allKR
  collect the correction sets of all gates. For a test input x in X:
    apx_goodA: if x misses no set of allKL entirely, no approximator is above the truth;
    apx_goodB: if x covers no set of allKR, no approximator is below the truth;
    out_neg, out_pos: at the output gate and threshold 0, the CNF approximator is false on
      such negative test inputs and true on such positive ones.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp119

namespace Found.Pnp120

open Found.Pnp65 (bv)
open Found.Pnp115 (anyL)
open Found.Pnp116 (allL mem_app_l mem_app_r)
open Found.Pnp117 (evDNF evCNF)
open Found.Pnp118 (zleB zleB_zle zle_zleB ble_le le_ble)
open Found.Pnp119 (GD Lf Rf KL KR stepA stepB)
open Found.Pnp105 (zle zle_trans zle_refl)
open Found.Pnp113 (Gate nthV gval evalR outV)
open Found.Pnp109 (out)

structure Apx where
  L : Nat × Nat -> List (List Nat)
  R : Nat × Nat -> List (List Nat)
  KL : List (List Nat)
  KR : List (List Nat)

def selF (b : Bool) (u w : List (List Nat)) : List (List Nat) :=
  match b with
  | true => u
  | false => w

/-- Exact approximators of a constant gate. -/
def cstA (v : Nat × Nat) : Apx :=
  Apx.mk (fun a => selF (zleB a v) [] [[]]) (fun a => selF (zleB a v) [[]] []) [] []

/-- Exact approximators of an input gate x_i (value (x_i, 0)). -/
def inpA (i : Nat) : Apx :=
  Apx.mk (fun a => selF (zleB a (0, 0)) [] (selF (zleB a (1, 0)) [[i]] [[]]))
    (fun a => selF (zleB a (0, 0)) [[]] (selF (zleB a (1, 0)) [[i]] [])) [] []

def nthA : List Apx -> Nat -> Apx
  | [], _ => cstA (0, 0)
  | a :: _, 0 => a
  | _ :: l, j + 1 => nthA l j

def mapL {α β : Type} (f : α -> β) : List α -> List β
  | [] => []
  | a :: l => f a :: mapL f l

theorem mem_mapL {α β : Type} (f : α -> β) (a : α) : forall l : List α, a ∈ l -> f a ∈ mapL f l
  | [], h => nomatch h
  | b :: l, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl q => rw [q]; exact List.Mem.head _
    | inr h2 => exact List.Mem.tail (f b) (mem_mapL f a l h2)

/-- The values of gate j of gs on the test inputs. -/
def vals (X : List (Nat -> Bool)) (gs : List Gate) (j : Nat) : List (Nat × Nat) :=
  mapL (fun y => nthV (evalR y gs) j) X

def gdOf (X : List (Nat -> Bool)) (gs : List Gate) (As : List Apx) (f : Nat × Nat -> Nat × Nat -> Nat × Nat)
    (j k : Nat) : GD :=
  GD.mk f (vals X gs j) (vals X gs k) (nthA As j).L (nthA As j).R (nthA As k).L (nthA As k).R

def apxG (s r : Nat) (X : List (Nat -> Bool)) (gs : List Gate) (As : List Apx) : Gate -> Apx
  | .inp i => inpA i
  | .cst v => cstA v
  | .op f _ j k => Apx.mk (Lf s (gdOf X gs As f j k)) (Rf r (gdOf X gs As f j k))
      (KL s (gdOf X gs As f j k)) (KR r (gdOf X gs As f j k))

def apx (s r : Nat) (X : List (Nat -> Bool)) : List Gate -> List Apx
  | [] => []
  | g :: gs => apxG s r X gs (apx s r X gs) g :: apx s r X gs

def allKL : List Apx -> List (List Nat)
  | [] => []
  | A :: l => A.KL ++ allKL l

def allKR : List Apx -> List (List Nat)
  | [] => []
  | A :: l => A.KR ++ allKR l

def GoodA (x : Nat -> Bool) (A : Apx) (v : Nat × Nat) : Prop :=
  forall b, (evCNF x (A.L b) = true -> zle b v) /\ (evDNF x (A.R b) = true -> zle b v)

def GoodB (x : Nat -> Bool) (A : Apx) (v : Nat × Nat) : Prop :=
  forall b, zle b v -> evCNF x (A.L b) = true /\ evDNF x (A.R b) = true

/-! Exact gates. -/

theorem cst_goodA (x : Nat -> Bool) (v : Nat × Nat) : GoodA x (cstA v) v := by
  intro b
  show (evCNF x (selF (zleB b v) [] [[]]) = true -> zle b v) /\ (evDNF x (selF (zleB b v) [[]] []) = true -> zle b v)
  cases e : zleB b v with
  | true => exact And.intro (fun _ => zleB_zle _ _ e) (fun _ => zleB_zle _ _ e)
  | false => exact And.intro (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)

theorem cst_goodB (x : Nat -> Bool) (v : Nat × Nat) : GoodB x (cstA v) v := by
  intro b hb
  show evCNF x (selF (zleB b v) [] [[]]) = true /\ evDNF x (selF (zleB b v) [[]] []) = true
  rw [zle_zleB b v hb]
  exact And.intro rfl rfl

theorem zero_le_inp (c : Bool) : zle (0, 0) (bv c, 0) := Nat.zero_le _

theorem inp_le_one (c : Bool) : zle (bv c, 0) (1, 0) := by
  show bv c + 0 <= 1 + 0
  exact Found.Pnp107.bv_le1 c

theorem inp_goodA (x : Nat -> Bool) (i : Nat) : GoodA x (inpA i) (bv (x i), 0) := by
  intro b
  show (evCNF x (selF (zleB b (0, 0)) [] (selF (zleB b (1, 0)) [[i]] [[]])) = true -> zle b (bv (x i), 0)) /\
    (evDNF x (selF (zleB b (0, 0)) [[]] (selF (zleB b (1, 0)) [[i]] [])) = true -> zle b (bv (x i), 0))
  cases e0 : zleB b (0, 0) with
  | true =>
    have t := zle_trans _ _ _ (zleB_zle _ _ e0) (zero_le_inp (x i))
    exact And.intro (fun _ => t) (fun _ => t)
  | false =>
    cases e1 : zleB b (1, 0) with
    | false => exact And.intro (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
    | true =>
      cases hx : x i with
      | true => exact And.intro (fun _ => zleB_zle _ _ e1) (fun _ => zleB_zle _ _ e1)
      | false =>
        refine And.intro (fun h => ?_) (fun h => ?_)
        · have h' : ((x i || false) && true) = true := h
          rw [hx] at h'
          exact Bool.noConfusion h'
        · have h' : ((x i && true) || false) = true := h
          rw [hx] at h'
          exact Bool.noConfusion h'

theorem inp_goodB (x : Nat -> Bool) (i : Nat) : GoodB x (inpA i) (bv (x i), 0) := by
  intro b hb
  show evCNF x (selF (zleB b (0, 0)) [] (selF (zleB b (1, 0)) [[i]] [[]])) = true /\
    evDNF x (selF (zleB b (0, 0)) [[]] (selF (zleB b (1, 0)) [[i]] [])) = true
  cases e0 : zleB b (0, 0) with
  | true => exact And.intro rfl rfl
  | false =>
    rw [zle_zleB b (1, 0) (zle_trans _ _ _ hb (inp_le_one (x i)))]
    cases hx : x i with
    | false =>
      rw [hx] at hb
      rw [zle_zleB b (0, 0) hb] at e0
      exact Bool.noConfusion e0
    | true =>
      refine And.intro ?_ ?_
      · show ((x i || false) && true) = true
        rw [hx]; rfl
      · show ((x i && true) || false) = true
        rw [hx]; rfl

theorem nthA_nil_A (x : Nat -> Bool) (j : Nat) : GoodA x (nthA [] j) (nthV [] j) := cst_goodA x (0, 0)
theorem nthA_nil_B (x : Nat -> Bool) (j : Nat) : GoodB x (nthA [] j) (nthV [] j) := cst_goodB x (0, 0)

/-! The invariants. -/

theorem apx_goodA (s r : Nat) (X : List (Nat -> Bool)) (x : Nat -> Bool) (hx : x ∈ X) : forall C : List Gate,
    (forall T, T ∈ allKL (apx s r X C) -> anyL x T = true) ->
    forall j, GoodA x (nthA (apx s r X C) j) (nthV (evalR x C) j)
  | [], _, j => nthA_nil_A x j
  | g :: gs, hK, j => by
    have hK' : forall T, T ∈ allKL (apx s r X gs) -> anyL x T = true := fun T hT => hK T (mem_app_r T _ _ hT)
    have ih := apx_goodA s r X x hx gs hK'
    cases j with
    | succ j => exact ih j
    | zero =>
      show GoodA x (apxG s r X gs (apx s r X gs) g) (gval x (evalR x gs) g)
      have hK0 : forall T, T ∈ (apxG s r X gs (apx s r X gs) g).KL -> anyL x T = true :=
        fun T hT => hK T (mem_app_l T _ _ hT)
      cases g with
      | inp i => exact inp_goodA x i
      | cst v => exact cst_goodA x v
      | op f hf j k =>
        intro b
        exact stepA s r (gdOf X gs (apx s r X gs) f j k) hf x (nthV (evalR x gs) j) (nthV (evalR x gs) k)
          (mem_mapL _ x X hx) (mem_mapL _ x X hx)
          (fun c h => ((ih j) c).1 h) (fun c h => ((ih j) c).2 h)
          (fun c h => ((ih k) c).1 h) (fun c h => ((ih k) c).2 h) hK0 b

theorem apx_goodB (s r : Nat) (X : List (Nat -> Bool)) (x : Nat -> Bool) (hx : x ∈ X) : forall C : List Gate,
    (forall T, T ∈ allKR (apx s r X C) -> allL x T = false) ->
    forall j, GoodB x (nthA (apx s r X C) j) (nthV (evalR x C) j)
  | [], _, j => nthA_nil_B x j
  | g :: gs, hK, j => by
    have hK' : forall T, T ∈ allKR (apx s r X gs) -> allL x T = false := fun T hT => hK T (mem_app_r T _ _ hT)
    have ih := apx_goodB s r X x hx gs hK'
    cases j with
    | succ j => exact ih j
    | zero =>
      show GoodB x (apxG s r X gs (apx s r X gs) g) (gval x (evalR x gs) g)
      have hK0 : forall T, T ∈ (apxG s r X gs (apx s r X gs) g).KR -> allL x T = false :=
        fun T hT => hK T (mem_app_l T _ _ hT)
      cases g with
      | inp i => exact inp_goodB x i
      | cst v => exact cst_goodB x v
      | op f hf j k =>
        intro b hb
        exact stepB s r (gdOf X gs (apx s r X gs) f j k) hf x (nthV (evalR x gs) j) (nthV (evalR x gs) k)
          (mem_mapL _ x X hx) (mem_mapL _ x X hx) (ih j) (ih k) hK0 b hb

/-! The output gate at threshold 0. -/

theorem zle_out (E : Nat × Nat) (h : zle (0, 0) E) : out E = true := by
  have h' : 0 + E.2 <= E.1 + 0 := h
  rw [Nat.zero_add] at h'
  exact le_ble _ _ h'

theorem out_zle (E : Nat × Nat) (h : out E = true) : zle (0, 0) E := by
  show 0 + E.2 <= E.1 + 0
  rw [Nat.zero_add]
  exact ble_le _ _ h

/-- On a negative test input that misses no correction set entirely, the output CNF is false. -/
theorem out_neg (s r : Nat) (X : List (Nat -> Bool)) (x : Nat -> Bool) (hx : x ∈ X) (C : List Gate)
    (hK : forall T, T ∈ allKL (apx s r X C) -> anyL x T = true) (ho : out (outV x C) = false) :
    evCNF x ((nthA (apx s r X C) 0).L (0, 0)) = false := by
  cases e : evCNF x ((nthA (apx s r X C) 0).L (0, 0)) with
  | false => rfl
  | true =>
    have t := zle_out _ (((apx_goodA s r X x hx C hK 0) (0, 0)).1 e)
    have t' : out (outV x C) = true := t
    rw [ho] at t'
    exact Bool.noConfusion t'

/-- On a positive test input that covers no correction set, the output CNF is true. -/
theorem out_pos (s r : Nat) (X : List (Nat -> Bool)) (x : Nat -> Bool) (hx : x ∈ X) (C : List Gate)
    (hK : forall T, T ∈ allKR (apx s r X C) -> allL x T = false) (ho : out (outV x C) = true) :
    evCNF x ((nthA (apx s r X C) 0).L (0, 0)) = true :=
  ((apx_goodB s r X x hx C hK 0) (0, 0) (out_zle _ ho)).1

end Found.Pnp120

#print axioms Found.Pnp120.mem_mapL
#print axioms Found.Pnp120.cst_goodA
#print axioms Found.Pnp120.cst_goodB
#print axioms Found.Pnp120.zero_le_inp
#print axioms Found.Pnp120.inp_le_one
#print axioms Found.Pnp120.inp_goodA
#print axioms Found.Pnp120.inp_goodB
#print axioms Found.Pnp120.nthA_nil_A
#print axioms Found.Pnp120.nthA_nil_B
#print axioms Found.Pnp120.apx_goodA
#print axioms Found.Pnp120.apx_goodB
#print axioms Found.Pnp120.zle_out
#print axioms Found.Pnp120.out_zle
#print axioms Found.Pnp120.out_neg
#print axioms Found.Pnp120.out_pos
