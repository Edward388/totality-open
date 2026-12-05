/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 118. found/Pnp118 -- sorting by an integer key, and thresholds as prefixes
  (proof complexity ladder, step 2: the threshold chain of a real gate).

  Keys are integers as pairs (Pnp105) under zle. isort key L lists L in decreasing key order
  (insertion sort). For a list sorted in decreasing order, the elements with key >= a are
  exactly its longest prefix tw (key >= a), and the list is that prefix followed by the rest.
  So the formulas built from the pairs above each threshold are prefixes of one master list.
  Proved:
    * ble_le, le_ble, zleB_zle, zle_zleB, zle_total: the comparison;
    * mem_ins, mem_ins_of, mem_isort, mem_isort_of: sorting keeps the elements;
    * ins_sorted, isort_sorted: sorting sorts;
    * tw_dw, mem_tw, tw_complete: the threshold prefix.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp117

namespace Found.Pnp118

open Found.Pnp115 (Pw mem_cons_cases)
open Found.Pnp105 (zle zle_trans zle_refl)

theorem ble_le : forall a b : Nat, Nat.ble a b = true -> a <= b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_le a b h)

theorem le_ble : forall a b : Nat, a <= b -> Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => le_ble a b (Nat.le_of_succ_le_succ h)

def zleB (v w : Nat × Nat) : Bool := Nat.ble (v.1 + w.2) (w.1 + v.2)

theorem zleB_zle (v w : Nat × Nat) (h : zleB v w = true) : zle v w := ble_le _ _ h
theorem zle_zleB (v w : Nat × Nat) (h : zle v w) : zleB v w = true := le_ble _ _ h

theorem zle_total (v w : Nat × Nat) : zle v w \/ zle w v := by
  cases Nat.lt_or_ge (v.1 + w.2) (w.1 + v.2) with
  | inl l => exact Or.inl (Nat.le_of_lt l)
  | inr g =>
    refine Or.inr ?_
    show w.1 + v.2 <= v.1 + w.2
    exact g

theorem zle_of_not (v w : Nat × Nat) (h : zleB v w = false) : zle w v := by
  cases zle_total v w with
  | inl l => rw [zle_zleB v w l] at h; exact Bool.noConfusion h
  | inr r => exact r

/-! Insertion sort, decreasing. -/

def selL {α : Type} (b : Bool) (l1 l2 : List α) : List α :=
  match b with
  | true => l1
  | false => l2

def ins {α : Type} (key : α -> Nat × Nat) (u : α) : List α -> List α
  | [] => [u]
  | v :: l => selL (zleB (key v) (key u)) (u :: v :: l) (v :: ins key u l)

def isort {α : Type} (key : α -> Nat × Nat) : List α -> List α
  | [] => []
  | u :: l => ins key u (isort key l)

def Desc {α : Type} (key : α -> Nat × Nat) (L : List α) : Prop := Pw (fun u v => zle (key v) (key u)) L

theorem ins_true {α : Type} (key : α -> Nat × Nat) (u v : α) (l : List α) (e : zleB (key v) (key u) = true) :
    ins key u (v :: l) = u :: v :: l :=
  congrArg (fun b => selL b (u :: v :: l) (v :: ins key u l)) e

theorem ins_false {α : Type} (key : α -> Nat × Nat) (u v : α) (l : List α) (e : zleB (key v) (key u) = false) :
    ins key u (v :: l) = v :: ins key u l :=
  congrArg (fun b => selL b (u :: v :: l) (v :: ins key u l)) e

theorem mem_ins {α : Type} (key : α -> Nat × Nat) (u w : α) : forall l : List α, w ∈ ins key u l -> w = u \/ w ∈ l
  | [], h => by
    cases mem_cons_cases h with
    | inl q => exact Or.inl q
    | inr h2 => exact nomatch h2
  | v :: l, h => by
    cases e : zleB (key v) (key u) with
    | true =>
      rw [ins_true key u v l e] at h
      exact mem_cons_cases h
    | false =>
      rw [ins_false key u v l e] at h
      cases mem_cons_cases h with
      | inl q => rw [q]; exact Or.inr (List.Mem.head l)
      | inr h2 =>
        cases mem_ins key u w l h2 with
        | inl q => exact Or.inl q
        | inr h3 => exact Or.inr (List.Mem.tail v h3)

theorem mem_ins_of {α : Type} (key : α -> Nat × Nat) (u w : α) : forall l : List α, (w = u \/ w ∈ l) -> w ∈ ins key u l
  | [], h => by
    cases h with
    | inl q => rw [q]; exact List.Mem.head []
    | inr h2 => exact nomatch h2
  | v :: l, h => by
    cases e : zleB (key v) (key u) with
    | true =>
      rw [ins_true key u v l e]
      cases h with
      | inl q => rw [q]; exact List.Mem.head _
      | inr h2 => exact List.Mem.tail u h2
    | false =>
      rw [ins_false key u v l e]
      cases h with
      | inl q => exact List.Mem.tail v (mem_ins_of key u w l (Or.inl q))
      | inr h2 =>
        cases mem_cons_cases h2 with
        | inl q => rw [q]; exact List.Mem.head _
        | inr h3 => exact List.Mem.tail v (mem_ins_of key u w l (Or.inr h3))

theorem mem_isort {α : Type} (key : α -> Nat × Nat) (w : α) : forall l : List α, w ∈ isort key l -> w ∈ l
  | [], h => nomatch h
  | u :: l, h => by
    cases mem_ins key u w (isort key l) h with
    | inl q => rw [q]; exact List.Mem.head l
    | inr h2 => exact List.Mem.tail u (mem_isort key w l h2)

theorem mem_isort_of {α : Type} (key : α -> Nat × Nat) (w : α) : forall l : List α, w ∈ l -> w ∈ isort key l
  | [], h => nomatch h
  | u :: l, h => by
    refine mem_ins_of key u w (isort key l) ?_
    cases mem_cons_cases h with
    | inl q => exact Or.inl q
    | inr h2 => exact Or.inr (mem_isort_of key w l h2)

theorem ins_sorted {α : Type} (key : α -> Nat × Nat) (u : α) : forall l : List α, Desc key l -> Desc key (ins key u l)
  | [], _ => And.intro (fun _ h => nomatch h) True.intro
  | v :: l, h => by
    cases e : zleB (key v) (key u) with
    | true =>
      rw [ins_true key u v l e]
      refine And.intro (fun w hw => ?_) h
      cases mem_cons_cases hw with
      | inl q => rw [q]; exact zleB_zle _ _ e
      | inr h2 => exact zle_trans _ _ _ (h.1 w h2) (zleB_zle _ _ e)
    | false =>
      rw [ins_false key u v l e]
      refine And.intro (fun w hw => ?_) (ins_sorted key u l h.2)
      cases mem_ins key u w l hw with
      | inl q => rw [q]; exact zle_of_not _ _ e
      | inr h2 => exact h.1 w h2

theorem isort_sorted {α : Type} (key : α -> Nat × Nat) : forall l : List α, Desc key (isort key l)
  | [] => True.intro
  | u :: l => ins_sorted key u (isort key l) (isort_sorted key l)

/-! The threshold prefix. -/

def twSel {α : Type} (b : Bool) (a : α) (rest : List α) : List α :=
  match b with
  | true => a :: rest
  | false => []

def dwSel {α : Type} (b : Bool) (a : α) (l rest : List α) : List α :=
  match b with
  | true => rest
  | false => a :: l

/-- The longest prefix whose elements satisfy g. -/
def tw {α : Type} (g : α -> Bool) : List α -> List α
  | [] => []
  | a :: l => twSel (g a) a (tw g l)

/-- The rest after that prefix. -/
def dw {α : Type} (g : α -> Bool) : List α -> List α
  | [] => []
  | a :: l => dwSel (g a) a l (dw g l)

theorem tw_dw {α : Type} (g : α -> Bool) : forall l : List α, tw g l ++ dw g l = l
  | [] => rfl
  | a :: l => by
    cases e : g a with
    | true =>
      have t1 : tw g (a :: l) = a :: tw g l := congrArg (fun b => twSel b a (tw g l)) e
      have t2 : dw g (a :: l) = dw g l := congrArg (fun b => dwSel b a l (dw g l)) e
      rw [t1, t2]
      exact congrArg (a :: ·) (tw_dw g l)
    | false =>
      have t1 : tw g (a :: l) = [] := congrArg (fun b => twSel b a (tw g l)) e
      have t2 : dw g (a :: l) = a :: l := congrArg (fun b => dwSel b a l (dw g l)) e
      rw [t1, t2]
      rfl

theorem mem_tw {α : Type} (g : α -> Bool) (u : α) : forall l : List α, u ∈ tw g l -> u ∈ l /\ g u = true
  | [], h => nomatch h
  | a :: l, h => by
    cases e : g a with
    | true =>
      have t1 : tw g (a :: l) = a :: tw g l := congrArg (fun b => twSel b a (tw g l)) e
      rw [t1] at h
      cases mem_cons_cases h with
      | inl q => rw [q]; exact And.intro (List.Mem.head l) e
      | inr h2 => exact And.intro (List.Mem.tail a (mem_tw g u l h2).1) (mem_tw g u l h2).2
    | false =>
      have t1 : tw g (a :: l) = [] := congrArg (fun b => twSel b a (tw g l)) e
      rw [t1] at h
      exact nomatch h

/-- In a decreasing list every element with key >= a lies in the prefix of keys >= a. -/
theorem tw_complete {α : Type} (key : α -> Nat × Nat) (a : Nat × Nat) : forall l : List α, Desc key l ->
    forall u, u ∈ l -> zle a (key u) -> u ∈ tw (fun w => zleB a (key w)) l
  | [], _, _, h, _ => nomatch h
  | v :: l, hs, u, hu, ha => by
    cases e : zleB a (key v) with
    | true =>
      have t1 : tw (fun w => zleB a (key w)) (v :: l) = v :: tw (fun w => zleB a (key w)) l :=
        congrArg (fun b => twSel b v (tw (fun w => zleB a (key w)) l)) e
      rw [t1]
      cases mem_cons_cases hu with
      | inl q => rw [q]; exact List.Mem.head _
      | inr h2 => exact List.Mem.tail v (tw_complete key a l hs.2 u h2 ha)
    | false =>
      have hv : zle a (key v) := by
        cases mem_cons_cases hu with
        | inl q => rw [<- q]; exact ha
        | inr h2 => exact zle_trans _ _ _ ha (hs.1 u h2)
      rw [zle_zleB a (key v) hv] at e
      exact Bool.noConfusion e

end Found.Pnp118

#print axioms Found.Pnp118.ble_le
#print axioms Found.Pnp118.le_ble
#print axioms Found.Pnp118.zleB_zle
#print axioms Found.Pnp118.zle_zleB
#print axioms Found.Pnp118.zle_total
#print axioms Found.Pnp118.zle_of_not
#print axioms Found.Pnp118.ins_true
#print axioms Found.Pnp118.ins_false
#print axioms Found.Pnp118.mem_ins
#print axioms Found.Pnp118.mem_ins_of
#print axioms Found.Pnp118.mem_isort
#print axioms Found.Pnp118.mem_isort_of
#print axioms Found.Pnp118.ins_sorted
#print axioms Found.Pnp118.isort_sorted
#print axioms Found.Pnp118.tw_dw
#print axioms Found.Pnp118.mem_tw
#print axioms Found.Pnp118.tw_complete
