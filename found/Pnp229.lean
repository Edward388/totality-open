/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 229. found/Pnp229 -- Nechiporuk's method, part 2: counting subfunctions on a block.

    * code: label lists as numbers (two bits per label), code_lt, code_inj;
    * count_by: if a numbering g of the fixings is below N and equal numbers give equal
      subfunctions, a list of fixings with pairwise different subfunctions has at most N
      elements (through the pigeonhole bound Pnp126.pigeon);
    * nech_block: a formula over the full binary basis with lY leaves in the block Y has at most
      4 * 16^lY pairwise different subfunctions on Y.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp228

namespace Found.Pnp229

open Found.Owf2 (bv)
open Found.Pnp115 (Pw)
open Found.Pnp228 (Fb evb lY hasY mixY U labs Ef rep len_labs slC slC_le noY)

/-! ## Codes of label lists -/

def cU (u : U) : Nat := bv u.1 + 2 * bv u.2

def code : List U -> Nat
  | [] => 0
  | u :: l => cU u + 4 * code l

theorem bv_le1 (b : Bool) : bv b <= 1 := by cases b <;> exact Nat.le_of_ble_eq_true rfl

theorem bv_inj (a b : Bool) (h : bv a = bv b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd h (fun t => Nat.noConfusion t)
  · exact absurd h (fun t => Nat.noConfusion t)
  · rfl

theorem side2 (a b x y : Nat) (hb : b <= 1) (h : a + 2 * x = b + 2 * y) (hl : y < x) : False := by
  have h1 : b + 2 * y + 1 <= 2 * (y + 1) :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hb _) 1) (Nat.le_of_eq (by lib_nat))
  have h2 : 2 * (y + 1) <= 2 * x := Nat.mul_le_mul_left 2 hl
  have h3 : 2 * x <= a + 2 * x := Nat.le_add_left _ _
  have t := Nat.le_trans h1 (Nat.le_trans h2 h3)
  rw [h] at t
  exact Nat.lt_irrefl _ t

theorem split2 (a b x y : Nat) (ha : a <= 1) (hb : b <= 1) (h : a + 2 * x = b + 2 * y) : a = b /\ x = y := by
  have hxy : x = y := by
    cases Nat.lt_or_ge y x with
    | inl hl => exact absurd hl (fun t => side2 a b x y hb h t)
    | inr hg =>
      cases Nat.lt_or_ge x y with
      | inl hl => exact absurd hl (fun t => side2 b a y x ha h.symm t)
      | inr hg' => exact Nat.le_antisymm hg hg'
  rw [hxy] at h
  exact And.intro (Nat.le_antisymm (Found.Pnp215.add_cancel_r _ _ _ (Nat.le_of_eq h))
    (Found.Pnp215.add_cancel_r _ _ _ (Nat.le_of_eq h.symm))) hxy

theorem code_inj : forall (l l' : List U), l.length = l'.length -> code l = code l' -> l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | u :: l, u' :: l', hlen, h => by
    have h' : bv u.1 + 2 * (bv u.2 + 2 * code l) = bv u'.1 + 2 * (bv u'.2 + 2 * code l') := by
      have e1 : cU u + 4 * code l = bv u.1 + 2 * (bv u.2 + 2 * code l) := by unfold cU; lib_nat
      have e2 : cU u' + 4 * code l' = bv u'.1 + 2 * (bv u'.2 + 2 * code l') := by unfold cU; lib_nat
      rw [← e1, ← e2]
      exact h
    have s1 := split2 _ _ _ _ (bv_le1 _) (bv_le1 _) h'
    have s2 := split2 _ _ _ _ (bv_le1 _) (bv_le1 _) s1.2
    have hu : u = u' := by
      cases u with
      | mk a b =>
        cases u' with
        | mk a' b' =>
          have ea : a = a' := bv_inj a a' s1.1
          have eb : b = b' := bv_inj b b' s2.1
          rw [ea, eb]
    have hl : l = l' := code_inj l l' (Nat.succ.inj hlen) s2.2
    rw [hu, hl]

theorem cU_lt (u : U) : cU u + 1 <= 4 := by
  show bv u.1 + 2 * bv u.2 + 1 <= 4
  have t := Nat.add_le_add (bv_le1 u.1) (Nat.mul_le_mul_left 2 (bv_le1 u.2))
  exact Nat.le_trans (Nat.add_le_add_right t 1) (Nat.le_of_ble_eq_true rfl)

theorem code_lt : forall l : List U, code l + 1 <= 4 ^ l.length
  | [] => Nat.le_refl 1
  | u :: l => by
    show cU u + 4 * code l + 1 <= 4 ^ l.length * 4
    have t := Nat.mul_le_mul_left 4 (code_lt l)
    have t2 : cU u + 4 * code l + 1 <= 4 * (code l + 1) := by
      have e : 4 * (code l + 1) = 4 + 4 * code l := by lib_nat
      rw [e]
      have t3 := Nat.add_le_add_right (cU_lt u) (4 * code l)
      exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) t3
    exact Nat.le_trans t2 (Nat.le_trans t (Nat.le_of_eq (Nat.mul_comm _ _)))

/-! ## Counting -/

def mapN {α : Type} (g : α -> Nat) : List α -> List Nat
  | [] => []
  | a :: l => g a :: mapN g l

theorem len_mapN {α : Type} (g : α -> Nat) : forall l : List α, (mapN g l).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_mapN g l)

theorem mem_mapN {α : Type} (g : α -> Nat) (v : Nat) : forall l : List α, v ∈ mapN g l -> Exists fun a => a ∈ l /\ g a = v
  | [], h => by cases h
  | a :: l, h => by
    cases h with
    | head => exact Exists.intro a (And.intro (List.Mem.head l) rfl)
    | tail _ h2 =>
      cases mem_mapN g v l h2 with
      | intro b hb => exact Exists.intro b (And.intro (List.Mem.tail a hb.1) hb.2)

theorem dist_mapN {α : Type} (R : α -> α -> Prop) (g : α -> Nat) (hg : forall a b, R a b -> g a = g b -> False) :
    forall l : List α, Pw R l -> Found.Pnp123.Dist (mapN g l)
  | [], _ => True.intro
  | a :: l, h => by
    have h0 : (forall b, b ∈ l -> R a b) /\ Pw R l := h
    refine And.intro (fun v hv e => ?_) (dist_mapN R g hg l h0.2)
    cases mem_mapN g v l hv with
    | intro b hb => exact hg a b (h0.1 b hb.1) (e.trans hb.2.symm)

/-- Different subfunctions, counted through a numbering below N. -/
def DiffSub (Y : Nat -> Bool) (F : Fb) (s s' : Nat -> Bool) : Prop :=
  Exists fun y => evb (mixY Y y s) F = evb (mixY Y y s') F -> False

theorem count_by (Y : Nat -> Bool) (F : Fb) (g : (Nat -> Bool) -> Nat) (N : Nat)
    (hN : forall s, g s < N) (hg : forall s s', g s = g s' -> forall y, evb (mixY Y y s) F = evb (mixY Y y s') F)
    (S : List (Nat -> Bool)) (hS : Pw (DiffSub Y F) S) : S.length <= N := by
  have hd := dist_mapN (DiffSub Y F) g (fun a b hab e => by
    cases hab with
    | intro y hy => exact hy (hg a b e y)) S hS
  have t := Found.Pnp126.pigeon (fun _ => true) N (mapN g S) hd (fun v hv => by
    cases mem_mapN g v S hv with
    | intro a ha => exact And.intro (by rw [← ha.2]; exact hN a) rfl)
  rw [len_mapN] at t
  exact Nat.le_trans t (Found.Pnp99.cntI_le_k _ N)

theorem pow_add4 (a : Nat) : forall d, 4 ^ (a + d) = 4 ^ a * 4 ^ d
  | 0 => (Nat.mul_one _).symm
  | d + 1 => by
    show 4 ^ (a + d) * 4 = 4 ^ a * (4 ^ d * 4)
    rw [pow_add4 a d]
    generalize 4 ^ a = X
    generalize 4 ^ d = Z
    lib_nat

theorem pow_odd : forall a, 4 ^ (2 * a + 1) = 4 * 16 ^ a
  | 0 => rfl
  | a + 1 => by
    show 4 ^ (2 * a + 1) * 4 * 4 = 4 * (16 ^ a * 16)
    rw [pow_odd a]
    generalize 16 ^ a = X
    lib_nat

theorem pow_mono4 (a b : Nat) (h : a <= b) : 4 ^ a <= 4 ^ b := by
  cases Found.Owf10.exists_add a b h with
  | intro d hd =>
    rw [← hd, pow_add4]
    have t : 1 <= 4 ^ d := Found.Pnp221.pos_pow 4 (Nat.le_of_ble_eq_true rfl) d
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ t)

/-- Nechiporuk's count for one block. -/
theorem nech_block (Y : Nat -> Bool) (F : Fb) (S : List (Nat -> Bool)) (hS : Pw (DiffSub Y F) S) :
    S.length <= 4 * 16 ^ lY Y F := by
  cases hy : hasY Y F with
  | false =>
    have t := count_by Y F (fun s => bv (evb s F)) 2 (fun s => Nat.lt_succ_of_le (bv_le1 _)) (fun s s' e y => by
      rw [noY Y y s F hy, noY Y y s' F hy]
      exact bv_inj _ _ e) S hS
    exact Nat.le_trans t (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 4).symm)
      (Nat.mul_le_mul_left 4 (Found.Pnp221.pos_pow 16 (Nat.le_of_ble_eq_true rfl) _))))
  | true =>
    have t := count_by Y F (fun s => code (labs Y s F)) (4 ^ (slC Y F + 1))
      (fun s => by
        have t1 := code_lt (labs Y s F)
        rw [len_labs] at t1
        exact t1)
      (fun s s' e y => by
        rw [rep Y y s F hy, rep Y y s' F hy]
        have el : labs Y s F = labs Y s' F := code_inj _ _ (by rw [len_labs, len_labs]) e
        rw [el]) S hS
    refine Nat.le_trans t ?_
    have t2 := slC_le Y F hy
    have t3 : 4 ^ (slC Y F + 1) <= 4 ^ (2 * lY Y F + 1) :=
      pow_mono4 _ _ (Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right _ 2) t2)) (Nat.le_refl _))
    exact Nat.le_trans t3 (Nat.le_of_eq (pow_odd _))

end Found.Pnp229

#print axioms Found.Pnp229.split2
#print axioms Found.Pnp229.code_inj
#print axioms Found.Pnp229.code_lt
#print axioms Found.Pnp229.count_by
#print axioms Found.Pnp229.nech_block
