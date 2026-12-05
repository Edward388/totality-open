/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 182. found/Pnp182 -- consistent families of partial assignments bound the width
  of resolution refutations from below (the easy direction of Atserias--Dalmau), and with the
  Ben-Sasson--Wigderson tree-like relation (Pnp181) they bound tree-like size from below.

    * negL, Falsifies: partial assignments are lists of true literals; alpha falsifies C if
      it holds the negation of every literal of C;
    * Family F k H: H holds [], is closed under taking sublists, can be extended at any
      variable while shorter than k, and falsifies no clause of F;
    * no_fals: under such a family no clause of a proof of width below k is falsified by a
      member of H;
    * width_lower: every refutation of F has width at least k;
    * tree_lower: if w(F) + K < k, every tree-like refutation has more than 2^K nodes.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp181

namespace Found.Pnp182

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (beqB beqLit memL memC RProof ResOK beqLit_eq beqLit_refl or_l or_r)
open Found.Pnp177 (wd wF mx le_mx_l le_mx_r len_le_wd)
open Found.Pnp181 (pw2 bsw_tree)

def negL (l : Lit) : Lit := (!l.1, l.2)

theorem negL_negL (l : Lit) : negL (negL l) = l := by
  cases l with
  | mk b v =>
    cases b with
    | false => rfl
    | true => rfl

theorem beqB_not (a b : Bool) : beqB (!a) (!b) = beqB a b := by
  cases a with
  | false => cases b with
    | false => rfl
    | true => rfl
  | true => cases b with
    | false => rfl
    | true => rfl

theorem beqLit_negL (a m : Lit) : beqLit (negL a) (negL m) = beqLit a m := by
  show (beqB (!a.1) (!m.1) && Nat.beq a.2 m.2) = (beqB a.1 m.1 && Nat.beq a.2 m.2)
  rw [beqB_not]

/-- alpha falsifies C. -/
def Falsifies (alpha C : Clause) : Prop := forall l, memL l C = true -> memL (negL l) alpha = true

def negC : Clause -> Clause
  | [] => []
  | l :: c => negL l :: negC c

theorem len_negC : forall c : Clause, (negC c).length = c.length
  | [] => rfl
  | _ :: c => congrArg Nat.succ (len_negC c)

theorem mem_negC (l : Lit) : forall c : Clause, memL l (negC c) = true -> memL (negL l) c = true
  | [], h => h
  | m :: c, h => by
    have h' : (beqLit (negL m) l || memL l (negC c)) = true := h
    show (beqLit m (negL l) || memL (negL l) c) = true
    cases e : beqLit (negL m) l with
    | true =>
      have t : beqLit m (negL l) = true := by
        rw [(beqLit_negL m (negL l)).symm, negL_negL]
        exact e
      rw [t]
      rfl
    | false =>
      rw [e] at h'
      exact or_r (mem_negC l c h')

theorem negC_mem (l : Lit) : forall c : Clause, memL l c = true -> memL (negL l) (negC c) = true
  | [], h => h
  | m :: c, h => by
    have h' : (beqLit m l || memL l c) = true := h
    show (beqLit (negL m) (negL l) || memL (negL l) (negC c)) = true
    rw [beqLit_negL]
    cases e : beqLit m l with
    | true => rfl
    | false =>
      rw [e] at h'
      exact or_r (negC_mem l c h')

/-- A k-consistent family for F. -/
structure Family (F : CNF) (k : Nat) (H : Clause -> Prop) : Prop where
  base : H []
  sub : forall a b : Clause, H a -> (forall l, memL l b = true -> memL l a = true) -> H b
  ext : forall a : Clause, H a -> a.length + 1 <= k -> forall v : Nat, Exists fun b : Bool => H ((b, v) :: a)
  cl : forall a : Clause, H a -> forall C : Clause, memC C F = true -> Not (Falsifies a C)

theorem mem_cons_l (x l : Lit) (a : Clause) (h : beqLit x l = true) : memL l (x :: a) = true := by
  show (beqLit x l || memL l a) = true
  rw [h]
  rfl

theorem mem_cons_r (x l : Lit) (a : Clause) (h : memL l a = true) : memL l (x :: a) = true := or_r h

theorem fals_premise (R C : Clause) (x p : Lit)
    (hp : forall l, memL l C = true -> beqLit l p = false -> memL l R = true)
    (hx : beqLit x (negL p) = true) :
    Falsifies (x :: negC R) C := by
  intro l hl
  cases e : beqLit l p with
  | true =>
    rw [beqLit_eq l p e]
    exact mem_cons_l x (negL p) (negC R) hx
  | false =>
    exact mem_cons_r x (negL l) (negC R) (negC_mem l R (hp l hl e))

theorem no_fals (F : CNF) (k : Nat) (H : Clause -> Prop) (fam : Family F k H) :
    forall (C : Clause) (p : RProof F C), wd p + 1 <= k -> forall a : Clause, H a -> Not (Falsifies a C) := by
  intro C p
  induction p with
  | ax C h => exact fun _ a ha => fam.cl a ha C h
  | res C1 C2 R v p1 p2 h ih1 ih2 =>
    intro hk a ha hf
    have hw : wd (RProof.res C1 C2 R v p1 p2 h) = mx (mx (wd p1) (wd p2)) R.length := rfl
    have k1 : wd p1 + 1 <= k :=
      Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (le_mx_l _ _) (le_mx_l _ _))) (hw ▸ hk)
    have k2 : wd p2 + 1 <= k :=
      Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (le_mx_r _ _) (le_mx_l _ _))) (hw ▸ hk)
    have kR : (negC R).length + 1 <= k := by
      rw [len_negC]
      exact Nat.le_trans (Nat.succ_le_succ (le_mx_r _ _)) (hw ▸ hk)
    have hb : H (negC R) := fam.sub a (negC R) ha (fun l hl => by
      have t := hf (negL l) (mem_negC l R hl)
      rw [negL_negL] at t
      exact t)
    cases fam.ext (negC R) hb kR v with
    | intro b hg =>
      cases b with
      | false =>
        apply ih1 k1 ((false, v) :: negC R) hg
        exact fals_premise R C1 (false, v) (true, v) h.keep1 (beqLit_refl _)
      | true =>
        apply ih2 k2 ((true, v) :: negC R) hg
        exact fals_premise R C2 (true, v) (false, v) h.keep2 (beqLit_refl _)

/-- Every refutation of F has width at least k. -/
theorem width_lower (F : CNF) (k : Nat) (H : Clause -> Prop) (fam : Family F k H) (p : RProof F []) :
    k <= wd p := by
  cases Nat.decLe k (wd p) with
  | isTrue t => exact t
  | isFalse t =>
    exact absurd (fun l (hl : memL l [] = true) => (Bool.noConfusion hl : memL (negL l) [] = true))
      (no_fals F k H fam [] p (Nat.lt_of_not_le t) [] fam.base)

/-- Tree-like size from a consistent family: more than 2^K nodes when w(F) + K < k. -/
theorem tree_lower (F : CNF) (k K : Nat) (H : Clause -> Prop) (fam : Family F k H)
    (hk : wF F + K + 1 <= k) (p : RProof F []) : Not (p.size <= pw2 K) := by
  intro hs
  cases bsw_tree F K p hs with
  | intro q hq =>
    have t := width_lower F k H fam q
    exact absurd (Nat.le_trans hk (Nat.le_trans t hq)) (Nat.not_succ_le_self _)

end Found.Pnp182

#print axioms Found.Pnp182.negL_negL
#print axioms Found.Pnp182.beqB_not
#print axioms Found.Pnp182.beqLit_negL
#print axioms Found.Pnp182.len_negC
#print axioms Found.Pnp182.mem_negC
#print axioms Found.Pnp182.negC_mem
#print axioms Found.Pnp182.mem_cons_l
#print axioms Found.Pnp182.mem_cons_r
#print axioms Found.Pnp182.fals_premise
#print axioms Found.Pnp182.no_fals
#print axioms Found.Pnp182.width_lower
#print axioms Found.Pnp182.tree_lower
