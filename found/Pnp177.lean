/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 177. found/Pnp177 -- width of resolution proofs and restriction of CNFs (first
  tools for the Ben-Sasson--Wigderson width method).

    * mx: maximum of two numbers, with le_mx_l, le_mx_r, mx_le;
    * wd: the width of a resolution proof (longest clause at a node);
    * wF: the width of a CNF (longest clause);
    * removeL x C: C without the literal x, with mem_removeL, removeL_mem, len_removeL;
    * restCNF v b F: F under v := b (clauses holding (b, v) dropped, (!b, v) removed);
    * mem_rest, rest_mem: the clauses of restCNF; wF_rest: restriction does not widen.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp176

namespace Found.Pnp177

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (beqLit memL memC beqCl beqLit_eq beqLit_refl beqCl_eq RProof ResOK or_l or_r)

def mx (a b : Nat) : Nat := cond (Nat.ble a b) b a

theorem le_mx_l (a b : Nat) : a <= mx a b := by
  cases e : Nat.ble a b with
  | true => show a <= cond (Nat.ble a b) b a; rw [e]; exact Nat.le_of_ble_eq_true e
  | false => show a <= cond (Nat.ble a b) b a; rw [e]; exact Nat.le_refl a

theorem le_mx_r (a b : Nat) : b <= mx a b := by
  cases e : Nat.ble a b with
  | true => show b <= cond (Nat.ble a b) b a; rw [e]; exact Nat.le_refl b
  | false =>
    have hn : Not (a <= b) := fun h => by
      have t := Nat.ble_eq_true_of_le h
      rw [e] at t
      exact Bool.noConfusion t
    show b <= cond (Nat.ble a b) b a
    rw [e]
    exact Nat.le_of_lt (Nat.lt_of_not_le hn)

theorem mx_le (a b c : Nat) (ha : a <= c) (hb : b <= c) : mx a b <= c := by
  cases e : Nat.ble a b with
  | true => show cond (Nat.ble a b) b a <= c; rw [e]; exact hb
  | false => show cond (Nat.ble a b) b a <= c; rw [e]; exact ha

/-- Width of a proof. -/
def wd {F : CNF} : {C : Clause} -> RProof F C -> Nat
  | C, .ax _ _ => C.length
  | R, .res _ _ _ _ p1 p2 _ => mx (mx (wd p1) (wd p2)) R.length

theorem len_le_wd {F : CNF} {C : Clause} (p : RProof F C) : C.length <= wd p := by
  cases p with
  | ax _ _ => exact Nat.le_refl _
  | res _ _ _ _ _ _ _ => exact le_mx_r _ _

/-- Width of a CNF. -/
def wF : CNF -> Nat
  | [] => 0
  | C :: F => mx C.length (wF F)

theorem memC_wF (C : Clause) : forall F : CNF, memC C F = true -> C.length <= wF F
  | [], h => Bool.noConfusion h
  | D :: F, h => by
    cases e : beqCl D C with
    | true =>
      rw [← beqCl_eq D C e]
      exact le_mx_l _ _
    | false =>
      have h' : memC C F = true := by
        have t : (beqCl D C || memC C F) = true := h
        rw [e] at t
        exact t
      exact Nat.le_trans (memC_wF C F h') (le_mx_r _ _)

def removeL (x : Lit) : Clause -> Clause
  | [] => []
  | l :: c => cond (beqLit l x) (removeL x c) (l :: removeL x c)

theorem mem_removeL (x l : Lit) : forall c : Clause, memL l (removeL x c) = true ->
    memL l c = true /\ beqLit l x = false
  | [], h => Bool.noConfusion h
  | m :: c, h => by
    cases e : beqLit m x with
    | true =>
      have h' : memL l (removeL x c) = true := by
        have t : memL l (cond (beqLit m x) (removeL x c) (m :: removeL x c)) = true := h
        rw [e] at t
        exact t
      have r := mem_removeL x l c h'
      exact And.intro (or_r r.1) r.2
    | false =>
      have h' : (beqLit m l || memL l (removeL x c)) = true := by
        have t : memL l (cond (beqLit m x) (removeL x c) (m :: removeL x c)) = true := h
        rw [e] at t
        exact t
      cases eb : beqLit m l with
      | true =>
        rw [← beqLit_eq m l eb]
        exact And.intro (or_l (beqLit_refl m)) e
      | false =>
        rw [eb] at h'
        have r := mem_removeL x l c h'
        exact And.intro (or_r r.1) r.2

theorem removeL_mem (x l : Lit) (hx : beqLit l x = false) : forall c : Clause, memL l c = true ->
    memL l (removeL x c) = true
  | [], h => Bool.noConfusion h
  | m :: c, h => by
    have h' : (beqLit m l || memL l c) = true := h
    cases e : beqLit m x with
    | true =>
      show memL l (cond (beqLit m x) (removeL x c) (m :: removeL x c)) = true
      rw [e]
      cases eb : beqLit m l with
      | true =>
        rw [← beqLit_eq m l eb] at hx
        rw [hx] at e
        exact Bool.noConfusion e
      | false =>
        rw [eb] at h'
        exact removeL_mem x l hx c h'
    | false =>
      show memL l (cond (beqLit m x) (removeL x c) (m :: removeL x c)) = true
      rw [e]
      show (beqLit m l || memL l (removeL x c)) = true
      cases eb : beqLit m l with
      | true => rfl
      | false =>
        rw [eb] at h'
        exact or_r (removeL_mem x l hx c h')

theorem len_removeL (x : Lit) : forall c : Clause, (removeL x c).length <= c.length
  | [] => Nat.le_refl 0
  | m :: c => by
    show (cond (beqLit m x) (removeL x c) (m :: removeL x c)).length <= c.length + 1
    cases beqLit m x with
    | true => exact Nat.le_trans (len_removeL x c) (Nat.le_succ _)
    | false => exact Nat.succ_le_succ (len_removeL x c)

/-- F under v := b. -/
def restCNF (v : Nat) (b : Bool) : CNF -> CNF
  | [] => []
  | E :: F => cond (memL (b, v) E) (restCNF v b F) (removeL (!b, v) E :: restCNF v b F)

theorem mem_rest (v : Nat) (b : Bool) (D : Clause) : forall F : CNF, memC D (restCNF v b F) = true ->
    Exists fun E => memC E F = true /\ memL (b, v) E = false /\ D = removeL (!b, v) E
  | [], h => Bool.noConfusion h
  | E :: F, h => by
    cases e : memL (b, v) E with
    | true =>
      have h' : memC D (restCNF v b F) = true := by
        have t : memC D (cond (memL (b, v) E) (restCNF v b F) (removeL (!b, v) E :: restCNF v b F)) = true := h
        rw [e] at t
        exact t
      cases mem_rest v b D F h' with
      | intro E' hE => exact Exists.intro E' (And.intro (or_r hE.1) hE.2)
    | false =>
      have h' : (beqCl (removeL (!b, v) E) D || memC D (restCNF v b F)) = true := by
        have t : memC D (cond (memL (b, v) E) (restCNF v b F) (removeL (!b, v) E :: restCNF v b F)) = true := h
        rw [e] at t
        exact t
      cases ec : beqCl (removeL (!b, v) E) D with
      | true =>
        exact Exists.intro E (And.intro (or_l (Found.Pnp66.beqCl_refl E)) (And.intro e (beqCl_eq _ _ ec).symm))
      | false =>
        rw [ec] at h'
        cases mem_rest v b D F h' with
        | intro E' hE => exact Exists.intro E' (And.intro (or_r hE.1) hE.2)

theorem rest_mem (v : Nat) (b : Bool) (E : Clause) (he : memL (b, v) E = false) : forall F : CNF,
    memC E F = true -> memC (removeL (!b, v) E) (restCNF v b F) = true
  | [], h => Bool.noConfusion h
  | D :: F, h => by
    have h' : (beqCl D E || memC E F) = true := h
    cases ed : memL (b, v) D with
    | true =>
      show memC _ (cond (memL (b, v) D) (restCNF v b F) (removeL (!b, v) D :: restCNF v b F)) = true
      rw [ed]
      cases ec : beqCl D E with
      | true =>
        rw [beqCl_eq D E ec, he] at ed
        exact Bool.noConfusion ed
      | false =>
        rw [ec] at h'
        exact rest_mem v b E he F h'
    | false =>
      show memC _ (cond (memL (b, v) D) (restCNF v b F) (removeL (!b, v) D :: restCNF v b F)) = true
      rw [ed]
      show (beqCl (removeL (!b, v) D) (removeL (!b, v) E) || memC (removeL (!b, v) E) (restCNF v b F)) = true
      cases ec : beqCl D E with
      | true =>
        rw [beqCl_eq D E ec]
        exact or_l (Found.Pnp66.beqCl_refl _)
      | false =>
        rw [ec] at h'
        exact or_r (rest_mem v b E he F h')

theorem wF_rest (v : Nat) (b : Bool) : forall F : CNF, wF (restCNF v b F) <= wF F
  | [] => Nat.le_refl 0
  | E :: F => by
    show wF (cond (memL (b, v) E) (restCNF v b F) (removeL (!b, v) E :: restCNF v b F)) <= mx E.length (wF F)
    cases memL (b, v) E with
    | true => exact Nat.le_trans (wF_rest v b F) (le_mx_r _ _)
    | false =>
      exact mx_le _ _ _ (Nat.le_trans (len_removeL _ E) (le_mx_l _ _)) (Nat.le_trans (wF_rest v b F) (le_mx_r _ _))

end Found.Pnp177

#print axioms Found.Pnp177.le_mx_l
#print axioms Found.Pnp177.le_mx_r
#print axioms Found.Pnp177.mx_le
#print axioms Found.Pnp177.len_le_wd
#print axioms Found.Pnp177.memC_wF
#print axioms Found.Pnp177.mem_removeL
#print axioms Found.Pnp177.removeL_mem
#print axioms Found.Pnp177.len_removeL
#print axioms Found.Pnp177.mem_rest
#print axioms Found.Pnp177.rest_mem
#print axioms Found.Pnp177.wF_rest
