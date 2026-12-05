/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 185. found/Pnp185 -- the list of wide clauses under a restriction, and the choice
  of a literal (tools for the general Ben-Sasson--Wigderson relation).

    * fatB n d C: C carries more than d literals over n variables;
    * Cov n d N Ws: every wide clause of N is in Ws;
    * wsR n d b v Ws: the images removeL (!b, v) C of the clauses of Ws without (b, v) that
      stay wide; len_wsR, sum_wsR (the literal sum drops by the number of clauses holding
      (!b, v)), fat_wsR, cover_wsR (covering passes to the restricted proof);
    * cntL_ge, cntL_remove: one literal counts once;
    * avg_lit: some literal over n variables lies in a (d+1)/(n+n) share of Ws;
    * vars_rest: restriction keeps the variables below n.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp184

namespace Found.Pnp185

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (beqLit memL memC beqCl beqLit_eq beqLit_refl RProof or_l or_r)
open Found.Pnp65 (bv)
open Found.Pnp95 (sumI)
open Found.Pnp96 (sumI_le)
open Found.Pnp97 (lsum lcnt sumI_add amax amax_succ_lt swap)
open Found.Pnp93 (nodes memC_head memC_cons_r)
open Found.Pnp177 (wF removeL restCNF mem_removeL memC_wF wF_rest mem_rest)
open Found.Pnp183 (litOf cntL lit_cover bv_mono cntL_mono cntL_len amax_avg)
open Found.Pnp184 (VarsB NodeInv)

def fatB (n d : Nat) (C : Clause) : Bool := Nat.blt d (cntL n C)

def Cov (n d : Nat) (N Ws : List Clause) : Prop :=
  forall D, memC D N = true -> d < cntL n D -> memC D Ws = true

def wsR (n d : Nat) (b : Bool) (v : Nat) : List Clause -> List Clause
  | [] => []
  | C :: L => cond (!(memL (b, v) C) && fatB n d (removeL (!b, v) C)) (removeL (!b, v) C :: wsR n d b v L) (wsR n d b v L)

theorem blt_of_lt (a b : Nat) (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

theorem lt_of_blt (a b : Nat) (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem sumI_term (h : Nat -> Nat) : forall k i, i < k -> h i <= sumI h k
  | 0, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, i, hi => by
    show h i <= sumI h k + h k
    cases Nat.lt_or_ge i k with
    | inl lt => exact Nat.le_trans (sumI_term h k i lt) (Nat.le_add_right _ _)
    | inr ge =>
      have e : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
      rw [e]
      exact Nat.le_add_left _ _

theorem cntL_ge (n : Nat) (y : Lit) (hy : y.2 < n) (C : Clause) : bv (memL y C) <= cntL n C := by
  cases lit_cover n y hy with
  | intro i hi =>
    have t := sumI_term (fun j => bv (memL (litOf j) C)) (n + n) i hi.1
    rw [hi.2] at t
    exact t

theorem beqLit_symm (a b : Lit) (h : beqLit a b = true) : beqLit b a = true := by
  rw [beqLit_eq a b h]
  exact beqLit_refl b

theorem cntL_remove (n : Nat) (x : Lit) (hx : x.2 < n) (C : Clause) :
    cntL n (removeL x C) + bv (memL x C) <= cntL n C := by
  have pt : forall j, bv (memL (litOf j) (removeL x C)) + bv (beqLit x (litOf j) && memL x C) <=
      bv (memL (litOf j) C) := by
    intro j
    cases e : memL (litOf j) (removeL x C) with
    | true =>
      have r := mem_removeL x (litOf j) C e
      cases eb : beqLit x (litOf j) with
      | true =>
        have t := beqLit_symm _ _ eb
        rw [r.2] at t
        exact Bool.noConfusion t
      | false => rw [r.1]; exact Nat.le_refl 1
    | false =>
      cases eb : beqLit x (litOf j) with
      | false => exact Nat.zero_le _
      | true =>
        rw [← beqLit_eq _ _ eb]
        cases memL x C with
        | false => exact Nat.zero_le _
        | true => exact Nat.le_refl 1
  have s1 : sumI (fun j => bv (memL (litOf j) (removeL x C)) + bv (beqLit x (litOf j) && memL x C)) (n + n) <=
      cntL n C := sumI_le _ _ (n + n) (fun j _ => pt j)
  rw [sumI_add] at s1
  cases lit_cover n x hx with
  | intro i hi =>
    have t := sumI_term (fun j => bv (beqLit x (litOf j) && memL x C)) (n + n) i hi.1
    have e : (beqLit x (litOf i) && memL x C) = memL x C := by
      rw [hi.2, beqLit_refl]
      rfl
    rw [e] at t
    exact Nat.le_trans (Nat.add_le_add_left t _) s1

theorem len_wsR (n d : Nat) (b : Bool) (v : Nat) : forall L : List Clause,
    (wsR n d b v L).length + lcnt (memL (b, v)) L <= L.length
  | [] => Nat.le_refl 0
  | C :: L => by
    have ih := len_wsR n d b v L
    show (cond (!(memL (b, v) C) && fatB n d (removeL (!b, v) C)) (removeL (!b, v) C :: wsR n d b v L)
      (wsR n d b v L)).length + (bv (memL (b, v) C) + lcnt (memL (b, v)) L) <= L.length + 1
    cases memL (b, v) C with
    | true =>
      show (wsR n d b v L).length + (1 + lcnt (memL (b, v)) L) <= L.length + 1
      rw [Nat.add_comm 1, ← Nat.add_assoc]
      exact Nat.succ_le_succ ih
    | false =>
      show (cond (fatB n d (removeL (!b, v) C)) (removeL (!b, v) C :: wsR n d b v L)
        (wsR n d b v L)).length + (0 + lcnt (memL (b, v)) L) <= L.length + 1
      rw [Nat.zero_add]
      cases fatB n d (removeL (!b, v) C) with
      | true =>
        show (wsR n d b v L).length + 1 + lcnt (memL (b, v)) L <= L.length + 1
        rw [Nat.add_right_comm]
        exact Nat.succ_le_succ ih
      | false => exact Nat.le_trans ih (Nat.le_succ _)

theorem add4' (a b c e : Nat) : a + b + (c + e) = (a + c) + (b + e) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c e, ← Nat.add_assoc]

theorem sum_wsR (n d : Nat) (b : Bool) (v : Nat) (hv : v < n) : forall L : List Clause,
    lsum (cntL n) (wsR n d b v L) + lcnt (memL (!b, v)) L <= lsum (cntL n) L
  | [] => Nat.le_refl 0
  | C :: L => by
    have ih := sum_wsR n d b v hv L
    have one : lsum (cntL n) (wsR n d b v (C :: L)) + bv (memL (!b, v) C) <=
        lsum (cntL n) (wsR n d b v L) + cntL n C := by
      show lsum (cntL n) (cond (!(memL (b, v) C) && fatB n d (removeL (!b, v) C))
        (removeL (!b, v) C :: wsR n d b v L) (wsR n d b v L)) + bv (memL (!b, v) C) <= _
      cases memL (b, v) C with
      | true => exact Nat.add_le_add_left (cntL_ge n (!b, v) hv C) _
      | false =>
        show lsum (cntL n) (cond (fatB n d (removeL (!b, v) C))
          (removeL (!b, v) C :: wsR n d b v L) (wsR n d b v L)) + bv (memL (!b, v) C) <= _
        cases fatB n d (removeL (!b, v) C) with
        | true =>
          show cntL n (removeL (!b, v) C) + lsum (cntL n) (wsR n d b v L) + bv (memL (!b, v) C) <= _
          rw [Nat.add_right_comm, Nat.add_comm (lsum (cntL n) (wsR n d b v L))]
          exact Nat.add_le_add_right (cntL_remove n (!b, v) hv C) _
        | false =>
          exact Nat.add_le_add_left (Nat.le_trans (Nat.le_add_left _ _) (cntL_remove n (!b, v) hv C)) _
    show lsum (cntL n) (wsR n d b v (C :: L)) + (bv (memL (!b, v) C) + lcnt (memL (!b, v)) L) <=
      cntL n C + lsum (cntL n) L
    rw [← Nat.add_assoc]
    have t2 : lsum (cntL n) (wsR n d b v L) + cntL n C + lcnt (memL (!b, v)) L <= cntL n C + lsum (cntL n) L := by
      rw [Nat.add_right_comm]
      exact Nat.le_trans (Nat.add_le_add_right ih _) (Nat.le_of_eq (Nat.add_comm _ _))
    exact Nat.le_trans (Nat.add_le_add_right one _) t2

theorem fat_wsR (n d : Nat) (b : Bool) (v : Nat) : forall L : List Clause,
    (d + 1) * (wsR n d b v L).length <= lsum (cntL n) (wsR n d b v L)
  | [] => Nat.le_refl 0
  | C :: L => by
    have ih := fat_wsR n d b v L
    show (d + 1) * (cond (!(memL (b, v) C) && fatB n d (removeL (!b, v) C)) (removeL (!b, v) C :: wsR n d b v L)
      (wsR n d b v L)).length <= lsum (cntL n) (cond (!(memL (b, v) C) && fatB n d (removeL (!b, v) C))
        (removeL (!b, v) C :: wsR n d b v L) (wsR n d b v L))
    cases memL (b, v) C with
    | true => exact ih
    | false =>
      cases e : fatB n d (removeL (!b, v) C) with
      | false => exact ih
      | true =>
        show (d + 1) * ((wsR n d b v L).length + 1) <= cntL n (removeL (!b, v) C) + lsum (cntL n) (wsR n d b v L)
        rw [Nat.mul_succ, Nat.add_comm]
        exact Nat.add_le_add (lt_of_blt _ _ e) ih

theorem mem_wsR (n d : Nat) (b : Bool) (v : Nat) (E : Clause) (hE : memL (b, v) E = false)
    (hf : d < cntL n (removeL (!b, v) E)) : forall L : List Clause, memC E L = true ->
    memC (removeL (!b, v) E) (wsR n d b v L) = true
  | [], h => Bool.noConfusion h
  | C :: L, h => by
    have h' : (beqCl C E || memC E L) = true := h
    show memC (removeL (!b, v) E) (cond (!(memL (b, v) C) && fatB n d (removeL (!b, v) C))
      (removeL (!b, v) C :: wsR n d b v L) (wsR n d b v L)) = true
    cases ec : beqCl C E with
    | true =>
      have ce : C = E := Found.Pnp62.beqCl_eq C E ec
      rw [ce, hE, show fatB n d (removeL (!b, v) E) = true from blt_of_lt _ _ hf]
      exact memC_head _ _
    | false =>
      rw [ec] at h'
      have r := mem_wsR n d b v E hE hf L h'
      cases (!(memL (b, v) C) && fatB n d (removeL (!b, v) C)) with
      | true => exact memC_cons_r _ _ _ r
      | false => exact r

theorem cover_wsR (n d : Nat) (F : CNF) (b : Bool) (v : Nat) (hw : wF F <= d) (Np Nq Ws : List Clause)
    (hI : NodeInv F v b Np Nq) (hC : Cov n d Np Ws) : Cov n d Nq (wsR n d b v Ws) := by
  intro D hD hf
  cases hI D hD with
  | inl t =>
    have a : cntL n D <= d :=
      Nat.le_trans (cntL_len n D) (Nat.le_trans (memC_wF D _ t) (Nat.le_trans (wF_rest v b F) hw))
    exact absurd (Nat.lt_of_lt_of_le hf a) (Nat.lt_irrefl d)
  | inr t =>
    cases t with
    | intro E hE =>
      have hf' : d < cntL n (removeL (!b, v) E) := by rw [← hE.2.2]; exact hf
      have hE' : d < cntL n E := Nat.lt_of_lt_of_le hf' (cntL_mono n _ E (fun l hl => (mem_removeL _ l E hl).1))
      rw [hE.2.2]
      exact mem_wsR n d b v E hE.2.1 hf' Ws (hC E hE.1 hE')

theorem avg_gen (h : Nat -> Nat) (A : Nat) (hA : 1 <= A) : forall k, A <= sumI h k ->
    Exists fun i => i < k /\ A <= k * h i
  | 0, t => absurd (Nat.le_trans hA t) (Nat.not_succ_le_zero 0)
  | k + 1, t => Exists.intro (amax h (k + 1)) (And.intro (amax_succ_lt h k) (Nat.le_trans t (amax_avg h (k + 1))))

/-- Some literal lies in many wide clauses. -/
theorem avg_lit (n d : Nat) (Ws : List Clause) (h1 : 1 <= Ws.length)
    (hW : (d + 1) * Ws.length <= lsum (cntL n) Ws) :
    Exists fun i => i < n + n /\ (d + 1) * Ws.length <= (n + n) * lcnt (memL (litOf i)) Ws := by
  have e : lsum (cntL n) Ws = sumI (fun i => lcnt (memL (litOf i)) Ws) (n + n) :=
    swap (fun D i => bv (memL (litOf i) D)) (n + n) Ws
  rw [e] at hW
  have hA : 1 <= (d + 1) * Ws.length :=
    Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le d))))
  exact avg_gen _ _ hA (n + n) hW

theorem vars_rest (n : Nat) (F : CNF) (hF : VarsB n F) (v : Nat) (b : Bool) : VarsB n (restCNF v b F) := by
  intro D hD l hl
  cases mem_rest v b D F hD with
  | intro E hE =>
    rw [hE.2.2] at hl
    exact hF E hE.1 l (mem_removeL _ l E hl).1

end Found.Pnp185

#print axioms Found.Pnp185.blt_of_lt
#print axioms Found.Pnp185.lt_of_blt
#print axioms Found.Pnp185.sumI_term
#print axioms Found.Pnp185.cntL_ge
#print axioms Found.Pnp185.beqLit_symm
#print axioms Found.Pnp185.cntL_remove
#print axioms Found.Pnp185.len_wsR
#print axioms Found.Pnp185.add4'
#print axioms Found.Pnp185.sum_wsR
#print axioms Found.Pnp185.fat_wsR
#print axioms Found.Pnp185.mem_wsR
#print axioms Found.Pnp185.cover_wsR
#print axioms Found.Pnp185.avg_gen
#print axioms Found.Pnp185.avg_lit
#print axioms Found.Pnp185.vars_rest
