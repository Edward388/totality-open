/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 100. found/Pnp100 -- the size bound for resolution refutations of the
  pigeonhole principle, in parametric form (proof complexity ladder, step 1: general
  resolution; Haken 1985, in the form of Beame--Pitassi 1996).

  dd L removes repeated clauses (beqCl), so (dd (nodes p)).length is the number of distinct
  clauses of a proof p. For a refutation p of PHP(n + 1, n), numbers with M = n (n + 1) =
  N + L, n + 1 = t + r, 1 <= b < t, and L <= s u whenever s + u = t and s <= b < 2 s:
      M ^ r <= (number of distinct clauses of p) * N ^ r.
  Proved:
    * dd_mem, dd_len: the list of distinct clauses;
    * lcnt_pos: a member that passes the test counts;
    * fin: every good restriction with t remaining pigeons has a wide alive clause (the
      middle clause, Pnp93, with its width, Pnp95);
    * haken: the parametric size bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp99

namespace Found.Pnp100

open Found.RootComp (Clause)
open Found.Pnp62 (memC beqCl RProof)
open Found.Pnp65 (cntI bv)
open Found.Pnp66 (PHP)
open Found.Pnp93 (nodes cntP mid_pigs memC_head memC_cons_r)
open Found.Pnp94 (freeH remP Good cntP_nil)
open Found.Pnp95 (covCnt nonP width split_rem)
open Found.Pnp97 (lcnt)
open Found.Pnp98 (K wa consIf)
open Found.Pnp99 (iter0)

/-- Distinct clauses. -/
def dd : List Clause -> List Clause
  | [] => []
  | C :: L => consIf (!(memC C (dd L))) C (dd L)

theorem dd_keep (C D : Clause) (L : List Clause) (h : memC D (dd L) = true) : memC D (dd (C :: L)) = true := by
  show memC D (consIf (!(memC C (dd L))) C (dd L)) = true
  cases memC C (dd L) with
  | true => exact h
  | false => exact memC_cons_r D C _ h

theorem dd_mem (D : Clause) : forall L : List Clause, memC D L = true -> memC D (dd L) = true
  | [], h => h
  | C :: L, h => by
    have h' : (beqCl C D || memC D L) = true := h
    cases e : beqCl C D with
    | false =>
      rw [e] at h'
      exact dd_keep C D L (dd_mem D L h')
    | true =>
      have cd : C = D := Found.Pnp62.beqCl_eq C D e
      rw [cd.symm]
      show memC C (consIf (!(memC C (dd L))) C (dd L)) = true
      cases ec : memC C (dd L) with
      | true => exact ec
      | false => exact memC_head C _

theorem dd_len : forall L : List Clause, (dd L).length <= L.length
  | [] => Nat.le_refl 0
  | C :: L => by
    show (consIf (!(memC C (dd L))) C (dd L)).length <= L.length + 1
    cases memC C (dd L) with
    | true => exact Nat.le_trans (dd_len L) (Nat.le_succ _)
    | false => exact Nat.succ_le_succ (dd_len L)

theorem lcnt_pos (p : Clause -> Bool) (D : Clause) (hp : p D = true) :
    forall Ws : List Clause, memC D Ws = true -> 1 <= lcnt p Ws
  | [], h => Bool.noConfusion h
  | C :: Ws, h => by
    show 1 <= bv (p C) + lcnt p Ws
    have h' : (beqCl C D || memC D Ws) = true := h
    cases e : beqCl C D with
    | false =>
      rw [e] at h'
      exact Nat.le_trans (lcnt_pos p D hp Ws h') (Nat.le_add_left _ _)
    | true =>
      rw [Found.Pnp62.beqCl_eq C D e, hp]
      exact Nat.le_add_right 1 _

/-- Every good restriction with t remaining pigeons has a wide alive clause. -/
theorem fin (n L t b : Nat) (p : RProof (PHP n) []) (Ws : List Clause)
    (hWs : forall D, memC D (nodes p) = true -> memC D Ws = true) (hb : 1 <= b) (hbt : b < t)
    (hw : forall s u, s + u = t -> s <= b -> b < s + s -> L <= s * u)
    (rho : Nat -> Option Nat) (hg : Good n rho) (hR : cntI (remP rho) (n + 1) = t) : 1 <= K n rho L Ws := by
  have c0 : cntP n rho [] = t := (cntP_nil n rho hg).trans hR
  cases mid_pigs n rho b hb [] p (by rw [c0]; exact hbt) with
  | intro D hD =>
    have sp : cntP n rho D + cntI (nonP n rho D) (n + 1) = t := (split_rem n rho D).trans hR
    have lw : L <= covCnt n rho D := Nat.le_trans (hw _ _ sp hD.2.1 hD.2.2) (width n rho D)
    have s1 : 1 <= cntP n rho D := by
      cases Nat.lt_or_ge 0 (cntP n rho D) with
      | inl l => exact l
      | inr r =>
        have z := Found.Pnp66.le_zero_eq r
        have t2 := hD.2.2
        rw [z] at t2
        exact absurd t2 (Nat.not_lt_zero b)
    have w : wa n rho L D = true := by
      show (Nat.ble 1 (cntP n rho D) && Nat.ble L (covCnt n rho D)) = true
      rw [Nat.ble_eq_true_of_le s1, Nat.ble_eq_true_of_le lw]
      rfl
    exact lcnt_pos _ D w Ws (hWs D hD.1)

/-- The parametric size bound. -/
theorem haken (n N L t r b : Nat) (p : RProof (PHP n) []) (hM : N + L = n * (n + 1)) (hL : 1 <= L)
    (hb : 1 <= b) (hbt : b < t) (hn : n + 1 = t + r)
    (hw : forall s u, s + u = t -> s <= b -> b < s + s -> L <= s * u) :
    (n * (n + 1)) ^ r <= (dd (nodes p)).length * N ^ r :=
  iter0 n N L t r (dd (nodes p)) hM hL (Nat.lt_of_le_of_lt (Nat.zero_le b) hbt) hn
    (fun rho hg _ hR => fin n L t b p (dd (nodes p)) (fun D h => dd_mem D _ h) hb hbt hw rho hg hR)

end Found.Pnp100

#print axioms Found.Pnp100.dd_keep
#print axioms Found.Pnp100.dd_mem
#print axioms Found.Pnp100.dd_len
#print axioms Found.Pnp100.lcnt_pos
#print axioms Found.Pnp100.fin
#print axioms Found.Pnp100.haken
