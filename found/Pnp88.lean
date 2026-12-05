/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 88. found/Pnp88 -- the swap step of the Beame--Pitassi argument: a clause that
  flips from false to true when a hole passes from one pigeon to another names that pair
  (proof complexity ladder, step 1: general resolution).

  swapM g i i' j: pigeon i takes hole j from pigeon i' (who then has none). If g i = none and
  g i' = some j, the assignments of g and of swapM g i i' j differ only on x(i, j) and
  x(i', j). Proved:
    * asg_diff: where asgP n g and asgP n (swapM ..) differ, the variable is x(i, j) or
      x(i', j);
    * swap_cov: if C is false under g and true under the swap, then C holds (true, x(i, j))
      or (false, x(i', j)) -- the monotone width of C covers (i, j);
    * lit_false_all: every literal of a false clause is false.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp87

namespace Found.Pnp88

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF)
open Found.Pnp62 (memL beqLit beqLit_eq mem_true of_mem)
open Found.Pnp65 (var)
open Found.Pnp66 (findIJ findIJ_some)
open Found.Pnp87 (optEq decA asgP asg_var optEq_of optEq_some)

def selOpt (b : Bool) (x y : Option Nat) : Option Nat := match b with | true => x | false => y

/-- Pigeon i takes hole j; pigeon i' gets none. -/
def swapM (g : Nat -> Option Nat) (i i' j : Nat) : Nat -> Option Nat :=
  fun a => selOpt (Nat.beq a i) (some j) (selOpt (Nat.beq a i') none (g a))

theorem lit_false_all (a : Nat -> Bool) : forall C : Clause, evalClause a C = false ->
    forall l, memL l C = true -> evalLit a l = false := by
  intro C
  induction C with
  | nil => intro _ l h; exact Bool.noConfusion h
  | cons m C ih =>
    intro h l hl
    have h' : (evalLit a m || evalClause a C) = false := h
    have hm : evalLit a m = false := by
      cases e : evalLit a m with
      | false => rfl
      | true => rw [e] at h'; exact Bool.noConfusion h'
    rw [hm] at h'
    have hl' : (beqLit m l || memL l C) = true := hl
    cases e : beqLit m l with
    | true => rw [(beqLit_eq m l e).symm]; exact hm
    | false => rw [e] at hl'; exact ih h' l hl'

theorem asg_diff (n : Nat) (g : Nat -> Option Nat) (i i' j : Nat)
    (hgi : g i = none) (hgi' : g i' = some j) (v : Nat) (hd : asgP n (swapM g i i' j) v = true -> asgP n g v = true -> False)
    (hd2 : asgP n (swapM g i i' j) v = false -> asgP n g v = false -> False) :
    (v = var n i j /\ asgP n (swapM g i i' j) v = true) \/ (v = var n i' j /\ asgP n g v = true) := by
  cases e : findIJ n v (n + 1) with
  | none =>
    have a1 : asgP n (swapM g i i' j) v = false := by show decA _ (findIJ n v (n + 1)) = false; rw [e]; rfl
    have a2 : asgP n g v = false := by show decA _ (findIJ n v (n + 1)) = false; rw [e]; rfl
    exact absurd a2 (hd2 a1)
  | some p =>
    cases p with
    | mk a b =>
      have t := findIJ_some n v (n + 1) a b e
      have r1 : asgP n (swapM g i i' j) v = optEq (swapM g i i' j a) b := by
        show decA _ (findIJ n v (n + 1)) = _; rw [e]; rfl
      have r2 : asgP n g v = optEq (g a) b := by
        show decA _ (findIJ n v (n + 1)) = _; rw [e]; rfl
      cases ea : Nat.beq a i with
      | true =>
        have ai : a = i := Found.Pnp2.beq_eq a i ea
        have s1 : swapM g i i' j a = some j := by show selOpt (Nat.beq a i) _ _ = _; rw [ea]; rfl
        rw [r1, s1] at hd hd2
        rw [r2, ai, hgi] at hd hd2
        cases eb : Nat.beq j b with
        | false =>
          have x1 : optEq (some j) b = false := eb
          exact absurd rfl (hd2 x1)
        | true =>
          have jb : j = b := Found.Pnp2.beq_eq j b eb
          refine Or.inl (And.intro ?_ ?_)
          · rw [t.2.2.symm, ai, jb]
          · rw [r1, s1]; exact eb
      | false =>
        cases ea' : Nat.beq a i' with
        | true =>
          have ai : a = i' := Found.Pnp2.beq_eq a i' ea'
          have s1 : swapM g i i' j a = none := by
            show selOpt (Nat.beq a i) _ (selOpt (Nat.beq a i') none (g a)) = none; rw [ea, ea']; rfl
          rw [r1, s1] at hd hd2
          rw [r2] at hd hd2
          cases eg : optEq (g a) b with
          | false => exact absurd eg (hd2 rfl)
          | true =>
            refine Or.inr (And.intro ?_ ?_)
            · have hjb : j = b := by
                rw [ai, hgi'] at eg
                exact optEq_some j b eg
              rw [t.2.2.symm, ai, hjb]
            · rw [r2]; exact eg
        | false =>
          have s1 : swapM g i i' j a = g a := by
            show selOpt (Nat.beq a i) _ (selOpt (Nat.beq a i') none (g a)) = g a; rw [ea, ea']; rfl
          rw [r1, s1, r2] at hd hd2
          cases eg : optEq (g a) b with
          | false => exact absurd eg (hd2 eg)
          | true => exact absurd eg (hd eg)

/-- The swap step: a clause false under g and true under the swap names (i, j). -/
theorem swap_cov (n : Nat) (g : Nat -> Option Nat) (i i' j : Nat) (hgi : g i = none) (hgi' : g i' = some j)
    (C : Clause) (h0 : evalClause (asgP n g) C = false) (h1 : evalClause (asgP n (swapM g i i' j)) C = true) :
    memL (true, var n i j) C = true \/ memL (false, var n i' j) C = true := by
  cases mem_true _ C h1 with
  | intro l hl =>
    have hf := lit_false_all _ C h0 l hl.1
    cases l with
    | mk pol v =>
      cases pol with
      | true =>
        have a1 : asgP n (swapM g i i' j) v = true := hl.2
        have a2 : asgP n g v = false := hf
        cases asg_diff n g i i' j hgi hgi' v (fun _ h => by rw [a2] at h; exact Bool.noConfusion h)
          (fun h _ => by rw [a1] at h; exact Bool.noConfusion h) with
        | inl r => rw [r.1.symm]; exact Or.inl hl.1
        | inr r => rw [a2] at r; exact Bool.noConfusion r.2
      | false =>
        have a1 : asgP n (swapM g i i' j) v = false := by
          have t : (!asgP n (swapM g i i' j) v) = true := hl.2
          cases e : asgP n (swapM g i i' j) v with
          | false => rfl
          | true => rw [e] at t; exact Bool.noConfusion t
        have a2 : asgP n g v = true := by
          have t : (!asgP n g v) = false := hf
          cases e : asgP n g v with
          | true => rfl
          | false => rw [e] at t; exact Bool.noConfusion t
        cases asg_diff n g i i' j hgi hgi' v (fun h _ => by rw [a1] at h; exact Bool.noConfusion h)
          (fun _ h => by rw [a2] at h; exact Bool.noConfusion h) with
        | inl r => rw [a1] at r; exact Bool.noConfusion r.2
        | inr r => rw [r.1.symm]; exact Or.inr hl.1

end Found.Pnp88

#print axioms Found.Pnp88.lit_false_all
#print axioms Found.Pnp88.asg_diff
#print axioms Found.Pnp88.swap_cov
