/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 93. found/Pnp93 -- the middle clause of a resolution proof (proof complexity
  ladder, step 1: general resolution; Beame--Pitassi form of Haken's argument).

  nodes p lists the clauses of a resolution proof p. For a measure f on clauses that is at
  most one on axioms and subadditive along resolution steps, a proof of a clause with
  f > b (b >= 1) contains a clause D with f D <= b < 2 f D. With f = the number of pigeons a
  clause can lose under a restriction (Pnp91) this is the middle clause of the argument.
  Proved:
    * cntI_sub: a count is at most the sum of two counts that cover it;
    * cntI_le_one': a predicate true at no two places counts at most one;
    * root_mem: the proved clause is a node;
    * mid: the middle clause for any such measure;
    * cntP_ax, cntP_res, mid_pigs: the middle clause for the pigeon count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp92

namespace Found.Pnp93

open Found.RootComp (Lit Clause CNF evalClause)
open Found.Pnp62 (memC beqCl ResOK RProof)
open Found.Pnp65 (cntI bv cntI_zero)
open Found.Pnp66 (PHP beqCl_refl)
open Found.Pnp91 (pigsB pigs_res pigs_axiom)

/-- The clauses of a resolution proof (with repetition). -/
def nodes {F : CNF} : {C : Clause} -> RProof F C -> List Clause
  | _, .ax C _ => [C]
  | R, .res _ _ _ _ p1 p2 _ => R :: (nodes p1 ++ nodes p2)

theorem memC_cons_r (D C : Clause) (L : List Clause) (h : memC D L = true) : memC D (C :: L) = true :=
  Found.Pnp62.or_r h

theorem memC_head (C : Clause) (L : List Clause) : memC C (C :: L) = true :=
  Found.Pnp62.or_l (beqCl_refl C)

theorem memC_app_l (D : Clause) (B : List Clause) : forall A : List Clause, memC D A = true -> memC D (A ++ B) = true
  | [], h => Bool.noConfusion h
  | C :: A, h => by
    have h' : (beqCl C D || memC D A) = true := h
    show (beqCl C D || memC D (A ++ B)) = true
    cases e : beqCl C D with
    | true => rfl
    | false => rw [e] at h'; exact memC_app_l D B A h'

theorem memC_app_r (D : Clause) (B : List Clause) : forall A : List Clause, memC D B = true -> memC D (A ++ B) = true
  | [], h => h
  | _ :: A, h => Found.Pnp62.or_r (memC_app_r D B A h)

theorem root_mem {F : CNF} : forall {C : Clause} (p : RProof F C), memC C (nodes p) = true
  | _, .ax C _ => memC_head C []
  | R, .res _ _ _ _ _ _ _ => memC_head R _

theorem bv_or (a b c : Bool) (h : a = true -> b = true \/ c = true) : bv a <= bv b + bv c := by
  cases a with
  | false => exact Nat.zero_le _
  | true =>
    cases h rfl with
    | inl hb => rw [hb]; exact Nat.le_add_right 1 _
    | inr hc => rw [hc]; exact Nat.le_add_left 1 _

theorem add4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm b c d]

theorem cntI_sub (h f g : Nat -> Bool) : forall k, (forall j, j < k -> h j = true -> f j = true \/ g j = true) ->
    cntI h k <= cntI f k + cntI g k
  | 0, _ => Nat.le_refl 0
  | k + 1, hh => by
    show cntI h k + bv (h k) <= (cntI f k + bv (f k)) + (cntI g k + bv (g k))
    rw [add4]
    exact Nat.add_le_add (cntI_sub h f g k (fun j hj => hh j (Nat.lt_succ_of_lt hj)))
      (bv_or _ _ _ (hh k (Nat.lt_succ_self k)))

theorem cntI_le_one' (g : Nat -> Bool) (hu : forall i i', g i = true -> g i' = true -> i = i') :
    forall k, cntI g k <= 1
  | 0 => Nat.zero_le 1
  | k + 1 => by
    show cntI g k + bv (g k) <= 1
    cases e : g k with
    | false => exact cntI_le_one' g hu k
    | true =>
      have z : cntI g k = 0 := cntI_zero g k (fun j hj => by
        cases ej : g j with
        | false => rfl
        | true =>
          have t := hu j k ej e
          rw [t] at hj
          exact absurd hj (Nat.lt_irrefl k))
      rw [z]
      exact Nat.le_refl 1

theorem le_of_lt_le {a b c : Nat} (h1 : b < a) (h2 : a <= c) (h3 : c <= b) : False :=
  Nat.lt_irrefl b (Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3))

/-- The middle clause, for any measure that is at most one on axioms and subadditive. -/
theorem mid (F : CNF) (f : Clause -> Nat) (hax : forall C, memC C F = true -> f C <= 1)
    (hres : forall C1 C2 R v, ResOK C1 C2 v R -> f R <= f C1 + f C2) (b : Nat) (hb : 1 <= b) :
    forall (C : Clause) (p : RProof F C), b < f C ->
      Exists fun D => memC D (nodes p) = true /\ f D <= b /\ b < f D + f D := by
  intro C p
  induction p with
  | ax C h => intro hc; exact absurd (hax C h) (fun t => le_of_lt_le hc t hb)
  | res C1 C2 R v p1 p2 h ih1 ih2 =>
    intro hc
    have up : forall D, (memC D (nodes p1) = true \/ memC D (nodes p2) = true) ->
        memC D (nodes (RProof.res C1 C2 R v p1 p2 h)) = true := by
      intro D hD
      apply memC_cons_r
      cases hD with
      | inl a => exact memC_app_l D _ _ a
      | inr a => exact memC_app_r D _ _ a
    cases Nat.lt_or_ge b (f C1) with
    | inl l1 =>
      cases ih1 l1 with
      | intro D hD => exact Exists.intro D (And.intro (up D (Or.inl hD.1)) hD.2)
    | inr g1 =>
      cases Nat.lt_or_ge b (f C2) with
      | inl l2 =>
        cases ih2 l2 with
        | intro D hD => exact Exists.intro D (And.intro (up D (Or.inr hD.1)) hD.2)
      | inr g2 =>
        have s := Nat.lt_of_lt_of_le hc (hres C1 C2 R v h)
        cases Nat.lt_or_ge (f C1) (f C2) with
        | inl l =>
          refine Exists.intro C2 (And.intro (up C2 (Or.inr (root_mem p2))) (And.intro g2 ?_))
          exact Nat.lt_of_lt_of_le s (Nat.add_le_add_right (Nat.le_of_lt l) _)
        | inr l =>
          refine Exists.intro C1 (And.intro (up C1 (Or.inl (root_mem p1))) (And.intro g1 ?_))
          exact Nat.lt_of_lt_of_le s (Nat.add_le_add_left l _)

/-- The number of pigeons a clause can lose under rho. -/
def cntP (n : Nat) (rho : Nat -> Option Nat) (C : Clause) : Nat := cntI (pigsB n rho C) (n + 1)

theorem cntP_ax (n : Nat) (rho : Nat -> Option Nat) (C : Clause) (hm : memC C (PHP n) = true) :
    cntP n rho C <= 1 :=
  cntI_le_one' _ (fun i i' h h' => pigs_axiom n rho C hm i i' h h') (n + 1)

theorem cntP_res (n : Nat) (rho : Nat -> Option Nat) (C1 C2 R : Clause) (v : Nat) (hr : ResOK C1 C2 v R) :
    cntP n rho R <= cntP n rho C1 + cntP n rho C2 :=
  cntI_sub _ _ _ (n + 1) (fun i _ h => pigs_res n rho C1 C2 R v hr i h)

theorem mid_pigs (n : Nat) (rho : Nat -> Option Nat) (b : Nat) (hb : 1 <= b) (C : Clause)
    (p : RProof (PHP n) C) (hc : b < cntP n rho C) :
    Exists fun D => memC D (nodes p) = true /\ cntP n rho D <= b /\ b < cntP n rho D + cntP n rho D :=
  mid (PHP n) (cntP n rho) (cntP_ax n rho) (cntP_res n rho) b hb C p hc

end Found.Pnp93

#print axioms Found.Pnp93.memC_cons_r
#print axioms Found.Pnp93.memC_head
#print axioms Found.Pnp93.memC_app_l
#print axioms Found.Pnp93.memC_app_r
#print axioms Found.Pnp93.root_mem
#print axioms Found.Pnp93.bv_or
#print axioms Found.Pnp93.add4
#print axioms Found.Pnp93.cntI_sub
#print axioms Found.Pnp93.cntI_le_one'
#print axioms Found.Pnp93.le_of_lt_le
#print axioms Found.Pnp93.mid
#print axioms Found.Pnp93.cntP_ax
#print axioms Found.Pnp93.cntP_res
#print axioms Found.Pnp93.mid_pigs
