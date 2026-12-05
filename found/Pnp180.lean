/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 180. found/Pnp180 -- replacing axioms by derivations, and the combining step of
  Ben-Sasson--Wigderson.

    * subst: if every clause of G has a proof from F of a sub-clause of width <= W, every proof
      from G of width <= W gives a proof from F of a sub-clause of width <= W;
    * combine: if F under v := b has a refutation of width <= W - 1, F under v := !b has one of
      width <= W, and w(F) <= W, then F has a refutation of width <= W.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp179

namespace Found.Pnp180

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (beqLit memL memC beqLit_eq beqLit_refl RProof ResOK or_l or_r)
open Found.Pnp177 (mx le_mx_l le_mx_r mx_le wd wF memC_wF removeL restCNF removeL_mem mem_rest len_removeL)
open Found.Pnp178 (not_mem_ne nil_of_empty)
open Found.Pnp179 (lift)

def Sub (C D : Clause) : Prop := forall l, memL l C = true -> memL l D = true

/-- Replacing the axioms of G by derivations from F. -/
theorem subst (F G : CNF) (W : Nat)
    (hG : forall D, memC D G = true -> Exists fun D' => Exists fun q : RProof F D' => wd q <= W /\ Sub D' D) :
    forall (C : Clause) (p : RProof G C), wd p <= W ->
      Exists fun C' => Exists fun q : RProof F C' => wd q <= W /\ Sub C' C := by
  intro C p
  induction p with
  | ax D h => exact fun _ => hG D h
  | res C1 C2 R u p1 p2 h ih1 ih2 =>
    intro hw
    have w1 : wd p1 <= W := Nat.le_trans (Nat.le_trans (le_mx_l _ _) (le_mx_l _ _)) hw
    have w2 : wd p2 <= W := Nat.le_trans (Nat.le_trans (le_mx_r _ _) (le_mx_l _ _)) hw
    have wR : R.length <= W := Nat.le_trans (le_mx_r _ _) hw
    cases ih1 w1 with
    | intro C1' r1 =>
      cases r1 with
      | intro q1 hq1 =>
        cases ih2 w2 with
        | intro C2' r2 =>
          cases r2 with
          | intro q2 hq2 =>
            cases m1 : memL (true, u) C1' with
            | false =>
              exact Exists.intro C1' (Exists.intro q1 (And.intro hq1.1
                (fun l hl => h.keep1 l (hq1.2 l hl) (not_mem_ne l _ C1' m1 hl))))
            | true =>
              cases m2 : memL (false, u) C2' with
              | false =>
                exact Exists.intro C2' (Exists.intro q2 (And.intro hq2.1
                  (fun l hl => h.keep2 l (hq2.2 l hl) (not_mem_ne l _ C2' m2 hl))))
              | true =>
                have hok : ResOK C1' C2' u R :=
                  { pos := m1
                    neg := m2
                    keep1 := fun l hl hne => h.keep1 l (hq1.2 l hl) hne
                    keep2 := fun l hl hne => h.keep2 l (hq2.2 l hl) hne }
                exact Exists.intro R (Exists.intro (RProof.res C1' C2' R u q1 q2 hok)
                  (And.intro (mx_le _ _ _ (mx_le _ _ _ hq1.1 hq2.1) wR) (fun _ hl => hl)))

theorem nn (b : Bool) : (!!b) = b := by
  cases b with
  | false => rfl
  | true => rfl

/-- The combining step. -/
theorem combine (F : CNF) (v : Nat) (b : Bool) (W : Nat) (pA : RProof (restCNF v b F) []) (hA : wd pA + 1 <= W)
    (pB : RProof (restCNF v (!b) F) []) (hB : wd pB <= W) (hF : wF F <= W) :
    Exists fun q : RProof F [] => wd q <= W := by
  cases lift F v b [] pA with
  | intro C r =>
    cases r with
    | intro q0 hq0 =>
      have hw0 : wd q0 <= W := Nat.le_trans hq0.1 (mx_le _ _ _ hA hF)
      have only : forall l, memL l C = true -> beqLit l (!b, v) = true := fun l hl => by
        cases hq0.2 l hl with
        | inl h0 => exact Bool.noConfusion h0
        | inr hx => exact hx
      cases hC : C with
      | nil =>
        subst hC
        exact Exists.intro q0 hw0
      | cons l0 rest =>
        have hx : memL (!b, v) C = true := by
          rw [hC]
          show (beqLit l0 (!b, v) || memL (!b, v) rest) = true
          rw [only l0 (by rw [hC]; exact or_l (beqLit_refl l0))]
          rfl
        have hG : forall D, memC D (restCNF v (!b) F) = true ->
            Exists fun D' => Exists fun q : RProof F D' => wd q <= W /\ Sub D' D := by
          intro D hD
          cases mem_rest v (!b) D F hD with
          | intro E hE =>
            have hEF := hE.1
            have hDE : D = removeL (b, v) E := by rw [hE.2.2, nn]
            have hEw : E.length <= W := Nat.le_trans (memC_wF E F hEF) hF
            have hDw : D.length <= W := by rw [hDE]; exact Nat.le_trans (len_removeL _ E) hEw
            cases mE : memL (b, v) E with
            | false =>
              refine Exists.intro E (Exists.intro (RProof.ax E hEF) (And.intro hEw (fun l hl => ?_)))
              rw [hDE]
              exact removeL_mem _ l (not_mem_ne l _ E mE hl) E hl
            | true =>
              have vac : forall l, memL l C = true -> beqLit l (!b, v) = false -> memL l D = true :=
                fun l hl hne => by rw [only l hl] at hne; exact Bool.noConfusion hne
              have keepE : forall l, memL l E = true -> beqLit l (b, v) = false -> memL l D = true :=
                fun l hl hne => by rw [hDE]; exact removeL_mem _ l hne E hl
              cases b with
              | true =>
                have hok : ResOK E C v D :=
                  { pos := mE, neg := hx, keep1 := keepE, keep2 := vac }
                exact Exists.intro D (Exists.intro (RProof.res E C D v (RProof.ax E hEF) q0 hok)
                  (And.intro (mx_le _ _ _ (mx_le _ _ _ hEw hw0) hDw) (fun _ hl => hl)))
              | false =>
                have hok : ResOK C E v D :=
                  { pos := hx, neg := mE, keep1 := vac, keep2 := keepE }
                exact Exists.intro D (Exists.intro (RProof.res C E D v q0 (RProof.ax E hEF) hok)
                  (And.intro (mx_le _ _ _ (mx_le _ _ _ hw0 hEw) hDw) (fun _ hl => hl)))
        cases subst F (restCNF v (!b) F) W hG [] pB hB with
        | intro C' r' =>
          cases r' with
          | intro q hq =>
            have hC' : C' = [] := nil_of_empty C' (fun l hl => Bool.noConfusion (hq.2 l hl))
            subst hC'
            exact Exists.intro q hq.1

end Found.Pnp180

#print axioms Found.Pnp180.subst
#print axioms Found.Pnp180.nn
#print axioms Found.Pnp180.combine
