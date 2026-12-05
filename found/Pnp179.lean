/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 179. found/Pnp179 -- lifting a proof from a restricted CNF back to the CNF
  (Ben-Sasson--Wigderson): a proof of C from F under v := b gives a proof from F of a clause
  inside C plus the literal (!b, v), with width at most max(width + 1, w(F)).

    * memL_app_l, memL_app_r, memL_app, memL_single: membership in appended clauses;
    * mx_mono: monotonicity of mx;
    * lift: the lifting.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp178

namespace Found.Pnp179

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (beqLit memL memC beqLit_eq beqLit_refl RProof ResOK or_l or_r)
open Found.Pnp177 (mx le_mx_l le_mx_r mx_le wd wF memC_wF removeL restCNF mem_removeL mem_rest)
open Found.Pnp178 (not_mem_ne)

theorem memL_app_l (l : Lit) (B : Clause) : forall A : Clause, memL l A = true -> memL l (A ++ B) = true
  | [], h => Bool.noConfusion h
  | m :: A, h => by
    show (beqLit m l || memL l (A ++ B)) = true
    have h' : (beqLit m l || memL l A) = true := h
    cases e : beqLit m l with
    | true => rfl
    | false =>
      rw [e] at h'
      exact memL_app_l l B A h'

theorem memL_app_r (l : Lit) (B : Clause) : forall A : Clause, memL l B = true -> memL l (A ++ B) = true
  | [], h => h
  | _ :: A, h => or_r (memL_app_r l B A h)

theorem memL_app (l : Lit) (B : Clause) : forall A : Clause, memL l (A ++ B) = true -> memL l A = true \/ memL l B = true
  | [], h => Or.inr h
  | m :: A, h => by
    have h' : (beqLit m l || memL l (A ++ B)) = true := h
    cases e : beqLit m l with
    | true => exact Or.inl (or_l e)
    | false =>
      rw [e] at h'
      cases memL_app l B A h' with
      | inl h1 => exact Or.inl (or_r h1)
      | inr h2 => exact Or.inr h2

theorem memL_single (l x : Lit) (h : memL l [x] = true) : beqLit l x = true := by
  have h' : (beqLit x l || false) = true := h
  cases e : beqLit x l with
  | true => rw [beqLit_eq x l e]; exact beqLit_refl l
  | false => rw [e] at h'; exact Bool.noConfusion h'

theorem mx_mono (a a' c : Nat) (h : a <= a') : mx a c <= mx a' c :=
  mx_le _ _ _ (Nat.le_trans h (le_mx_l _ _)) (le_mx_r _ _)

theorem len_app1 (R : Clause) (x : Lit) : (R ++ [x]).length = R.length + 1 := by
  induction R with
  | nil => rfl
  | cons m R ih => exact congrArg Nat.succ ih

/-- Lifting a proof from F under v := b back to F. -/
theorem lift (F : CNF) (v : Nat) (b : Bool) : forall (C : Clause) (p : RProof (restCNF v b F) C),
    Exists fun C'' => Exists fun q : RProof F C'' => wd q <= mx (wd p + 1) (wF F) /\
      forall l, memL l C'' = true -> memL l C = true \/ beqLit l (!b, v) = true := by
  intro C p
  induction p with
  | ax D h =>
    cases mem_rest v b D F h with
    | intro E hE =>
      refine Exists.intro E (Exists.intro (RProof.ax E hE.1) (And.intro ?_ ?_))
      · exact Nat.le_trans (memC_wF E F hE.1) (le_mx_r _ _)
      · intro l hl
        cases e : beqLit l (!b, v) with
        | true => exact Or.inr rfl
        | false =>
          refine Or.inl ?_
          rw [hE.2.2]
          exact Found.Pnp177.removeL_mem _ l e E hl
  | res C1 C2 R u p1 p2 h ih1 ih2 =>
    have w1 : wd p1 <= wd (RProof.res C1 C2 R u p1 p2 h) := Nat.le_trans (le_mx_l _ _) (le_mx_l _ _)
    have w2 : wd p2 <= wd (RProof.res C1 C2 R u p1 p2 h) := Nat.le_trans (le_mx_r _ _) (le_mx_l _ _)
    have wR : R.length <= wd (RProof.res C1 C2 R u p1 p2 h) := le_mx_r _ _
    cases ih1 with
    | intro C1' r1 =>
      cases r1 with
      | intro q1 hq1 =>
        cases ih2 with
        | intro C2' r2 =>
          cases r2 with
          | intro q2 hq2 =>
            cases m1 : memL (true, u) C1' with
            | false =>
              refine Exists.intro C1' (Exists.intro q1 (And.intro
                (Nat.le_trans hq1.1 (mx_mono _ _ _ (Nat.succ_le_succ w1))) (fun l hl => ?_)))
              cases hq1.2 l hl with
              | inl hc => exact Or.inl (h.keep1 l hc (not_mem_ne l _ C1' m1 hl))
              | inr hx => exact Or.inr hx
            | true =>
              cases m2 : memL (false, u) C2' with
              | false =>
                refine Exists.intro C2' (Exists.intro q2 (And.intro
                  (Nat.le_trans hq2.1 (mx_mono _ _ _ (Nat.succ_le_succ w2))) (fun l hl => ?_)))
                cases hq2.2 l hl with
                | inl hc => exact Or.inl (h.keep2 l hc (not_mem_ne l _ C2' m2 hl))
                | inr hx => exact Or.inr hx
              | true =>
                have back : forall l, beqLit l (!b, v) = true -> memL l (R ++ [(!b, v)]) = true := fun l hx => by
                  rw [beqLit_eq _ _ hx]
                  exact memL_app_r _ _ R (or_l (beqLit_refl _))
                have hok : ResOK C1' C2' u (R ++ [(!b, v)]) :=
                  { pos := m1
                    neg := m2
                    keep1 := fun l hl hne => by
                      cases hq1.2 l hl with
                      | inl hc => exact memL_app_l l _ R (h.keep1 l hc hne)
                      | inr hx => exact back l hx
                    keep2 := fun l hl hne => by
                      cases hq2.2 l hl with
                      | inl hc => exact memL_app_l l _ R (h.keep2 l hc hne)
                      | inr hx => exact back l hx }
                refine Exists.intro _ (Exists.intro (RProof.res C1' C2' _ u q1 q2 hok) (And.intro ?_ ?_))
                · show mx (mx (wd q1) (wd q2)) (R ++ [(!b, v)]).length <= _
                  rw [len_app1]
                  refine mx_le _ _ _ (mx_le _ _ _ ?_ ?_) ?_
                  · exact Nat.le_trans hq1.1 (mx_mono _ _ _ (Nat.succ_le_succ w1))
                  · exact Nat.le_trans hq2.1 (mx_mono _ _ _ (Nat.succ_le_succ w2))
                  · exact Nat.le_trans (Nat.succ_le_succ wR) (le_mx_l _ _)
                · intro l hl
                  cases memL_app l _ R hl with
                  | inl hr => exact Or.inl hr
                  | inr hs => exact Or.inr (memL_single l _ hs)

end Found.Pnp179

#print axioms Found.Pnp179.memL_app_l
#print axioms Found.Pnp179.memL_app_r
#print axioms Found.Pnp179.memL_app
#print axioms Found.Pnp179.memL_single
#print axioms Found.Pnp179.mx_mono
#print axioms Found.Pnp179.len_app1
#print axioms Found.Pnp179.lift
