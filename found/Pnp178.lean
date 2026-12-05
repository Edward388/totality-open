/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 178. found/Pnp178 -- restricting a resolution proof (Ben-Sasson--Wigderson).

    * restrict: a proof of C from F gives, under v := b, either that C holds (b, v), or a proof
      from restCNF v b F of a clause C' inside C without (!b, v), no larger;
    * nil_of_empty: a clause with no literals is [];
    * root_split: a refutation of F is an axiom [] of F, or splits at its root variable u into
      refutations of F under u := false and u := true whose sizes add up below the size.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp177

namespace Found.Pnp178

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (beqLit memL memC beqLit_eq beqLit_refl RProof ResOK or_l or_r)
open Found.Pnp177 (removeL restCNF mem_removeL removeL_mem rest_mem)

theorem not_mem_ne (l x : Lit) (c : Clause) (hx : memL x c = false) (hl : memL l c = true) : beqLit l x = false := by
  cases e : beqLit l x with
  | false => rfl
  | true =>
    rw [beqLit_eq l x e, hx] at hl
    exact Bool.noConfusion hl

/-- Restriction of a proof. -/
theorem restrict (F : CNF) (v : Nat) (b : Bool) : forall (C : Clause) (p : RProof F C),
    memL (b, v) C = true \/ Exists fun C' => Exists fun q : RProof (restCNF v b F) C' =>
      q.size <= p.size /\ forall l, memL l C' = true -> memL l C = true /\ beqLit l (!b, v) = false := by
  intro C p
  induction p with
  | ax C h =>
    cases e : memL (b, v) C with
    | true => exact Or.inl rfl
    | false =>
      exact Or.inr (Exists.intro _ (Exists.intro (RProof.ax _ (rest_mem v b C e F h))
        (And.intro (Nat.le_refl 1) (fun l hl => mem_removeL _ l C hl))))
  | res C1 C2 R u p1 p2 h ih1 ih2 =>
    have lift1 : memL (b, v) C1 = true -> beqLit (b, v) (true, u) = false -> memL (b, v) R = true :=
      fun hm hb => h.keep1 _ hm hb
    have lift2 : memL (b, v) C2 = true -> beqLit (b, v) (false, u) = false -> memL (b, v) R = true :=
      fun hm hb => h.keep2 _ hm hb
    have sz1 : p1.size <= (RProof.res C1 C2 R u p1 p2 h).size :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
    have sz2 : p2.size <= (RProof.res C1 C2 R u p1 p2 h).size :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)
    -- use a restricted premise directly when its clause already fits in R
    have use1 : forall C' (q : RProof (restCNF v b F) C'), q.size <= p1.size ->
        (forall l, memL l C' = true -> memL l C1 = true /\ beqLit l (!b, v) = false) ->
        (forall l, memL l C' = true -> beqLit l (true, u) = false) ->
        memL (b, v) R = true \/ Exists fun C'' => Exists fun q' : RProof (restCNF v b F) C'' =>
          q'.size <= (RProof.res C1 C2 R u p1 p2 h).size /\
            forall l, memL l C'' = true -> memL l R = true /\ beqLit l (!b, v) = false :=
      fun C' q hq hs hp => Or.inr (Exists.intro C' (Exists.intro q (And.intro (Nat.le_trans hq sz1)
        (fun l hl => And.intro (h.keep1 l (hs l hl).1 (hp l hl)) (hs l hl).2))))
    have use2 : forall C' (q : RProof (restCNF v b F) C'), q.size <= p2.size ->
        (forall l, memL l C' = true -> memL l C2 = true /\ beqLit l (!b, v) = false) ->
        (forall l, memL l C' = true -> beqLit l (false, u) = false) ->
        memL (b, v) R = true \/ Exists fun C'' => Exists fun q' : RProof (restCNF v b F) C'' =>
          q'.size <= (RProof.res C1 C2 R u p1 p2 h).size /\
            forall l, memL l C'' = true -> memL l R = true /\ beqLit l (!b, v) = false :=
      fun C' q hq hs hp => Or.inr (Exists.intro C' (Exists.intro q (And.intro (Nat.le_trans hq sz2)
        (fun l hl => And.intro (h.keep2 l (hs l hl).1 (hp l hl)) (hs l hl).2))))
    cases ih1 with
    | inl s1 =>
      cases e1 : beqLit (b, v) (true, u) with
      | false => exact Or.inl (lift1 s1 e1)
      | true =>
        have hbv : (b, v) = (true, u) := beqLit_eq _ _ e1
        cases ih2 with
        | inl s2 =>
          refine Or.inl (lift2 s2 ?_)
          cases e2 : beqLit (b, v) (false, u) with
          | false => rfl
          | true =>
            rw [beqLit_eq _ _ e2] at hbv
            exact Bool.noConfusion (congrArg Prod.fst hbv)
        | inr r2 =>
          cases r2 with
          | intro C' r2 =>
            cases r2 with
            | intro q hq =>
              refine use2 C' q hq.1 hq.2 (fun l hl => ?_)
              have t := (hq.2 l hl).2
              have hb : b = true := congrArg Prod.fst hbv
              have hv : v = u := congrArg Prod.snd hbv
              rw [hb, hv] at t
              exact t
    | inr r1 =>
      cases r1 with
      | intro C1' r1 =>
        cases r1 with
        | intro q1 hq1 =>
          cases ih2 with
          | inl s2 =>
            cases e2 : beqLit (b, v) (false, u) with
            | false => exact Or.inl (lift2 s2 e2)
            | true =>
              have hbv : (b, v) = (false, u) := beqLit_eq _ _ e2
              refine use1 C1' q1 hq1.1 hq1.2 (fun l hl => ?_)
              have t := (hq1.2 l hl).2
              have hb : b = false := congrArg Prod.fst hbv
              have hv : v = u := congrArg Prod.snd hbv
              rw [hb, hv] at t
              exact t
          | inr r2 =>
            cases r2 with
            | intro C2' r2 =>
              cases r2 with
              | intro q2 hq2 =>
                cases m1 : memL (true, u) C1' with
                | false => exact use1 C1' q1 hq1.1 hq1.2 (fun l hl => not_mem_ne l _ C1' m1 hl)
                | true =>
                  cases m2 : memL (false, u) C2' with
                  | false => exact use2 C2' q2 hq2.1 hq2.2 (fun l hl => not_mem_ne l _ C2' m2 hl)
                  | true =>
                    have hok : ResOK C1' C2' u (removeL (!b, v) R) :=
                      { pos := m1
                        neg := m2
                        keep1 := fun l hl hne => removeL_mem _ l (hq1.2 l hl).2 R (h.keep1 l (hq1.2 l hl).1 hne)
                        keep2 := fun l hl hne => removeL_mem _ l (hq2.2 l hl).2 R (h.keep2 l (hq2.2 l hl).1 hne) }
                    refine Or.inr (Exists.intro _ (Exists.intro (RProof.res C1' C2' _ u q1 q2 hok) (And.intro ?_ ?_)))
                    · exact Nat.succ_le_succ (Nat.add_le_add hq1.1 hq2.1)
                    · exact fun l hl => mem_removeL _ l R hl

theorem nil_of_empty : forall C : Clause, (forall l, memL l C = true -> False) -> C = []
  | [], _ => rfl
  | l :: _, h => absurd (or_l (beqLit_refl l)) (h l)

/-- A refutation splits at its root. -/
theorem root_split (F : CNF) (p : RProof F []) :
    memC [] F = true \/ Exists fun u => Exists fun S1 => Exists fun S2 => S1 + S2 + 1 <= p.size /\
      (Exists fun q1 : RProof (restCNF u false F) [] => q1.size <= S1) /\
      (Exists fun q2 : RProof (restCNF u true F) [] => q2.size <= S2) := by
  cases p with
  | ax _ h => exact Or.inl h
  | res C1 C2 _ u p1 p2 h =>
    refine Or.inr (Exists.intro u (Exists.intro p1.size (Exists.intro p2.size (And.intro (Nat.le_refl _) ?_))))
    have only1 : forall l, memL l C1 = true -> beqLit l (true, u) = true := fun l hl => by
      cases e : beqLit l (true, u) with
      | true => rfl
      | false => exact Bool.noConfusion (h.keep1 l hl e)
    have only2 : forall l, memL l C2 = true -> beqLit l (false, u) = true := fun l hl => by
      cases e : beqLit l (false, u) with
      | true => rfl
      | false => exact Bool.noConfusion (h.keep2 l hl e)
    refine And.intro ?_ ?_
    · cases restrict F u false C1 p1 with
      | inl s =>
        have t := beqLit_eq _ _ (only1 _ s)
        exact Bool.noConfusion (congrArg Prod.fst t)
      | inr r =>
        cases r with
        | intro C' r =>
          cases r with
          | intro q hq =>
            have hC : C' = [] := nil_of_empty C' (fun l hl => by
              have t1 := beqLit_eq _ _ (only1 l (hq.2 l hl).1)
              have t2 := (hq.2 l hl).2
              rw [t1] at t2
              exact Bool.noConfusion (Eq.trans (beqLit_refl _).symm t2))
            subst hC
            exact Exists.intro q hq.1
    · cases restrict F u true C2 p2 with
      | inl s =>
        have t := beqLit_eq _ _ (only2 _ s)
        exact Bool.noConfusion (congrArg Prod.fst t)
      | inr r =>
        cases r with
        | intro C' r =>
          cases r with
          | intro q hq =>
            have hC : C' = [] := nil_of_empty C' (fun l hl => by
              have t1 := beqLit_eq _ _ (only2 l (hq.2 l hl).1)
              have t2 := (hq.2 l hl).2
              rw [t1] at t2
              exact Bool.noConfusion (Eq.trans (beqLit_refl _).symm t2))
            subst hC
            exact Exists.intro q hq.1

end Found.Pnp178

#print axioms Found.Pnp178.not_mem_ne
#print axioms Found.Pnp178.restrict
#print axioms Found.Pnp178.nil_of_empty
#print axioms Found.Pnp178.root_split
