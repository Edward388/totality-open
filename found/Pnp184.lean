/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 184. found/Pnp184 -- the two proof transformations of the general
  Ben-Sasson--Wigderson relation.

    * VarsB n F: all variables of F are below n;
    * canon_var: the canonical clause has variables below n;
    * normal: a proof from F (VarsB n F) whose nodes carry at most M literals over n variables
      gives a proof of a subclause of width at most max(M, w(F)) (canonical clauses at
      resolution nodes); normal_ref for refutations;
    * NodeInv: every node of the restricted proof is a clause of restCNF v b F or the image
      removeL (!b, v) E of a node E of the original proof without (b, v);
    * restrictE: restriction of a proof with that node invariant.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp183

namespace Found.Pnp184

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (beqLit memL memC beqCl beqLit_eq beqLit_refl RProof ResOK or_l or_r)
open Found.Pnp65 (bv)
open Found.Pnp66 (memC_app)
open Found.Pnp93 (nodes memC_head memC_cons_r memC_app_l memC_app_r root_mem)
open Found.Pnp177 (wd wF mx le_mx_l le_mx_r mx_le memC_wF removeL restCNF mem_removeL removeL_mem rest_mem)
open Found.Pnp178 (not_mem_ne nil_of_empty)
open Found.Pnp183 (litOf code code_litOf cntL canon canonK canon_len mem_canon canon_mem)

def VarsB (n : Nat) (F : CNF) : Prop := forall E, memC E F = true -> forall l, memL l E = true -> l.2 < n

theorem code_lt (n : Nat) (l : Lit) (h : code l < n + n) : l.2 < n := by
  cases Nat.lt_or_ge l.2 n with
  | inl t => exact t
  | inr t =>
    have a : n + n <= code l := Nat.le_trans (Nat.add_le_add t t) (Nat.le_add_right _ _)
    exact absurd (Nat.lt_of_lt_of_le h a) (Nat.lt_irrefl _)

theorem canonK_var (C : Clause) (l : Lit) : forall k, memL l (canonK C k) = true -> code l < k
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    have h' : memL l (cond (memL (litOf k) C) (litOf k :: canonK C k) (canonK C k)) = true := h
    cases e : memL (litOf k) C with
    | false => rw [e] at h'; exact Nat.lt_succ_of_lt (canonK_var C l k h')
    | true =>
      rw [e] at h'
      have h2 : (beqLit (litOf k) l || memL l (canonK C k)) = true := h'
      cases eb : beqLit (litOf k) l with
      | true =>
        rw [← beqLit_eq _ _ eb, code_litOf]
        exact Nat.lt_succ_self k
      | false => rw [eb] at h2; exact Nat.lt_succ_of_lt (canonK_var C l k h2)

theorem canon_var (n : Nat) (C : Clause) (l : Lit) (h : memL l (canon n C) = true) : l.2 < n :=
  code_lt n l (canonK_var C l (n + n) h)

theorem nodes1 {F : CNF} {C1 C2 R : Clause} {u : Nat} (p1 : RProof F C1) (p2 : RProof F C2) (h : ResOK C1 C2 u R)
    (D : Clause) (hD : memC D (nodes p1) = true) : memC D (nodes (RProof.res C1 C2 R u p1 p2 h)) = true :=
  memC_cons_r D R _ (memC_app_l D _ _ hD)

theorem nodes2 {F : CNF} {C1 C2 R : Clause} {u : Nat} (p1 : RProof F C1) (p2 : RProof F C2) (h : ResOK C1 C2 u R)
    (D : Clause) (hD : memC D (nodes p2) = true) : memC D (nodes (RProof.res C1 C2 R u p1 p2 h)) = true :=
  memC_cons_r D R _ (memC_app_r D _ _ hD)

/-- Normalisation to canonical clauses. -/
theorem normal (n : Nat) (F : CNF) (hF : VarsB n F) (M : Nat) : forall (C : Clause) (p : RProof F C),
    (forall D, memC D (nodes p) = true -> cntL n D <= M) ->
    Exists fun C' => Exists fun q : RProof F C' => wd q <= mx M (wF F) /\
      forall l, memL l C' = true -> memL l C = true /\ l.2 < n := by
  intro C p
  induction p with
  | ax C h =>
    intro _
    exact Exists.intro C (Exists.intro (RProof.ax C h)
      (And.intro (Nat.le_trans (memC_wF C F h) (le_mx_r _ _)) (fun l hl => And.intro hl (hF C h l hl))))
  | res C1 C2 R u p1 p2 h ih1 ih2 =>
    intro hM
    cases ih1 (fun D hD => hM D (nodes1 p1 p2 h D hD)) with
    | intro C1' r1 =>
      cases r1 with
      | intro q1 hq1 =>
        cases ih2 (fun D hD => hM D (nodes2 p1 p2 h D hD)) with
        | intro C2' r2 =>
          cases r2 with
          | intro q2 hq2 =>
            cases m1 : memL (true, u) C1' with
            | false =>
              exact Exists.intro C1' (Exists.intro q1 (And.intro hq1.1 (fun l hl =>
                And.intro (h.keep1 l (hq1.2 l hl).1 (not_mem_ne l _ C1' m1 hl)) (hq1.2 l hl).2)))
            | true =>
              cases m2 : memL (false, u) C2' with
              | false =>
                exact Exists.intro C2' (Exists.intro q2 (And.intro hq2.1 (fun l hl =>
                  And.intro (h.keep2 l (hq2.2 l hl).1 (not_mem_ne l _ C2' m2 hl)) (hq2.2 l hl).2)))
              | true =>
                have hok : ResOK C1' C2' u (canon n R) :=
                  { pos := m1
                    neg := m2
                    keep1 := fun l hl hne => canon_mem n R l (h.keep1 l (hq1.2 l hl).1 hne) (hq1.2 l hl).2
                    keep2 := fun l hl hne => canon_mem n R l (h.keep2 l (hq2.2 l hl).1 hne) (hq2.2 l hl).2 }
                refine Exists.intro _ (Exists.intro (RProof.res C1' C2' _ u q1 q2 hok) (And.intro ?_ ?_))
                · have hR : (canon n R).length <= mx M (wF F) := by
                    rw [canon_len]
                    exact Nat.le_trans (hM R (memC_head R _)) (le_mx_l _ _)
                  exact mx_le _ _ _ (mx_le _ _ _ hq1.1 hq2.1) hR
                · exact fun l hl => And.intro (mem_canon n R l hl) (canon_var n R l hl)

theorem normal_ref (n : Nat) (F : CNF) (hF : VarsB n F) (M : Nat) (p : RProof F [])
    (hM : forall D, memC D (nodes p) = true -> cntL n D <= M) :
    Exists fun q : RProof F [] => wd q <= mx M (wF F) := by
  cases normal n F hF M [] p hM with
  | intro C' r =>
    cases r with
    | intro q hq =>
      have e : C' = [] := nil_of_empty C' (fun l hl => Bool.noConfusion (hq.2 l hl).1)
      cases e
      exact Exists.intro q hq.1

/-- Nodes of a restricted proof. -/
def NodeInv (F : CNF) (v : Nat) (b : Bool) (Np Nq : List Clause) : Prop :=
  forall D, memC D Nq = true -> memC D (restCNF v b F) = true \/
    Exists fun E => memC E Np = true /\ memL (b, v) E = false /\ D = removeL (!b, v) E

theorem inv_mono (F : CNF) (v : Nat) (b : Bool) (Np Np' Nq : List Clause) (h : NodeInv F v b Np Nq)
    (hs : forall E, memC E Np = true -> memC E Np' = true) : NodeInv F v b Np' Nq := by
  intro D hD
  cases h D hD with
  | inl t => exact Or.inl t
  | inr t =>
    cases t with
    | intro E hE => exact Or.inr (Exists.intro E (And.intro (hs E hE.1) hE.2))

/-- Restriction of a proof, with the node invariant. -/
theorem restrictE (F : CNF) (v : Nat) (b : Bool) : forall (C : Clause) (p : RProof F C),
    memL (b, v) C = true \/ Exists fun C' => Exists fun q : RProof (restCNF v b F) C' =>
      NodeInv F v b (nodes p) (nodes q) /\ forall l, memL l C' = true -> memL l C = true /\ beqLit l (!b, v) = false := by
  intro C p
  induction p with
  | ax C h =>
    cases e : memL (b, v) C with
    | true => exact Or.inl rfl
    | false =>
      exact Or.inr (Exists.intro _ (Exists.intro (RProof.ax _ (rest_mem v b C e F h))
        (And.intro (fun D hD => by
            have hD' : (beqCl (removeL (!b, v) C) D || memC D []) = true := hD
            cases ec : beqCl (removeL (!b, v) C) D with
            | true =>
              exact Or.inr (Exists.intro C (And.intro (memC_head C []) (And.intro e
                (Found.Pnp62.beqCl_eq _ _ ec).symm)))
            | false => rw [ec] at hD'; exact Bool.noConfusion hD')
          (fun l hl => mem_removeL _ l C hl))))
  | res C1 C2 R u p1 p2 h ih1 ih2 =>
    have lift1 : memL (b, v) C1 = true -> beqLit (b, v) (true, u) = false -> memL (b, v) R = true :=
      fun hm hb => h.keep1 _ hm hb
    have lift2 : memL (b, v) C2 = true -> beqLit (b, v) (false, u) = false -> memL (b, v) R = true :=
      fun hm hb => h.keep2 _ hm hb
    have use1 : forall C' (q : RProof (restCNF v b F) C'), NodeInv F v b (nodes p1) (nodes q) ->
        (forall l, memL l C' = true -> memL l C1 = true /\ beqLit l (!b, v) = false) ->
        (forall l, memL l C' = true -> beqLit l (true, u) = false) ->
        memL (b, v) R = true \/ Exists fun C'' => Exists fun q' : RProof (restCNF v b F) C'' =>
          NodeInv F v b (nodes (RProof.res C1 C2 R u p1 p2 h)) (nodes q') /\
            forall l, memL l C'' = true -> memL l R = true /\ beqLit l (!b, v) = false :=
      fun C' q hq hs hp => Or.inr (Exists.intro C' (Exists.intro q (And.intro
        (inv_mono F v b _ _ _ hq (nodes1 p1 p2 h))
        (fun l hl => And.intro (h.keep1 l (hs l hl).1 (hp l hl)) (hs l hl).2))))
    have use2 : forall C' (q : RProof (restCNF v b F) C'), NodeInv F v b (nodes p2) (nodes q) ->
        (forall l, memL l C' = true -> memL l C2 = true /\ beqLit l (!b, v) = false) ->
        (forall l, memL l C' = true -> beqLit l (false, u) = false) ->
        memL (b, v) R = true \/ Exists fun C'' => Exists fun q' : RProof (restCNF v b F) C'' =>
          NodeInv F v b (nodes (RProof.res C1 C2 R u p1 p2 h)) (nodes q') /\
            forall l, memL l C'' = true -> memL l R = true /\ beqLit l (!b, v) = false :=
      fun C' q hq hs hp => Or.inr (Exists.intro C' (Exists.intro q (And.intro
        (inv_mono F v b _ _ _ hq (nodes2 p1 p2 h))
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
                    cases eR : memL (b, v) R with
                    | true => exact Or.inl rfl
                    | false =>
                      have hok : ResOK C1' C2' u (removeL (!b, v) R) :=
                        { pos := m1
                          neg := m2
                          keep1 := fun l hl hne => removeL_mem _ l (hq1.2 l hl).2 R (h.keep1 l (hq1.2 l hl).1 hne)
                          keep2 := fun l hl hne => removeL_mem _ l (hq2.2 l hl).2 R (h.keep2 l (hq2.2 l hl).1 hne) }
                      refine Or.inr (Exists.intro _ (Exists.intro (RProof.res C1' C2' _ u q1 q2 hok) (And.intro ?_ ?_)))
                      · intro D hD
                        have hD' : (beqCl (removeL (!b, v) R) D || memC D (nodes q1 ++ nodes q2)) = true := hD
                        cases ec : beqCl (removeL (!b, v) R) D with
                        | true =>
                          exact Or.inr (Exists.intro R (And.intro (memC_head R _) (And.intro eR
                            (Found.Pnp62.beqCl_eq _ _ ec).symm)))
                        | false =>
                          rw [ec] at hD'
                          cases memC_app D (nodes q2) (nodes q1) hD' with
                          | inl a => exact inv_mono F v b _ _ _ hq1.1 (nodes1 p1 p2 h) D a
                          | inr a => exact inv_mono F v b _ _ _ hq2.1 (nodes2 p1 p2 h) D a
                      · exact fun l hl => mem_removeL _ l R hl

end Found.Pnp184

#print axioms Found.Pnp184.code_lt
#print axioms Found.Pnp184.canonK_var
#print axioms Found.Pnp184.canon_var
#print axioms Found.Pnp184.nodes1
#print axioms Found.Pnp184.nodes2
#print axioms Found.Pnp184.normal
#print axioms Found.Pnp184.normal_ref
#print axioms Found.Pnp184.inv_mono
#print axioms Found.Pnp184.restrictE
