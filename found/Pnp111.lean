/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 111. found/Pnp111 -- the clique-colouring formula meets the interpolant (proof
  complexity ladder, step 2: cutting planes; Pudlak 1997).

  Q = the clique position variables q(l, i), R = the colour variables r(i, a), the shared
  variables are the edges p(i, j). Every clique clause has its negative literals in Q and its
  positive literals off R, so its line passes the A-test; every colour clause avoids Q, and with
  c >= 1 colours it fails the A-test (a colour variable with a positive coefficient, or an edge
  with a negative one). Proved:
    * ble_false_of_lt, blt_false_of_le, and the place of p, q, r against Q and R;
    * clique_lits, colour_lits: the literals of each part;
    * clique_isA, colour_notA: the A-test on each part;
    * cc_split: the split of the lines of CC n k c;
    * cc_out_A, cc_out_B: for a cutting planes refutation of CC, the output of the interpolant
      at a graph is 1 when the clique part is satisfiable there and 0 when the colour part is.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp110

namespace Found.Pnp111

open Found.RootComp (Lit Clause CNF evalCNF)
open Found.Pnp90 (allI allI_of)
open Found.Pnp102 (nth0 Line CPProof falseLine)
open Found.Pnp103 (lineOf linesOf VarsBelow line_holds mem_linesOf cnf_mem_true)
open Found.Pnp104 (pv qv rv mCC qAll qTwo qEdge rAll rEdge cliquePart colourPart CC mem_app_or mem_upto mem_bindUp
  mem_pairsK lin_lt pv_lt qv_lt rv_lt cc_vars)
open Found.Pnp108 (Split Agree interp interp_A interp_B)
open Found.Pnp109 (out)
open Found.Pnp110 (posC negC coefP coefN posC_zero negC_zero posC_pos negC_pos posC_big negC_big isAt isAt_P isAt_N
  isAt_falseP isAt_falseN)

def Qc (n k : Nat) (i : Nat) : Bool := Nat.ble (n * n) i && Nat.blt i (n * n + k * n)
def Rc (n k : Nat) (i : Nat) : Bool := Nat.ble (n * n + k * n) i

theorem ble_false_of_lt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases e : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true e)) (Nat.lt_irrefl b)

theorem blt_false_of_le {a b : Nat} (h : b <= a) : Nat.blt a b = false := ble_false_of_lt (Nat.lt_succ_of_le h)

theorem pv_small (n i j : Nat) (hi : i < n) (hj : j < n) : pv n i j < n * n := lin_lt i j n n hi hj

theorem qv_in (n k l i : Nat) (hl : l < k) (hi : i < n) : qv n l i < n * n + k * n :=
  Nat.add_lt_add_left (lin_lt l i k n hl hi) _

theorem Rc_p (n k i j : Nat) (hi : i < n) (hj : j < n) : Rc n k (pv n i j) = false :=
  ble_false_of_lt (Nat.lt_of_lt_of_le (pv_small n i j hi hj) (Nat.le_add_right _ _))

theorem Qc_p (n k i j : Nat) (hi : i < n) (hj : j < n) : Qc n k (pv n i j) = false := by
  show (Nat.ble (n * n) (pv n i j) && _) = false
  rw [ble_false_of_lt (pv_small n i j hi hj)]; rfl

theorem Rc_q (n k l i : Nat) (hl : l < k) (hi : i < n) : Rc n k (qv n l i) = false := ble_false_of_lt (qv_in n k l i hl hi)

theorem Qc_q (n k l i : Nat) (hl : l < k) (hi : i < n) : Qc n k (qv n l i) = true := by
  show (Nat.ble (n * n) (n * n + (l * n + i)) && Nat.blt (qv n l i) (n * n + k * n)) = true
  rw [Nat.ble_eq_true_of_le (Nat.le_add_right _ _), Found.Pnp90.lt_blt _ _ (qv_in n k l i hl hi)]; rfl

theorem Rc_r (n k c i a : Nat) : Rc n k (rv n k c i a) = true := Nat.ble_eq_true_of_le (Nat.le_add_right _ _)

theorem Qc_r (n k c i a : Nat) : Qc n k (rv n k c i a) = false := by
  show (Nat.ble (n * n) (rv n k c i a) && Nat.blt (rv n k c i a) (n * n + k * n)) = false
  have h : Nat.blt (rv n k c i a) (n * n + k * n) = false := blt_false_of_le (Nat.le_add_right _ _)
  rw [h]
  cases Nat.ble (n * n) (rv n k c i a) <;> rfl

/-- The literals of the clique part. -/
theorem clique_lits (n k : Nat) (C : Clause) (hC : C ∈ cliquePart n k) (l : Lit) (hl : l ∈ C) :
    (l.1 = true -> Rc n k l.2 = false) /\ (l.1 = false -> Qc n k l.2 = true) := by
  cases mem_app_or C _ _ hC with
  | inl h2 =>
    cases mem_app_or C _ _ h2 with
    | inl h3 =>
      cases mem_upto _ C k h3 with
      | intro l0 hl0 =>
        rw [hl0.2] at hl
        cases mem_upto _ l n hl with
        | intro i hi =>
          rw [hi.2]
          exact And.intro (fun _ => Rc_q n k l0 i hl0.1 hi.1) (fun h => Bool.noConfusion h)
    | inr h3 =>
      cases mem_pairsK k _ C h3 with
      | intro l0 hl0 =>
        cases hl0 with
        | intro l1 hl1 =>
          cases mem_upto _ C n hl1.2.2 with
          | intro i hi =>
            rw [hi.2] at hl
            cases hl with
            | head => exact And.intro (fun h => Bool.noConfusion h) (fun _ => Qc_q n k l0 i (Nat.lt_trans hl1.1 hl1.2.1) hi.1)
            | tail _ hl' =>
              cases hl' with
              | head => exact And.intro (fun h => Bool.noConfusion h) (fun _ => Qc_q n k l1 i hl1.2.1 hi.1)
              | tail _ hl'' => cases hl''
  | inr h2 =>
    cases mem_pairsK k _ C h2 with
    | intro l0 hl0 =>
      cases hl0 with
      | intro l1 hl1 =>
        cases mem_bindUp _ C n hl1.2.2 with
        | intro i hi =>
          cases mem_upto _ C n hi.2 with
          | intro j hj =>
            rw [hj.2] at hl
            cases hl with
            | head => exact And.intro (fun h => Bool.noConfusion h) (fun _ => Qc_q n k l0 i (Nat.lt_trans hl1.1 hl1.2.1) hi.1)
            | tail _ hl' =>
              cases hl' with
              | head => exact And.intro (fun h => Bool.noConfusion h) (fun _ => Qc_q n k l1 j hl1.2.1 hj.1)
              | tail _ hl'' =>
                cases hl'' with
                | head => exact And.intro (fun _ => Rc_p n k i j hi.1 hj.1) (fun h => Bool.noConfusion h)
                | tail _ h4 => cases h4

/-- The literals of the colour part avoid Q. -/
theorem colour_lits (n k c : Nat) (C : Clause) (hC : C ∈ colourPart n k c) (l : Lit) (hl : l ∈ C) : Qc n k l.2 = false := by
  cases mem_app_or C _ _ hC with
  | inl h2 =>
    cases mem_upto _ C n h2 with
    | intro i hi =>
      rw [hi.2] at hl
      cases mem_upto _ l c hl with
      | intro a ha => rw [ha.2]; exact Qc_r n k c i a
  | inr h2 =>
    cases mem_bindUp _ C n h2 with
    | intro i hi =>
      cases mem_bindUp _ C n hi.2 with
      | intro j hj =>
        cases mem_upto _ C c hj.2 with
        | intro a ha =>
          rw [ha.2] at hl
          cases hl with
          | head => exact Qc_p n k i j hi.1 hj.1
          | tail _ hl' =>
            cases hl' with
            | head => exact Qc_r n k c i a
            | tail _ hl'' =>
              cases hl'' with
              | head => exact Qc_r n k c j a
              | tail _ h4 => cases h4

theorem beq_of_ne_val {f : Nat -> Bool} {i v : Nat} (hi : f i = true) (hv : f v = false) : Nat.beq i v = false :=
  Found.Pnp2.beq_false_of_ne i v (fun e => by rw [e, hv] at hi; exact Bool.noConfusion hi)

theorem beq_of_ne_val' {f : Nat -> Bool} {i v : Nat} (hi : f i = false) (hv : f v = true) : Nat.beq i v = false :=
  Found.Pnp2.beq_false_of_ne i v (fun e => by rw [e, hv] at hi; exact Bool.noConfusion hi)

theorem clique_isA (n k c : Nat) (C : Clause) (hC : C ∈ cliquePart n k) :
    isAt (mCC n k c) (Qc n k) (Rc n k) (lineOf C) = true := by
  refine allI_of _ _ ?_
  intro i _
  have hp : (!(Rc n k i) || Nat.beq (nth0 (lineOf C).P i) 0) = true := by
    cases eR : Rc n k i with
    | false => rfl
    | true =>
      rw [coefP, posC_zero i C (fun l hl h1 => beq_of_ne_val eR ((clique_lits n k C hC l hl).1 h1))]
      rfl
  have hn : (Qc n k i || Nat.beq (nth0 (lineOf C).N i) 0) = true := by
    cases eQ : Qc n k i with
    | true => rfl
    | false =>
      rw [coefN, negC_zero i C (fun l hl h1 => beq_of_ne_val' eQ ((clique_lits n k C hC l hl).2 h1))]
      rfl
  rw [hp, hn]; rfl

theorem colour_notA (n k c : Nat) (hc : 1 <= c) (C : Clause) (hC : C ∈ colourPart n k c) :
    isAt (mCC n k c) (Qc n k) (Rc n k) (lineOf C) = false := by
  cases mem_app_or C _ _ hC with
  | inl h2 =>
    cases mem_upto _ C n h2 with
    | intro i hi =>
      have mem : (true, rv n k c i 0) ∈ C := by
        rw [hi.2]
        cases c with
        | zero => exact absurd hc (Nat.not_succ_le_zero 0)
        | succ c' =>
          have t : forall c'', (true, rv n k (c' + 1) i 0) ∈ Found.Pnp104.upto (fun a => (true, rv n k (c' + 1) i a)) (c'' + 1) := by
            intro c''
            induction c'' with
            | zero => exact List.Mem.head _
            | succ c'' ih => exact List.Mem.tail _ ih
          exact t c'
      refine isAt_falseP _ _ _ _ (rv n k c i 0) (rv_lt n k c i 0 hi.1 hc) (Rc_r n k c i 0) ?_
      rw [coefP]; exact posC_pos _ C mem
  | inr h2 =>
    cases mem_bindUp _ C n h2 with
    | intro i hi =>
      cases mem_bindUp _ C n hi.2 with
      | intro j hj =>
        cases mem_upto _ C c hj.2 with
        | intro a ha =>
          have mem : (false, pv n i j) ∈ C := by rw [ha.2]; exact List.Mem.head _
          refine isAt_falseN _ _ _ _ (pv n i j) (pv_lt n k c i j hi.1 hj.1) (Qc_p n k i j hi.1 hj.1) ?_
          rw [coefN]; exact negC_pos _ C mem

def SatA (n k : Nat) (a : Nat -> Bool) : Prop := evalCNF a (cliquePart n k) = true
def SatB (n k c : Nat) (a : Nat -> Bool) : Prop := evalCNF a (colourPart n k c) = true

theorem mem_CC (n k c : Nat) (C : Clause) (h : C ∈ CC n k c) : C ∈ cliquePart n k \/ C ∈ colourPart n k c :=
  mem_app_or C _ _ h

theorem cc_split (n k c : Nat) (hc : 1 <= c) :
    Split (mCC n k c) (linesOf (CC n k c)) (Qc n k) (Rc n k) (isAt (mCC n k c) (Qc n k) (Rc n k)) (SatA n k) (SatB n k c) := by
  have src : forall L, L ∈ linesOf (CC n k c) -> Exists fun C => C ∈ CC n k c /\ L = lineOf C := fun L h => mem_linesOf _ L h
  refine Split.mk ?_ ?_ ?_ ?_ ?_
  · intro L hL hA a sa
    cases src L hL with
    | intro C hC =>
      rw [hC.2]
      cases mem_CC n k c C hC.1 with
      | inl h => exact line_holds _ a C (cc_vars n k c C hC.1) (cnf_mem_true a _ C sa h)
      | inr h => rw [hC.2, colour_notA n k c hc C h] at hA; exact Bool.noConfusion hA
  · intro L hL hA i hQ
    cases src L hL with
    | intro C hC =>
      cases Nat.lt_or_ge i (mCC n k c) with
      | inl l => exact isAt_N _ _ _ L hA i l hQ
      | inr r => rw [hC.2, coefN]; exact negC_big _ i r C (cc_vars n k c C hC.1)
  · intro L hL hA i hR
    cases src L hL with
    | intro C hC =>
      cases Nat.lt_or_ge i (mCC n k c) with
      | inl l => exact isAt_P _ _ _ L hA i l hR
      | inr r => rw [hC.2, coefP]; exact posC_big _ i r C (cc_vars n k c C hC.1)
  · intro L hL hA a sb
    cases src L hL with
    | intro C hC =>
      rw [hC.2]
      cases mem_CC n k c C hC.1 with
      | inl h => rw [hC.2, clique_isA n k c C h] at hA; exact Bool.noConfusion hA
      | inr h => exact line_holds _ a C (cc_vars n k c C hC.1) (cnf_mem_true a _ C sb h)
  · intro L hL hA i hQ
    cases src L hL with
    | intro C hC =>
      cases mem_CC n k c C hC.1 with
      | inl h => rw [hC.2, clique_isA n k c C h] at hA; exact Bool.noConfusion hA
      | inr h =>
        rw [hC.2, coefP, coefN]
        exact And.intro (posC_zero i C (fun l hl _ => beq_of_ne_val hQ (colour_lits n k c C h l hl)))
          (negC_zero i C (fun l hl _ => beq_of_ne_val hQ (colour_lits n k c C h l hl)))

/-- Clique part satisfiable at the graph ap: output 1. -/
theorem cc_out_A (n k c : Nat) (hc : 1 <= c) (p : CPProof (mCC n k c) (linesOf (CC n k c)) falseLine) (ap a : Nat -> Bool)
    (hag : Agree (mCC n k c) (Qc n k) (Rc n k) a ap) (sa : SatA n k a) :
    out (interp (mCC n k c) _ (Qc n k) (isAt (mCC n k c) (Qc n k) (Rc n k)) ap p) = true :=
  Nat.ble_eq_true_of_le (interp_A _ _ _ _ _ _ _ (cc_split n k c hc) ap p a hag sa)

/-- Colour part satisfiable at the graph ap: output 0. -/
theorem cc_out_B (n k c : Nat) (hc : 1 <= c) (p : CPProof (mCC n k c) (linesOf (CC n k c)) falseLine) (ap a : Nat -> Bool)
    (hag : Agree (mCC n k c) (Qc n k) (Rc n k) a ap) (sb : SatB n k c a) :
    out (interp (mCC n k c) _ (Qc n k) (isAt (mCC n k c) (Qc n k) (Rc n k)) ap p) = false := by
  have t := interp_B _ _ _ _ _ _ _ (cc_split n k c hc) ap p a hag sb
  exact Found.Pnp111.ble_false_of_lt t

end Found.Pnp111

#print axioms Found.Pnp111.ble_false_of_lt
#print axioms Found.Pnp111.blt_false_of_le
#print axioms Found.Pnp111.pv_small
#print axioms Found.Pnp111.qv_in
#print axioms Found.Pnp111.Rc_p
#print axioms Found.Pnp111.Qc_p
#print axioms Found.Pnp111.Rc_q
#print axioms Found.Pnp111.Qc_q
#print axioms Found.Pnp111.Rc_r
#print axioms Found.Pnp111.Qc_r
#print axioms Found.Pnp111.clique_lits
#print axioms Found.Pnp111.colour_lits
#print axioms Found.Pnp111.beq_of_ne_val
#print axioms Found.Pnp111.beq_of_ne_val'
#print axioms Found.Pnp111.clique_isA
#print axioms Found.Pnp111.colour_notA
#print axioms Found.Pnp111.mem_CC
#print axioms Found.Pnp111.cc_split
#print axioms Found.Pnp111.cc_out_A
#print axioms Found.Pnp111.cc_out_B
