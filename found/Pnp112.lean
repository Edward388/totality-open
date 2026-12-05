/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 112. found/Pnp112 -- the interpolant separates cliques from colourings (proof
  complexity ladder, step 2: cutting planes; Pudlak 1997).

  A graph is an assignment ap of the edge variables p(i, j). A k-clique is a map v from
  positions l < k to vertices below n, injective, with ap(p(v l, v l')) = true for l < l'.
  A c-colouring is a map col from vertices to colours below c with col i <> col j whenever
  ap(p(i, j)) = true. From a clique the q variables are set to the clique (cliqA), from a
  colouring the r variables to the colours (colB); both agree with ap on the edges. Proved:
    * mem_memL, cnf_all: membership and evaluation tools;
    * qv_inj, rv_inj: the variable codes are injective;
    * cliqA_sat, colB_sat: the clique part, the colour part are satisfied;
    * cliqA_agree, colB_agree: the assignments agree with ap on the edges;
    * separate_clique, separate_colour: for a cutting planes refutation of CC n k c (c >= 1)
      the output of the interpolant is 1 on graphs with a k-clique and 0 on c-colourable
      graphs; with Pnp109 it is monotone in the edges.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp111

namespace Found.Pnp112

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF)
open Found.Pnp65 (var var_inj anyI anyI_true)
open Found.Pnp62 (memL beqLit_refl of_mem)
open Found.Pnp96 (anyI_ex)
open Found.Pnp102 (CPProof falseLine)
open Found.Pnp103 (linesOf)
open Found.Pnp104 (pv qv rv mCC qAll qTwo qEdge rAll rEdge cliquePart colourPart CC upto bindUp mem_app_or mem_upto
  mem_bindUp mem_pairsK)
open Found.Pnp108 (Agree interp)
open Found.Pnp109 (out)
open Found.Pnp111 (Qc Rc SatA SatB cc_out_A cc_out_B Qc_q Qc_p Qc_r Rc_r Rc_p Rc_q qv_in pv_small)

def selB (b x y : Bool) : Bool := match b with | true => x | false => y

theorem mem_memL (l : Lit) : forall C : Clause, l ∈ C -> memL l C = true
  | [], h => by cases h
  | m :: C, h => by
    show (Found.Pnp62.beqLit m l || memL l C) = true
    cases h with
    | head => rw [beqLit_refl]; rfl
    | tail _ h' => exact Found.Pnp62.or_r (mem_memL l C h')

theorem cnf_all (a : Nat -> Bool) : forall F : CNF, (forall C, C ∈ F -> evalClause a C = true) -> evalCNF a F = true
  | [], _ => rfl
  | C :: F, h => by
    show (evalClause a C && evalCNF a F) = true
    rw [h C (List.Mem.head _), cnf_all a F (fun D hD => h D (List.Mem.tail _ hD))]
    rfl

theorem lit_true (a : Nat -> Bool) (l : Lit) (C : Clause) (hl : l ∈ C) (ht : evalLit a l = true) : evalClause a C = true :=
  of_mem a l ht C (mem_memL l C hl)

theorem add_cancel_l_eq' {x a b : Nat} (h : x + a = x + b) : a = b := Found.Pnp101.add_cancel_l_eq h

theorem qv_inj (n l i l' i' : Nat) (hi : i < n) (hi' : i' < n) (h : qv n l i = qv n l' i') : l = l' /\ i = i' :=
  var_inj n l l' i i' hi hi' (add_cancel_l_eq' h)

theorem rv_inj (n k c i a i' a' : Nat) (ha : a < c) (ha' : a' < c) (h : rv n k c i a = rv n k c i' a') : i = i' /\ a = a' :=
  var_inj c i i' a a' ha ha' (add_cancel_l_eq' h)

/-- The assignment of a clique v: q(l, v l) true, the edges as in ap. -/
def cliqA (n k : Nat) (v : Nat -> Nat) (ap : Nat -> Bool) (x : Nat) : Bool :=
  selB (Qc n k x) (anyI (fun l => Nat.beq x (qv n l (v l))) k) (ap x)

/-- The assignment of a colouring col: r(i, col i) true, the edges as in ap. -/
def colB (n k c : Nat) (col : Nat -> Nat) (ap : Nat -> Bool) (x : Nat) : Bool :=
  selB (Rc n k x) (anyI (fun i => Nat.beq x (rv n k c i (col i))) n) (ap x)

structure Clique (n k : Nat) (v : Nat -> Nat) (ap : Nat -> Bool) : Prop where
  rng : forall l, l < k -> v l < n
  inj : forall l l', l < k -> l' < k -> v l = v l' -> l = l'
  edge : forall l l', l < l' -> l' < k -> ap (pv n (v l) (v l')) = true

structure Colouring (n c : Nat) (col : Nat -> Nat) (ap : Nat -> Bool) : Prop where
  rng : forall i, i < n -> col i < c
  prop : forall i j, i < n -> j < n -> ap (pv n i j) = true -> col i = col j -> False

theorem mem_upto_of {α : Type} (f : Nat -> α) (i : Nat) : forall k, i < k -> f i ∈ upto f k
  | 0, h => absurd h (Nat.not_lt_zero i)
  | k + 1, h => by
    cases Nat.lt_or_ge i k with
    | inl l => exact List.Mem.tail _ (mem_upto_of f i k l)
    | inr r =>
      have e : i = k := Nat.le_antisymm (Nat.le_of_lt_succ h) r
      rw [e]; exact List.Mem.head _

theorem cliqA_q (n k : Nat) (v : Nat -> Nat) (ap : Nat -> Bool) (hv : Clique n k v ap) (l i : Nat) (hl : l < k) (hi : i < n)
    (h : cliqA n k v ap (qv n l i) = true) : i = v l := by
  have h' : selB (Qc n k (qv n l i)) (anyI (fun l1 => Nat.beq (qv n l i) (qv n l1 (v l1))) k) (ap (qv n l i)) = true := h
  rw [Qc_q n k l i hl hi] at h'
  cases anyI_ex _ k h' with
  | intro l1 hl1 =>
    have e := Found.Pnp2.beq_eq _ _ hl1.2
    have t := qv_inj n l i l1 (v l1) hi (hv.rng l1 hl1.1) e
    rw [t.2, t.1]

theorem cliqA_p (n k : Nat) (v : Nat -> Nat) (ap : Nat -> Bool) (i j : Nat) (hi : i < n) (hj : j < n) :
    cliqA n k v ap (pv n i j) = ap (pv n i j) := by
  show selB (Qc n k (pv n i j)) _ _ = _
  rw [Qc_p n k i j hi hj]; rfl

theorem cliqA_sat (n k : Nat) (v : Nat -> Nat) (ap : Nat -> Bool) (hv : Clique n k v ap) : SatA n k (cliqA n k v ap) := by
  refine cnf_all _ _ ?_
  intro C hC
  cases mem_app_or C _ _ hC with
  | inl h2 =>
    cases mem_app_or C _ _ h2 with
    | inl h3 =>
      cases mem_upto _ C k h3 with
      | intro l hl =>
        rw [hl.2]
        refine lit_true _ (true, qv n l (v l)) _ (mem_upto_of (fun i => (true, qv n l i)) (v l) n (hv.rng l hl.1)) ?_
        show selB (Qc n k (qv n l (v l))) _ _ = true
        rw [Qc_q n k l (v l) hl.1 (hv.rng l hl.1)]
        show anyI (fun l1 => Nat.beq (qv n l (v l)) (qv n l1 (v l1))) k = true
        exact anyI_true (fun l1 => Nat.beq (qv n l (v l)) (qv n l1 (v l1))) l (Found.Pnp62.beq_refl _) k hl.1
    | inr h3 =>
      cases mem_pairsK k _ C h3 with
      | intro l0 hl0 =>
        cases hl0 with
        | intro l1 hl1 =>
          cases mem_upto _ C n hl1.2.2 with
          | intro i hi =>
            rw [hi.2]
            have l0k : l0 < k := Nat.lt_trans hl1.1 hl1.2.1
            cases e0 : cliqA n k v ap (qv n l0 i) with
            | false =>
              refine lit_true _ (false, qv n l0 i) _ (List.Mem.head _) ?_
              show (!(cliqA n k v ap (qv n l0 i))) = true
              rw [e0]; rfl
            | true =>
              cases e1 : cliqA n k v ap (qv n l1 i) with
              | false =>
                refine lit_true _ (false, qv n l1 i) _ (List.Mem.tail _ (List.Mem.head _)) ?_
                show (!(cliqA n k v ap (qv n l1 i))) = true
                rw [e1]; rfl
              | true =>
                have a0 := cliqA_q n k v ap hv l0 i l0k hi.1 e0
                have a1 := cliqA_q n k v ap hv l1 i hl1.2.1 hi.1 e1
                have t := hv.inj l0 l1 l0k hl1.2.1 (a0.symm.trans a1)
                rw [t] at hl1
                exact absurd hl1.1 (Nat.lt_irrefl _)
  | inr h2 =>
    cases mem_pairsK k _ C h2 with
    | intro l0 hl0 =>
      cases hl0 with
      | intro l1 hl1 =>
        cases mem_bindUp _ C n hl1.2.2 with
        | intro i hi =>
          cases mem_upto _ C n hi.2 with
          | intro j hj =>
            rw [hj.2]
            have l0k : l0 < k := Nat.lt_trans hl1.1 hl1.2.1
            cases e0 : cliqA n k v ap (qv n l0 i) with
            | false =>
              refine lit_true _ (false, qv n l0 i) _ (List.Mem.head _) ?_
              show (!(cliqA n k v ap (qv n l0 i))) = true
              rw [e0]; rfl
            | true =>
              cases e1 : cliqA n k v ap (qv n l1 j) with
              | false =>
                refine lit_true _ (false, qv n l1 j) _ (List.Mem.tail _ (List.Mem.head _)) ?_
                show (!(cliqA n k v ap (qv n l1 j))) = true
                rw [e1]; rfl
              | true =>
                have a0 := cliqA_q n k v ap hv l0 i l0k hi.1 e0
                have a1 := cliqA_q n k v ap hv l1 j hl1.2.1 hj.1 e1
                refine lit_true _ (true, pv n i j) _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) ?_
                show cliqA n k v ap (pv n i j) = true
                rw [cliqA_p n k v ap i j hi.1 hj.1, a0, a1]
                exact hv.edge l0 l1 hl1.1 hl1.2.1

theorem cliqA_agree (n k c : Nat) (v : Nat -> Nat) (ap : Nat -> Bool) :
    Agree (mCC n k c) (Qc n k) (Rc n k) (cliqA n k v ap) ap := by
  intro i _ hQ _
  show selB (Qc n k i) _ _ = _
  rw [hQ]; rfl

theorem colB_r (n k c : Nat) (col : Nat -> Nat) (ap : Nat -> Bool) (hc : Colouring n c col ap) (i a : Nat) (ha : a < c)
    (h : colB n k c col ap (rv n k c i a) = true) : a = col i := by
  have h' : selB (Rc n k (rv n k c i a)) (anyI (fun i1 => Nat.beq (rv n k c i a) (rv n k c i1 (col i1))) n) (ap (rv n k c i a)) = true := h
  rw [Rc_r n k c i a] at h'
  cases anyI_ex _ n h' with
  | intro i1 hi1 =>
    have e := Found.Pnp2.beq_eq _ _ hi1.2
    have t := rv_inj n k c i a i1 (col i1) ha (hc.rng i1 hi1.1) e
    rw [t.2, t.1]

theorem colB_p (n k c : Nat) (col : Nat -> Nat) (ap : Nat -> Bool) (i j : Nat) (hi : i < n) (hj : j < n) :
    colB n k c col ap (pv n i j) = ap (pv n i j) := by
  show selB (Rc n k (pv n i j)) _ _ = _
  rw [Rc_p n k i j hi hj]; rfl

theorem colB_sat (n k c : Nat) (col : Nat -> Nat) (ap : Nat -> Bool) (hc : Colouring n c col ap) :
    SatB n k c (colB n k c col ap) := by
  refine cnf_all _ _ ?_
  intro C hC
  cases mem_app_or C _ _ hC with
  | inl h2 =>
    cases mem_upto _ C n h2 with
    | intro i hi =>
      rw [hi.2]
      refine lit_true _ (true, rv n k c i (col i)) _ (mem_upto_of (fun a => (true, rv n k c i a)) (col i) c (hc.rng i hi.1)) ?_
      show selB (Rc n k (rv n k c i (col i))) _ _ = true
      rw [Rc_r n k c i (col i)]
      show anyI (fun i1 => Nat.beq (rv n k c i (col i)) (rv n k c i1 (col i1))) n = true
      exact anyI_true (fun i1 => Nat.beq (rv n k c i (col i)) (rv n k c i1 (col i1))) i (Found.Pnp62.beq_refl _) n hi.1
  | inr h2 =>
    cases mem_bindUp _ C n h2 with
    | intro i hi =>
      cases mem_bindUp _ C n hi.2 with
      | intro j hj =>
        cases mem_upto _ C c hj.2 with
        | intro a ha =>
          rw [ha.2]
          cases e0 : colB n k c col ap (pv n i j) with
          | false =>
            refine lit_true _ (false, pv n i j) _ (List.Mem.head _) ?_
            show (!(colB n k c col ap (pv n i j))) = true
            rw [e0]; rfl
          | true =>
            cases e1 : colB n k c col ap (rv n k c i a) with
            | false =>
              refine lit_true _ (false, rv n k c i a) _ (List.Mem.tail _ (List.Mem.head _)) ?_
              show (!(colB n k c col ap (rv n k c i a))) = true
              rw [e1]; rfl
            | true =>
              cases e2 : colB n k c col ap (rv n k c j a) with
              | false =>
                refine lit_true _ (false, rv n k c j a) _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) ?_
                show (!(colB n k c col ap (rv n k c j a))) = true
                rw [e2]; rfl
              | true =>
                have a1 := colB_r n k c col ap hc i a ha.1 e1
                have a2 := colB_r n k c col ap hc j a ha.1 e2
                rw [colB_p n k c col ap i j hi.1 hj.1] at e0
                exact (hc.prop i j hi.1 hj.1 e0 (a1.symm.trans a2)).elim

theorem colB_agree (n k c : Nat) (col : Nat -> Nat) (ap : Nat -> Bool) :
    Agree (mCC n k c) (Qc n k) (Rc n k) (colB n k c col ap) ap := by
  intro i _ _ hR
  show selB (Rc n k i) _ _ = _
  rw [hR]; rfl

/-- On a graph with a k-clique the interpolant outputs 1. -/
theorem separate_clique (n k c : Nat) (hc : 1 <= c) (p : CPProof (mCC n k c) (linesOf (CC n k c)) falseLine)
    (ap : Nat -> Bool) (v : Nat -> Nat) (hv : Clique n k v ap) :
    out (interp (mCC n k c) _ (Qc n k) (Found.Pnp110.isAt (mCC n k c) (Qc n k) (Rc n k)) ap p) = true :=
  cc_out_A n k c hc p ap _ (cliqA_agree n k c v ap) (cliqA_sat n k v ap hv)

/-- On a c-colourable graph the interpolant outputs 0. -/
theorem separate_colour (n k c : Nat) (hc : 1 <= c) (p : CPProof (mCC n k c) (linesOf (CC n k c)) falseLine)
    (ap : Nat -> Bool) (col : Nat -> Nat) (hcol : Colouring n c col ap) :
    out (interp (mCC n k c) _ (Qc n k) (Found.Pnp110.isAt (mCC n k c) (Qc n k) (Rc n k)) ap p) = false :=
  cc_out_B n k c hc p ap _ (colB_agree n k c col ap) (colB_sat n k c col ap hcol)

end Found.Pnp112

#print axioms Found.Pnp112.mem_memL
#print axioms Found.Pnp112.cnf_all
#print axioms Found.Pnp112.lit_true
#print axioms Found.Pnp112.qv_inj
#print axioms Found.Pnp112.rv_inj
#print axioms Found.Pnp112.mem_upto_of
#print axioms Found.Pnp112.cliqA_q
#print axioms Found.Pnp112.cliqA_p
#print axioms Found.Pnp112.cliqA_sat
#print axioms Found.Pnp112.cliqA_agree
#print axioms Found.Pnp112.colB_r
#print axioms Found.Pnp112.colB_p
#print axioms Found.Pnp112.colB_sat
#print axioms Found.Pnp112.colB_agree
#print axioms Found.Pnp112.separate_clique
#print axioms Found.Pnp112.separate_colour
