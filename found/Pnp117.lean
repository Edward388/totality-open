/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 117. found/Pnp117 -- the monotone switching lemma in both directions, and cuts of
  a prefix (Jukna, Boolean Function Complexity, Lemma 9.15 and Section 9.6; proof complexity
  ladder, step 2).

  A monotone DNF or CNF is a list of sets of variables. For a DNF D whose monomials have at most
  w variables, the leaves of the transversal tree tr D s [] form a CNF L with clauses of fewer
  than s variables and the cuts form at most w ^ s sets K of s variables:
    D <= L, and if L holds but D fails then x misses some set of K.
  Dually for a CNF C, the leaves of tr C r [] form a DNF R with
    R <= C, and if C holds but R fails then x covers some set of K.
  The cuts of the tree of a prefix P are cuts of the tree of P ++ Q: the cut sets of a family
  of nested prefixes are all among those of the longest list. Proved:
    * firstU_app, tr_prefix: cuts of a prefix;
    * dnf_le_cnf, cnf_cut: DNF to CNF;
    * dnf_le_cnf', dnf_cut: CNF to DNF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp116

namespace Found.Pnp117

open Found.Pnp115 (anyL anyL_true mem_cons_cases and_true_l and_true_r)
open Found.Pnp116 (allL pierce firstU selO tr tr_none tr_some mem_brs2 brs_of2 tr_fst_pierce tr_complete
  leaf_hits anyL_ex memN_mem allL_mem)

/-- Every set of the list satisfies g. -/
def allLL (g : List Nat -> Bool) : List (List Nat) -> Bool
  | [] => true
  | a :: l => g a && allLL g l

def evDNF (x : Nat -> Bool) (D : List (List Nat)) : Bool := anyL (allL x) D
def evCNF (x : Nat -> Bool) (C : List (List Nat)) : Bool := allLL (anyL x) C

def negF (x : Nat -> Bool) (v : Nat) : Bool := !(x v)

theorem allLL_mem (g : List Nat -> Bool) : forall (L : List (List Nat)) (a : List Nat), allLL g L = true -> a ∈ L -> g a = true
  | [], _, _, h => nomatch h
  | b :: L, a, h, ha => by
    cases mem_cons_cases ha with
    | inl q => rw [q]; exact and_true_l h
    | inr h2 => exact allLL_mem g L a (and_true_r h) h2

theorem allLL_of (g : List Nat -> Bool) : forall L : List (List Nat), (forall a, a ∈ L -> g a = true) -> allLL g L = true
  | [], _ => rfl
  | b :: L, h => by
    show (g b && allLL g L) = true
    rw [h b (List.Mem.head L), allLL_of g L (fun a ha => h a (List.Mem.tail b ha))]
    try rfl

theorem allLL_false (g : List Nat -> Bool) : forall L : List (List Nat), allLL g L = false -> Exists fun a => a ∈ L /\ g a = false
  | [], h => Bool.noConfusion h
  | b :: L, h => by
    cases e : g b with
    | false => exact Exists.intro b (And.intro (List.Mem.head L) e)
    | true =>
      have h' : (g b && allLL g L) = false := h
      rw [e] at h'
      cases allLL_false g L h' with
      | intro a ha => exact Exists.intro a (And.intro (List.Mem.tail b ha.1) ha.2)

/-- A set not all true under x is hit by the complement of x. -/
theorem allL_false_neg (x : Nat -> Bool) : forall M : List Nat, allL x M = false -> anyL (negF x) M = true
  | [], h => Bool.noConfusion h
  | v :: M, h => by
    cases e : x v with
    | false =>
      show (negF x v || anyL (negF x) M) = true
      show ((!(x v)) || anyL (negF x) M) = true
      rw [e]
      rfl
    | true =>
      have h' : (x v && allL x M) = false := h
      rw [e] at h'
      show (negF x v || anyL (negF x) M) = true
      rw [allL_false_neg x M h']
      exact Found.Pnp65.or_true_r _

/-- A set not hit by x is all true under the complement of x. -/
theorem anyL_false_neg (x : Nat -> Bool) : forall M : List Nat, anyL x M = false -> allL (negF x) M = true
  | [], _ => rfl
  | v :: M, h => by
    have h' : (x v || anyL x M) = false := h
    cases e : x v with
    | true => rw [e] at h'; exact Bool.noConfusion h'
    | false =>
      rw [e] at h'
      show ((!(x v)) && allL (negF x) M) = true
      rw [e, anyL_false_neg x M h']
      rfl

/-- If the complement of x covers M, then x misses M. -/
theorem neg_cover_miss (x : Nat -> Bool) (M : List Nat) (h : allL (negF x) M = true) : anyL x M = false := by
  cases e : anyL x M with
  | false => rfl
  | true =>
    cases anyL_ex x M e with
    | intro v hv =>
      have t : negF x v = true := allL_mem (negF x) M v h hv.1
      have t' : (!(x v)) = true := t
      rw [hv.2] at t'
      exact Bool.noConfusion t'

/-! Cuts of a prefix. -/

theorem firstU_app (p : List Nat) (Q : List (List Nat)) : forall (P : List (List Nat)) (q : List Nat),
    firstU p P = some q -> firstU p (P ++ Q) = some q
  | [], _, h => by cases h
  | q' :: P, q, h => by
    show selO (pierce p q') q' (firstU p (P ++ Q)) = some q
    have h' : selO (pierce p q') q' (firstU p P) = some q := h
    cases e : pierce p q' with
    | false => rw [e] at h'; exact h'
    | true => rw [e] at h'; exact firstU_app p Q P q h'

theorem tr_prefix (P Q : List (List Nat)) : forall (d : Nat) (p m : List Nat), m ∈ (tr P d p).2 -> m ∈ (tr (P ++ Q) d p).2
  | 0, _, _, h => h
  | d + 1, p, m, h => by
    cases e : firstU p P with
    | none =>
      rw [tr_none P d p e] at h
      exact nomatch h
    | some q =>
      rw [tr_some P d p q e] at h
      rw [tr_some (P ++ Q) d p q (firstU_app p Q P q e)]
      cases mem_brs2 _ m q h with
      | intro v hv => exact brs_of2 _ m v (tr_prefix P Q d (v :: p) m hv.2) q hv.1

/-! DNF to CNF: leaves as clauses. -/

/-- D <= L. -/
theorem dnf_le_cnf (D : List (List Nat)) (s : Nat) (x : Nat -> Bool) (h : evDNF x D = true) :
    evCNF x (tr D s []).1 = true := by
  cases anyL_ex (allL x) D h with
  | intro M hM =>
    refine allLL_of _ _ (fun T hT => ?_)
    have hp := tr_fst_pierce D s [] T hT M hM.1
    cases anyL_ex _ M hp with
    | intro v hv => exact anyL_true x v (allL_mem x M v hM.2 hv.1) T (memN_mem v T hv.2)

/-- If L holds and D fails, x misses some cut. -/
theorem cnf_cut (D : List (List Nat)) (s : Nat) (x : Nat -> Bool) (hL : evCNF x (tr D s []).1 = true)
    (hD : evDNF x D = false) : Exists fun T => T ∈ (tr D s []).2 /\ anyL x T = false := by
  have hall : forall M, M ∈ D -> anyL (negF x) M = true := by
    intro M hM
    cases e : allL x M with
    | false => exact allL_false_neg x M e
    | true =>
      have t : evDNF x D = true := anyL_true (allL x) M e D hM
      rw [hD] at t
      exact Bool.noConfusion t
  cases tr_complete D (negF x) hall s [] rfl with
  | intro m hm =>
    cases hm.1 with
    | inl l =>
      have t := allLL_mem (anyL x) _ m hL l
      rw [neg_cover_miss x m hm.2] at t
      exact Bool.noConfusion t
    | inr r => exact Exists.intro m (And.intro r (neg_cover_miss x m hm.2))

/-! CNF to DNF: leaves as monomials. -/

/-- R <= C. -/
theorem dnf_le_cnf' (C : List (List Nat)) (r : Nat) (x : Nat -> Bool) (h : evDNF x (tr C r []).1 = true) :
    evCNF x C = true := by
  cases anyL_ex (allL x) _ h with
  | intro M hM =>
    exact allLL_of _ C (fun q hq => leaf_hits x M q hM.2 (tr_fst_pierce C r [] M hM.1 q hq))

/-- If C holds and R fails, x covers some cut. -/
theorem dnf_cut (C : List (List Nat)) (r : Nat) (x : Nat -> Bool) (hC : evCNF x C = true)
    (hR : evDNF x (tr C r []).1 = false) : Exists fun T => T ∈ (tr C r []).2 /\ allL x T = true := by
  cases tr_complete C x (fun q hq => allLL_mem (anyL x) C q hC hq) r [] rfl with
  | intro m hm =>
    cases hm.1 with
    | inl l =>
      have t : evDNF x (tr C r []).1 = true := anyL_true (allL x) m hm.2 _ l
      rw [hR] at t
      exact Bool.noConfusion t
    | inr r' => exact Exists.intro m (And.intro r' hm.2)

end Found.Pnp117

#print axioms Found.Pnp117.allLL_mem
#print axioms Found.Pnp117.allLL_of
#print axioms Found.Pnp117.allLL_false
#print axioms Found.Pnp117.allL_false_neg
#print axioms Found.Pnp117.anyL_false_neg
#print axioms Found.Pnp117.neg_cover_miss
#print axioms Found.Pnp117.firstU_app
#print axioms Found.Pnp117.tr_prefix
#print axioms Found.Pnp117.dnf_le_cnf
#print axioms Found.Pnp117.cnf_cut
#print axioms Found.Pnp117.dnf_le_cnf'
#print axioms Found.Pnp117.dnf_cut
