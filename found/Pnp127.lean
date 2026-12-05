/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 127. found/Pnp127 -- colourings that miss a correction set (proof complexity
  ladder, step 2: the negative side of the clique-colouring count).

  The negative test input of a sequence col (a colouring of the n vertices with c colours) is
  the graph xneg n col with the edges p(i, j) between differently coloured vertices. An
  off-diagonal edge variable v decodes to its ends (srcV, dstV). For a correction set T of
  pairwise different off-diagonal edge variables, let E be its list of edges and F the number
  of forced vertices of the merging labels of E (Pnp125). Then
    neg_bound:      |T| <= (2F)^2 and #{col in allSeq c n : xneg n col misses T} * c^F <= c^n;
    neg_colouring:  col is a c-colouring of xneg n col (the hypothesis of Pnp112).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp126

namespace Found.Pnp127

open Found.Pnp65 (bv selN cntI anyI anyI_true anyI_false var_inj)
open Found.Pnp90 (allI)
open Found.Pnp96 (anyI_ex)
open Found.Pnp99 (le_ex)
open Found.Pnp115 (anyL anyL_true lsum lsum_le mem_cons_cases beq_eq beq_self and_true_l and_true_r)
open Found.Pnp116 (anyL_ex)
open Found.Pnp120 (mapL mem_mapL)
open Found.Pnp122 (missB anyL_false_all)
open Found.Pnp123 (Dist offE)
open Found.Pnp124 (allSeq allSeq_rng extF extF_at extF_lt good forced_count)
open Found.Pnp125 (labs inE fz labs_le labs_col endpoints_le srch srch_spec lt_of_blt or_cases inE_cons)
open Found.Pnp126 (edges_le_sq)
open Found.Pnp104 (pv lin_lt)
open Found.Pnp112 (Colouring)

/-! Decoding edge variables. -/

theorem split_lt (n : Nat) : forall (q v : Nat), v < q * n -> Exists fun i => Exists fun j => i < q /\ j < n /\ v = pv n i j
  | 0, v, h => by rw [Nat.zero_mul] at h; exact absurd h (Nat.not_lt_zero v)
  | q + 1, v, h => by
    rw [Found.Pnp98.add_mul', Found.Pnp115.one_mul'] at h
    cases Nat.lt_or_ge v (q * n) with
    | inl l =>
      cases split_lt n q v l with
      | intro i hi =>
        cases hi with
        | intro j hj => exact Exists.intro i (Exists.intro j (And.intro (Nat.lt_succ_of_lt hj.1) hj.2))
    | inr g =>
      cases le_ex v (q * n) g with
      | intro d hd =>
        refine Exists.intro q (Exists.intro d (And.intro (Nat.lt_succ_self q) (And.intro ?_ hd)))
        rw [hd] at h
        exact Nat.lt_of_add_lt_add_left h

def rowB (n v i : Nat) : Bool := anyI (fun j => Nat.beq v (pv n i j)) n
def srcV (n v : Nat) : Nat := srch (rowB n v) n
def dstV (n v : Nat) : Nat := srch (fun j => Nat.beq v (pv n (srcV n v) j)) n

theorem decode (n v : Nat) (h : offE n v = true) :
    srcV n v < n /\ dstV n v < n /\ v = pv n (srcV n v) (dstV n v) /\ Not (srcV n v = dstV n v) := by
  have hlt : v < n * n := Found.Pnp125.lt_of_blt v (n * n) (and_true_l h)
  have hnd : anyI (fun i => Nat.beq v (pv n i i)) n = false := Found.Pnp91.not_true (and_true_r h)
  cases split_lt n n v hlt with
  | intro i hi =>
    cases hi with
    | intro j hj =>
      have hrow : rowB n v i = true := anyI_true _ j (by rw [hj.2.2, beq_self]) n hj.2.1
      have s1 := srch_spec (rowB n v) n (anyI_true _ i hrow n hj.1)
      have s2 := srch_spec (fun j => Nat.beq v (pv n (srcV n v) j)) n s1.2
      have ev : v = pv n (srcV n v) (dstV n v) := beq_eq _ _ s2.2
      refine And.intro s1.1 (And.intro s2.1 (And.intro ev (fun e => ?_)))
      have ev' : v = pv n (srcV n v) (srcV n v) := ev.trans (congrArg (pv n (srcV n v)) e.symm)
      have t : Nat.beq v (pv n (srcV n v) (srcV n v)) = true := by
        rw [<- ev']
        exact beq_self v
      have t' := anyI_false _ n hnd (srcV n v) s1.1
      rw [t] at t'
      exact Bool.noConfusion t'

/-! The negative test inputs. -/

def xneg (n : Nat) (col : Nat -> Nat) (v : Nat) : Bool :=
  anyI (fun i => anyI (fun j => Nat.beq v (pv n i j) && !(Nat.beq (col i) (col j))) n) n

theorem xneg_false (n : Nat) (col : Nat -> Nat) (i j : Nat) (hi : i < n) (hj : j < n) (h : xneg n col (pv n i j) = false) :
    col i = col j := by
  have t := anyI_false _ n (anyI_false _ n h i hi) j hj
  have t' : (Nat.beq (pv n i j) (pv n i j) && !(Nat.beq (col i) (col j))) = false := t
  rw [beq_self] at t'
  cases e : Nat.beq (col i) (col j) with
  | true => exact beq_eq _ _ e
  | false => rw [e] at t'; exact Bool.noConfusion t'

theorem neg_colouring (n c : Nat) (col : Nat -> Nat) (hc : col ∈ allSeq c n) : Colouring n c col (xneg n col) := by
  refine Colouring.mk (fun i hi => allSeq_rng c n col hc i hi) (fun i j hi hj he hcol => ?_)
  cases anyI_ex _ n he with
  | intro i' hi' =>
    cases anyI_ex _ n hi'.2 with
    | intro j' hj' =>
      have inj := var_inj n i i' j j' hj hj'.1 (beq_eq _ _ (and_true_l hj'.2))
      have t := and_true_r hj'.2
      rw [<- inj.1, <- inj.2, hcol, beq_self] at t
      exact Bool.noConfusion t

def edgesOf (n : Nat) (T : List Nat) : List (Nat × Nat) := mapL (fun v => (srcV n v, dstV n v)) T

theorem mem_mapL_inv {α β : Type} (f : α -> β) (b : β) : forall L : List α, b ∈ mapL f L -> Exists fun a => a ∈ L /\ b = f a
  | [], h => nomatch h
  | a :: L, h => by
    cases mem_cons_cases h with
    | inl q => exact Exists.intro a (And.intro (List.Mem.head L) q)
    | inr h2 =>
      cases mem_mapL_inv f b L h2 with
      | intro a' ha => exact Exists.intro a' (And.intro (List.Mem.tail a ha.1) ha.2)

theorem allI_of (g : Nat -> Bool) : forall k, (forall p, p < k -> g p = true) -> allI g k = true
  | 0, _ => rfl
  | k + 1, h => by
    show (allI g k && g k) = true
    rw [allI_of g k (fun p hp => h p (Nat.lt_succ_of_lt hp)), h k (Nat.lt_succ_self k)]
    rfl

def tst (E : List (Nat × Nat)) (p : Nat) (f : Nat -> Nat) : Bool := !(fz E p) || Nat.beq (f p) (f (labs E p))

theorem neg_bound (n c : Nat) (T : List Nat) (hT : forall v, v ∈ T -> offE n v = true) (hd : Dist T) :
    Exists fun F => T.length <= (2 * F) * (2 * F) /\
      lsum (fun col => bv (missB (xneg n col) T)) (allSeq c n) * c ^ F <= c ^ n := by
  let E := edgesOf n T
  have hE : forall e, e ∈ E -> Not (e.1 = e.2) /\ e.1 < n /\ e.2 < n := by
    intro e he
    cases mem_mapL_inv _ e T he with
    | intro v hv =>
      have dv := decode n v (hT v hv.1)
      rw [hv.2]
      exact And.intro dv.2.2.2 (And.intro dv.1 dv.2.1)
  refine Exists.intro (cntI (fz E) n) (And.intro ?_ ?_)
  · have hV := endpoints_le E n hE
    refine Nat.le_trans ?_ (Nat.mul_le_mul hV hV)
    refine edges_le_sq n (inE E) T hd (fun v hv => ?_)
    have dv := decode n v (hT v hv)
    have hmem : (srcV n v, dstV n v) ∈ E := mem_mapL _ v T hv
    refine Exists.intro (srcV n v) (Exists.intro (dstV n v) (And.intro dv.1 (And.intro dv.2.1 (And.intro dv.2.2.1 ?_))))
    refine And.intro ?_ ?_
    · refine anyL_true _ (srcV n v, dstV n v) ?_ E hmem
      show (Nat.beq (srcV n v) (srcV n v) || Nat.beq (srcV n v) (dstV n v)) = true
      rw [beq_self]; rfl
    · refine anyL_true _ (srcV n v, dstV n v) ?_ E hmem
      show (Nat.beq (dstV n v) (srcV n v) || Nat.beq (dstV n v) (dstV n v)) = true
      rw [beq_self]; exact Found.Pnp65.or_true_r _
  · have loc : forall p f f', (forall i, i <= p -> f i = f' i) -> tst E p f = tst E p f' := by
      intro p f f' hf
      show (!(fz E p) || Nat.beq (f p) (f (labs E p))) = (!(fz E p) || Nat.beq (f' p) (f' (labs E p)))
      rw [hf p (Nat.le_refl p), hf (labs E p) (labs_le E p)]
    have uniq : forall p f, fz E p = true -> forall v w, tst E p (extF f p v) = true -> tst E p (extF f p w) = true -> v = w := by
      intro p f hp v w hv hw
      have hl : labs E p < p := lt_of_blt _ _ hp
      have hv' : (!(fz E p) || Nat.beq (extF f p v p) (extF f p v (labs E p))) = true := hv
      have hw' : (!(fz E p) || Nat.beq (extF f p w p) (extF f p w (labs E p))) = true := hw
      rw [hp, extF_at, extF_lt f p v _ hl] at hv'
      rw [hp, extF_at, extF_lt f p w _ hl] at hw'
      exact (beq_eq _ _ hv').trans (beq_eq _ _ hw').symm
    have fc := forced_count c (tst E) (fz E) loc uniq n
    refine Nat.le_trans (Found.Pnp98.mul_le_r ?_ _) fc
    refine lsum_le _ _ _ (fun col _ => Found.Pnp65.bv_le _ _ (fun hm => ?_))
    have hmiss : anyL (xneg n col) T = false := Found.Pnp91.not_true hm
    have hedge : forall e, e ∈ E -> col e.1 = col e.2 := by
      intro e he
      cases mem_mapL_inv _ e T he with
      | intro v hv =>
        have dv := decode n v (hT v hv.1)
        have xf := anyL_false_all _ T hmiss v hv.1
        rw [dv.2.2.1] at xf
        rw [hv.2]
        exact xneg_false n col _ _ dv.1 dv.2.1 xf
    refine allI_of _ n (fun p _ => ?_)
    show (!(fz E p) || Nat.beq (col p) (col (labs E p))) = true
    rw [<- labs_col col E hedge p, beq_self]
    exact Found.Pnp65.or_true_r _

end Found.Pnp127

#print axioms Found.Pnp127.split_lt
#print axioms Found.Pnp127.decode
#print axioms Found.Pnp127.xneg_false
#print axioms Found.Pnp127.neg_colouring
#print axioms Found.Pnp127.mem_mapL_inv
#print axioms Found.Pnp127.allI_of
#print axioms Found.Pnp127.neg_bound
