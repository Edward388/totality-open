/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 125. found/Pnp125 -- merging labels along a list of edges (proof complexity
  ladder, step 2: counting colourings that miss a correction set).

  For a list E of edges (u, w) with u <> w, labs E gives every vertex a label: start with x
  itself, and for each edge relabel the two classes of u and w to the smaller label. Then
    labs_le:   labs E x <= x;
    labs_col:  a colouring equal on the two ends of every edge is constant on each class,
               col x = col (labs E x);
    labs_root: every end point p of an edge has labs E p < p, or labs E p = p and another end
               point w has label p.
  A vertex is forced if its label is smaller than itself. Mapping every unforced end point
  to such a w (found by search) is injective, so
    endpoints_le: #end points below n <= 2 * #forced vertices below n.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp124

namespace Found.Pnp125

open Found.Pnp65 (bv selN cntI mn mn_le_l mn_le_r anyI anyI_true cntI_le or_true_r)
open Found.Pnp95 (inj_count)
open Found.Pnp115 (anyL anyL_true mem_cons_cases beq_eq beq_self and_true_l and_true_r)
open Found.Pnp116 (anyL_ex)
open Found.Pnp118 (ble_le le_ble)

def hit (lab : Nat -> Nat) (u w x : Nat) : Bool := Nat.beq (lab x) (lab u) || Nat.beq (lab x) (lab w)

def merge (lab : Nat -> Nat) (u w : Nat) (x : Nat) : Nat := selN (hit lab u w x) (mn (lab u) (lab w)) (lab x)

def labs : List (Nat × Nat) -> Nat -> Nat
  | [] => fun x => x
  | e :: E => merge (labs E) e.1 e.2

/-- p is an end point of an edge of E. -/
def inE (E : List (Nat × Nat)) (p : Nat) : Bool := anyL (fun e => Nat.beq p e.1 || Nat.beq p e.2) E

def fz (E : List (Nat × Nat)) (p : Nat) : Bool := Nat.blt (labs E p) p

theorem mn_cases (a b : Nat) : mn a b = a \/ mn a b = b := by
  show selN (Nat.ble a b) a b = a \/ selN (Nat.ble a b) a b = b
  cases Nat.ble a b with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

theorem or_cases {a b : Bool} (h : (a || b) = true) : a = true \/ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem merge_hit (lab : Nat -> Nat) (u w x : Nat) (h : hit lab u w x = true) : merge lab u w x = mn (lab u) (lab w) := by
  show selN (hit lab u w x) _ _ = _
  rw [h]; rfl

theorem merge_miss (lab : Nat -> Nat) (u w x : Nat) (h : hit lab u w x = false) : merge lab u w x = lab x := by
  show selN (hit lab u w x) _ _ = _
  rw [h]; rfl

theorem hit_u (lab : Nat -> Nat) (u w : Nat) : hit lab u w u = true := by
  show (Nat.beq (lab u) (lab u) || _) = true
  rw [beq_self]; rfl

theorem hit_w (lab : Nat -> Nat) (u w : Nat) : hit lab u w w = true := by
  show (_ || Nat.beq (lab w) (lab w)) = true
  rw [beq_self]; exact or_true_r _

theorem labs_le : forall (E : List (Nat × Nat)) (x : Nat), labs E x <= x
  | [], x => Nat.le_refl x
  | e :: E, x => by
    show merge (labs E) e.1 e.2 x <= x
    cases eh : hit (labs E) e.1 e.2 x with
    | false => rw [merge_miss _ _ _ _ eh]; exact labs_le E x
    | true =>
      rw [merge_hit _ _ _ _ eh]
      cases or_cases eh with
      | inl h => exact Nat.le_trans (mn_le_l _ _) (by rw [<- beq_eq _ _ h]; exact labs_le E x)
      | inr h => exact Nat.le_trans (mn_le_r _ _) (by rw [<- beq_eq _ _ h]; exact labs_le E x)

theorem labs_col (col : Nat -> Nat) : forall E : List (Nat × Nat), (forall e, e ∈ E -> col e.1 = col e.2) ->
    forall x, col x = col (labs E x)
  | [], _, x => rfl
  | e :: E, hE, x => by
    have ih := labs_col col E (fun e' h' => hE e' (List.Mem.tail e h'))
    have he := hE e (List.Mem.head E)
    show col x = col (merge (labs E) e.1 e.2 x)
    cases eh : hit (labs E) e.1 e.2 x with
    | false => rw [merge_miss _ _ _ _ eh]; exact ih x
    | true =>
      rw [merge_hit _ _ _ _ eh]
      -- every member of the merged class has the colour of e.1
      have cu : col (labs E e.1) = col e.1 := (ih e.1).symm
      have cw : col (labs E e.2) = col e.1 := ((ih e.2).symm).trans he.symm
      have cm : col (mn (labs E e.1) (labs E e.2)) = col e.1 := by
        cases mn_cases (labs E e.1) (labs E e.2) with
        | inl q => rw [q]; exact cu
        | inr q => rw [q]; exact cw
      rw [cm]
      cases or_cases eh with
      | inl h => rw [ih x, beq_eq _ _ h]; exact cu
      | inr h => rw [ih x, beq_eq _ _ h]; exact cw

theorem inE_cons (e : Nat × Nat) (E : List (Nat × Nat)) (p : Nat) :
    inE (e :: E) p = ((Nat.beq p e.1 || Nat.beq p e.2) || inE E p) := rfl

theorem labs_root : forall E : List (Nat × Nat), (forall e, e ∈ E -> Not (e.1 = e.2)) ->
    forall p, inE E p = true -> labs E p < p \/ (labs E p = p /\ Exists fun w => inE E w = true /\ Not (w = p) /\ labs E w = p)
  | [], _, _, h => Bool.noConfusion h
  | e :: E, hE, p, hp => by
    have ih := labs_root E (fun e' h' => hE e' (List.Mem.tail e h'))
    have hne := hE e (List.Mem.head E)
    show merge (labs E) e.1 e.2 p < p \/ (merge (labs E) e.1 e.2 p = p /\
      Exists fun w => inE (e :: E) w = true /\ Not (w = p) /\ merge (labs E) e.1 e.2 w = p)
    cases eh : hit (labs E) e.1 e.2 p with
    | true =>
      rw [merge_hit _ _ _ _ eh]
      cases Nat.lt_or_ge (mn (labs E e.1) (labs E e.2)) p with
      | inl l => exact Or.inl l
      | inr g =>
        have hle : mn (labs E e.1) (labs E e.2) <= p := by
          cases or_cases eh with
          | inl h => exact Nat.le_trans (mn_le_l _ _) (by rw [<- beq_eq _ _ h]; exact labs_le E p)
          | inr h => exact Nat.le_trans (mn_le_r _ _) (by rw [<- beq_eq _ _ h]; exact labs_le E p)
        have eqm : mn (labs E e.1) (labs E e.2) = p := Nat.le_antisymm hle g
        refine Or.inr (And.intro eqm ?_)
        have i1 : inE (e :: E) e.1 = true := by rw [inE_cons, beq_self]; rfl
        have i2 : inE (e :: E) e.2 = true := by
          rw [inE_cons, beq_self]
          show ((Nat.beq e.2 e.1 || true) || inE E e.2) = true
          rw [or_true_r]; rfl
        cases Nat.decEq e.1 p with
        | isFalse ne1 =>
          exact Exists.intro e.1 (And.intro i1 (And.intro ne1 (by rw [merge_hit _ _ _ _ (hit_u _ _ _)]; exact eqm)))
        | isTrue e1 =>
          refine Exists.intro e.2 (And.intro i2 (And.intro (fun q => hne (e1.trans q.symm)) ?_))
          rw [merge_hit _ _ _ _ (hit_w _ _ _)]; exact eqm
    | false =>
      rw [merge_miss _ _ _ _ eh]
      have hpE : inE E p = true := by
        rw [inE_cons] at hp
        cases or_cases hp with
        | inr r => exact r
        | inl l =>
          cases or_cases l with
          | inl h1 => rw [beq_eq _ _ h1, hit_u] at eh; exact Bool.noConfusion eh
          | inr h2 => rw [beq_eq _ _ h2, hit_w] at eh; exact Bool.noConfusion eh
      cases ih p hpE with
      | inl l => exact Or.inl l
      | inr r =>
        refine Or.inr (And.intro r.1 ?_)
        cases r.2 with
        | intro w hw =>
          refine Exists.intro w (And.intro ?_ (And.intro hw.2.1 ?_))
          · rw [inE_cons, hw.1, or_true_r]
          · have ehw : hit (labs E) e.1 e.2 w = false := by
              show (Nat.beq (labs E w) (labs E e.1) || Nat.beq (labs E w) (labs E e.2)) = false
              have ehp : (Nat.beq (labs E p) (labs E e.1) || Nat.beq (labs E p) (labs E e.2)) = false := eh
              rw [hw.2.2]
              rw [r.1] at ehp
              exact ehp
            rw [merge_miss _ _ _ _ ehw]
            exact hw.2.2

/-! Counting end points against forced vertices. -/

def srch (g : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | k + 1 => selN (anyI g k) (srch g k) k

theorem srch_spec (g : Nat -> Bool) : forall k, anyI g k = true -> srch g k < k /\ g (srch g k) = true
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    show selN (anyI g k) (srch g k) k < k + 1 /\ g (selN (anyI g k) (srch g k) k) = true
    cases e : anyI g k with
    | true =>
      have t := srch_spec g k e
      exact And.intro (Nat.lt_succ_of_lt t.1) t.2
    | false =>
      have h' : (anyI g k || g k) = true := h
      rw [e] at h'
      exact And.intro (Nat.lt_succ_self k) h'

theorem inE_lt (E : List (Nat × Nat)) (n : Nat) (hE : forall e, e ∈ E -> e.1 < n /\ e.2 < n) (p : Nat)
    (h : inE E p = true) : p < n := by
  cases anyL_ex _ E h with
  | intro e he =>
    cases or_cases he.2 with
    | inl l => rw [beq_eq _ _ l]; exact (hE e he.1).1
    | inr r => rw [beq_eq _ _ r]; exact (hE e he.1).2

theorem blt_of_lt (a b : Nat) (h : a < b) : Nat.blt a b = true := le_ble (a + 1) b h
theorem lt_of_blt (a b : Nat) (h : Nat.blt a b = true) : a < b := ble_le (a + 1) b h

theorem cntI_split2 (g h : Nat -> Bool) : forall k, cntI g k = cntI (fun p => g p && h p) k + cntI (fun p => g p && !(h p)) k
  | 0 => rfl
  | k + 1 => by
    show cntI g k + bv (g k) = cntI (fun p => g p && h p) k + bv (g k && h k) + (cntI (fun p => g p && !(h p)) k + bv (g k && !(h k)))
    rw [cntI_split2 g h k, Found.Pnp115.bv_split (g k) (h k), Found.Pnp93.add4]

def wg (E : List (Nat × Nat)) (p w : Nat) : Bool := inE E w && !(Nat.beq w p) && Nat.beq (labs E w) p

theorem endpoints_le (E : List (Nat × Nat)) (n : Nat) (hE : forall e, e ∈ E -> Not (e.1 = e.2) /\ e.1 < n /\ e.2 < n) :
    cntI (inE E) n <= 2 * cntI (fz E) n := by
  rw [cntI_split2 (inE E) (fz E) n, Nat.two_mul]
  refine Nat.add_le_add (cntI_le _ _ n (fun j _ h => and_true_r h)) ?_
  refine inj_count _ (fun p => srch (wg E p) n) n n (fz E) ?_ ?_
  · intro x hx hA
    have hin : inE E x = true := and_true_l hA
    have hfz : fz E x = false := Found.Pnp91.not_true (and_true_r hA)
    have hroot := labs_root E (fun e h => (hE e h).1) x hin
    have hlx : labs E x = x := by
      cases hroot with
      | inl l =>
        have hfz' : Nat.blt (labs E x) x = false := hfz
        rw [blt_of_lt _ _ l] at hfz'; exact Bool.noConfusion hfz'
      | inr r => exact r.1
    cases hroot with
    | inl l => rw [hlx] at l; exact absurd l (Nat.lt_irrefl x)
    | inr r =>
      cases r.2 with
      | intro w hw =>
        have hwn : w < n := inE_lt E n (fun e h => (hE e h).2) w hw.1
        have hwg : wg E x w = true := by
          show (inE E w && !(Nat.beq w x) && Nat.beq (labs E w) x) = true
          rw [hw.1, hw.2.2, beq_self]
          cases e : Nat.beq w x with
          | true => exact absurd (beq_eq w x e) hw.2.1
          | false => rfl
        have sp := srch_spec (wg E x) n (anyI_true _ w hwg n hwn)
        refine And.intro sp.1 ?_
        have w' := sp.2
        have l1 : labs E (srch (wg E x) n) = x := beq_eq _ _ (and_true_r w')
        have l2 : Not (srch (wg E x) n = x) := by
          intro q
          have t := and_true_r (and_true_l w')
          have t' : (!(Nat.beq (srch (wg E x) n) x)) = true := t
          rw [q, beq_self] at t'
          exact Bool.noConfusion t'
        show Nat.blt (labs E (srch (wg E x) n)) (srch (wg E x) n) = true
        rw [l1]
        refine blt_of_lt _ _ ?_
        have hle := labs_le E (srch (wg E x) n)
        rw [l1] at hle
        cases Nat.lt_or_ge x (srch (wg E x) n) with
        | inl l => exact l
        | inr g => exact absurd (Nat.le_antisymm hle g).symm l2
  · intro x y hx hy hAx hAy he
    have lx : forall z, z < n -> (inE E z && !(fz E z)) = true -> labs E (srch (wg E z) n) = z := by
      intro z hz hA
      have hin : inE E z = true := and_true_l hA
      have hfz : fz E z = false := Found.Pnp91.not_true (and_true_r hA)
      cases labs_root E (fun e h => (hE e h).1) z hin with
      | inl l =>
        have hfz' : Nat.blt (labs E z) z = false := hfz
        rw [blt_of_lt _ _ l] at hfz'; exact Bool.noConfusion hfz'
      | inr r =>
        cases r.2 with
        | intro w hw =>
          have hwn : w < n := inE_lt E n (fun e h => (hE e h).2) w hw.1
          have hwg : wg E z w = true := by
            show (inE E w && !(Nat.beq w z) && Nat.beq (labs E w) z) = true
            rw [hw.1, hw.2.2, beq_self]
            cases e : Nat.beq w z with
            | true => exact absurd (beq_eq w z e) hw.2.1
            | false => rfl
          exact beq_eq _ _ (and_true_r (srch_spec (wg E z) n (anyI_true _ w hwg n hwn)).2)
    have ex := lx x hx hAx
    have ey := lx y hy hAy
    have he' : srch (wg E x) n = srch (wg E y) n := he
    rw [he'] at ex
    exact ex.symm.trans ey

end Found.Pnp125

#print axioms Found.Pnp125.mn_cases
#print axioms Found.Pnp125.or_cases
#print axioms Found.Pnp125.merge_hit
#print axioms Found.Pnp125.merge_miss
#print axioms Found.Pnp125.hit_u
#print axioms Found.Pnp125.hit_w
#print axioms Found.Pnp125.labs_le
#print axioms Found.Pnp125.labs_col
#print axioms Found.Pnp125.inE_cons
#print axioms Found.Pnp125.labs_root
#print axioms Found.Pnp125.srch_spec
#print axioms Found.Pnp125.inE_lt
#print axioms Found.Pnp125.blt_of_lt
#print axioms Found.Pnp125.lt_of_blt
#print axioms Found.Pnp125.cntI_split2
#print axioms Found.Pnp125.endpoints_le
