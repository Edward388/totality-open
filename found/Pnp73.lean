/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 73. found/Pnp73 -- the LCHK fragment: a length check in unary (toward
  search-to-decision on the register machine, open lemma O5rm).

  LCHK T U D fl moves register T onto D (reversed), popping one bit of U for every bit of T;
  if U runs out first it leaves through the failure exit fl. Layout (offsets from o):
    0: pop T (empty -> 7, 0 -> 1, 1 -> 4)   1: pop U (empty -> fl, else -> 2)
    2: push D false   3: jmp 0   4: pop U (empty -> fl, else -> 5)   5: push D true   6: jmp 0
  with the success exit 7. lc t u d = (ok, T, U, D) is the result on any contents, lcN its
  number of steps. Proved:
    * lchk_run: from o with T = t, U = u, LCHK runs lcN t u steps to o + 7 (ok) or o + fl
      (not ok) with T, U, D as lc says and every other register unchanged;
    * lcN_le: lcN t u <= 4 |t| + 1;
    * lc_le: if |t| <= |u| then ok and D = revApp t d;  lc_gt: if |u| < |t| then not ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp72

namespace Found.Pnp73

open Found.Pnp20 (Ins Cfg upd upd_same upd_other nthI revApp)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons nsym bsel)

def lchkP (T U D fl : Nat) : List Ins :=
  [.pop T 7 1 4, .pop U fl 2 2, .push D false, .jmp 0, .pop U fl 5 5, .push D true, .jmp 0]

structure LcAt (prog : List Ins) (o T U D fl : Nat) : Prop where
  i0 : nthI prog o = some (.pop T (o + 7) (o + 1) (o + 4))
  i1 : nthI prog (o + 1) = some (.pop U (o + fl) (o + 2) (o + 2))
  i2 : nthI prog (o + 2) = some (.push D false)
  i3 : nthI prog (o + 3) = some (.jmp o)
  i4 : nthI prog (o + 4) = some (.pop U (o + fl) (o + 5) (o + 5))
  i5 : nthI prog (o + 5) = some (.push D true)
  i6 : nthI prog (o + 6) = some (.jmp o)

theorem lcAt_of_frag (prog : List Ins) (o T U D fl : Nat) (hf : Frag prog o (lchkP T U D fl)) :
    LcAt prog o T U D fl :=
  LcAt.mk (hf 0 _ rfl) (hf 1 _ rfl) (hf 2 _ rfl) (hf 3 _ rfl) (hf 4 _ rfl) (hf 5 _ rfl) (hf 6 _ rfl)

/-- (ok, T, U, D) after LCHK. -/
def lc : List Bool -> List Bool -> List Bool -> Bool × List Bool × List Bool × List Bool
  | [], u, d => (true, [], u, d)
  | _ :: t, [], d => (false, t, [], d)
  | b :: t, _ :: u, d => lc t u (b :: d)

def lcN : List Bool -> List Bool -> Nat
  | [], _ => 1
  | _ :: _, [] => 2
  | _ :: t, _ :: u => 4 + lcN t u

/-- Registers T, U, D set. -/
def fin3 (r : Nat -> List Bool) (T U D : Nat) (q : Bool × List Bool × List Bool × List Bool) : Nat -> List Bool :=
  upd (upd (upd r T q.2.1) U q.2.2.1) D q.2.2.2

/-- Two register functions that agree off T, U, D give the same fin3. -/
theorem fin3_absorb (T U D : Nat) (r y : Nat -> List Bool)
    (h : forall i, Nat.beq i T = false -> Nat.beq i U = false -> Nat.beq i D = false -> y i = r i)
    (q : Bool × List Bool × List Bool × List Bool) : forall i, fin3 y T U D q i = fin3 r T U D q i := by
  intro i
  show upd (upd (upd y T q.2.1) U q.2.2.1) D q.2.2.2 i = upd (upd (upd r T q.2.1) U q.2.2.1) D q.2.2.2 i
  cases eD : Nat.beq i D with
  | true => rw [Found.Pnp2.beq_eq i D eD, upd_same, upd_same]
  | false =>
    rw [upd_other _ D i _ eD, upd_other _ D i _ eD]
    cases eU : Nat.beq i U with
    | true => rw [Found.Pnp2.beq_eq i U eU, upd_same, upd_same]
    | false =>
      rw [upd_other _ U i _ eU, upd_other _ U i _ eU]
      cases eT : Nat.beq i T with
      | true => rw [Found.Pnp2.beq_eq i T eT, upd_same, upd_same]
      | false => rw [upd_other _ T i _ eT, upd_other _ T i _ eT]; exact h i eT eU eD

/-- A register function with the right T, U, D that agrees with r elsewhere is fin3 r. -/
theorem fin3_ext (T U D : Nat) (r y : Nat -> List Bool) (q : Bool × List Bool × List Bool × List Bool)
    (hT : y T = q.2.1) (hU : y U = q.2.2.1) (hD : y D = q.2.2.2)
    (h : forall i, Nat.beq i T = false -> Nat.beq i U = false -> Nat.beq i D = false -> y i = r i) :
    forall i, y i = fin3 r T U D q i := by
  intro i
  show y i = upd (upd (upd r T q.2.1) U q.2.2.1) D q.2.2.2 i
  cases eD : Nat.beq i D with
  | true => rw [Found.Pnp2.beq_eq i D eD, upd_same, hD]
  | false =>
    rw [upd_other _ D i _ eD]
    cases eU : Nat.beq i U with
    | true => rw [Found.Pnp2.beq_eq i U eU, upd_same, hU]
    | false =>
      rw [upd_other _ U i _ eU]
      cases eT : Nat.beq i T with
      | true => rw [Found.Pnp2.beq_eq i T eT, upd_same, hT]
      | false => rw [upd_other _ T i _ eT]; exact h i eT eU eD

theorem lchk_run (prog : List Ins) (o T U D fl : Nat) (hl : LcAt prog o T U D fl)
    (hTU : Nat.beq T U = false) (hTD : Nat.beq T D = false) (hUD : Nat.beq U D = false) :
    forall (t u : List Bool) (r : Nat -> List Bool), r T = t -> r U = u ->
      Runs prog (lcN t u) o r (bsel (lc t u (r D)).1 (o + 7) (o + fl)) (fin3 r T U D (lc t u (r D)))
  | [], u, r, ht, hu => by
    have s0 := run1_pop_nil prog o T (o + 7) (o + 1) (o + 4) hl.i0 r ht
    exact And.intro s0.1 (fun i => (s0.2 i).trans (fin3_ext T U D r r _ ht hu rfl (fun _ _ _ _ => rfl) i))
  | b :: t, [], r, ht, hu => by
    have s0 := run1_pop_cons prog o T (o + 7) (o + 1) (o + 4) hl.i0 r b t ht
    have hu1 : upd r T t U = [] := by rw [upd_other r T U t (nsym T U hTU)]; exact hu
    have s1 : Runs prog 1 (bsel b (o + 4) (o + 1)) (upd r T t) (o + fl) (upd r T t) := by
      cases b with
      | false => exact run1_pop_nil prog (o + 1) U (o + fl) (o + 2) (o + 2) hl.i1 _ hu1
      | true => exact run1_pop_nil prog (o + 4) U (o + fl) (o + 5) (o + 5) hl.i4 _ hu1
    have s := runs_seq prog 1 1 o _ (o + fl) r _ _ s0 s1
    refine And.intro s.1 (fun i => (s.2 i).trans ?_)
    exact fin3_ext T U D r (upd r T t) _ (upd_same r T t) hu1 (upd_other r T D t (nsym T D hTD))
      (fun j hj _ _ => upd_other r T j t hj) i
  | b :: t, c :: u, r, ht, hu => by
    have s0 := run1_pop_cons prog o T (o + 7) (o + 1) (o + 4) hl.i0 r b t ht
    have hu1 : upd r T t U = c :: u := by rw [upd_other r T U t (nsym T U hTU)]; exact hu
    -- y1: T = t, U = u, D = b :: r D
    have hD1 : upd (upd r T t) U u D = r D := by
      rw [upd_other _ U D u (nsym U D hUD), upd_other r T D t (nsym T D hTD)]
    have hstep : Runs prog 4 o r o (upd (upd (upd r T t) U u) D (b :: r D)) := by
      cases b with
      | false =>
        have s1 := run1_pop_cons prog (o + 1) U (o + fl) (o + 2) (o + 2) hl.i1 _ c u hu1
        have e2 : bsel c (o + 2) (o + 2) = o + 2 := by cases c with | false => rfl | true => rfl
        rw [e2] at s1
        have s2 := run1_push prog (o + 2) D false hl.i2 (upd (upd r T t) U u)
        have s := runs_seq prog 3 1 o (o + 3) o r _ _
          (runs_seq prog 2 1 o (o + 2) (o + 3) r _ _ (runs_seq prog 1 1 o (o + 1) (o + 2) r _ _ s0 s1) s2)
          (run1_jmp prog (o + 3) o hl.i3 _)
        refine And.intro s.1 (fun i => (s.2 i).trans ?_)
        rw [hD1]
      | true =>
        have s1 := run1_pop_cons prog (o + 4) U (o + fl) (o + 5) (o + 5) hl.i4 _ c u hu1
        have e5 : bsel c (o + 5) (o + 5) = o + 5 := by cases c with | false => rfl | true => rfl
        rw [e5] at s1
        have s2 := run1_push prog (o + 5) D true hl.i5 (upd (upd r T t) U u)
        have s := runs_seq prog 3 1 o (o + 6) o r _ _
          (runs_seq prog 2 1 o (o + 5) (o + 6) r _ _ (runs_seq prog 1 1 o (o + 4) (o + 5) r _ _ s0 s1) s2)
          (run1_jmp prog (o + 6) o hl.i6 _)
        refine And.intro s.1 (fun i => (s.2 i).trans ?_)
        rw [hD1]
    have hT2 : upd (upd (upd r T t) U u) D (b :: r D) T = t := by
      rw [upd_other _ D T _ hTD, upd_other _ U T u hTU, upd_same]
    have hU2 : upd (upd (upd r T t) U u) D (b :: r D) U = u := by
      rw [upd_other _ D U _ hUD, upd_same]
    have hD2 : upd (upd (upd r T t) U u) D (b :: r D) D = b :: r D := upd_same _ D _
    have rest := lchk_run prog o T U D fl hl hTU hTD hUD t u _ hT2 hU2
    rw [hD2] at rest
    have s := runs_seq prog 4 (lcN t u) o o _ r _ _ hstep rest
    refine And.intro s.1 (fun i => (s.2 i).trans ?_)
    refine fin3_absorb T U D r _ (fun j hj hu' hd => ?_) _ i
    rw [upd_other _ D j _ hd, upd_other _ U j u hu', upd_other r T j t hj]

theorem lcN_le : forall t u : List Bool, lcN t u <= 4 * t.length + 1
  | [], _ => Nat.le_refl 1
  | _ :: t, [] => by
    show 2 <= 4 * (t.length + 1) + 1
    rw [Nat.left_distrib, Nat.mul_one]
    exact Nat.le_trans (Nat.le_add_left 2 3) (Nat.le_add_left 5 (4 * t.length))
  | _ :: t, _ :: u => by
    show 4 + lcN t u <= 4 * (t.length + 1) + 1
    rw [Nat.left_distrib, Nat.mul_one, Nat.add_right_comm, Nat.add_comm (4 * t.length + 1) 4]
    exact Nat.add_le_add_left (lcN_le t u) 4

theorem lc_le : forall (t u d : List Bool), t.length <= u.length ->
    (lc t u d).1 = true /\ (lc t u d).2.2.2 = revApp t d
  | [], _, _, _ => And.intro rfl rfl
  | _ :: t, [], _, h => absurd h (Nat.not_succ_le_zero t.length)
  | b :: t, _ :: u, d, h => lc_le t u (b :: d) (Nat.le_of_succ_le_succ h)

theorem lc_gt : forall (t u d : List Bool), u.length < t.length -> (lc t u d).1 = false
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _ => rfl
  | b :: t, _ :: u, d, h => lc_gt t u (b :: d) (Nat.lt_of_succ_lt_succ h)

end Found.Pnp73

#print axioms Found.Pnp73.lcAt_of_frag
#print axioms Found.Pnp73.fin3_absorb
#print axioms Found.Pnp73.fin3_ext
#print axioms Found.Pnp73.lchk_run
#print axioms Found.Pnp73.lcN_le
#print axioms Found.Pnp73.lc_le
#print axioms Found.Pnp73.lc_gt
