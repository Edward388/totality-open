/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 30. found/Pnp30 -- the time loop: all window clauses of the tableau (CL3b, 11).

  TLOOP: pop register 11 (T ones) -> exit / one time round (Pnp29), jump back. Proved:
    * the round invariant (scratch registers empty, 3 = t, 4 = t + 1 for some t, 9 = W,
      10 = W - 1) is kept, and the round keeps register 11;
    * after the loop has run over T ones from t = 0, register 0 holds (pushed) the
      encoding of all window clauses of the tableau, Pnp9.windows, in order: the
      encList of windows delta k W T equals the rows written round by round.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp29

namespace Found.Pnp30

open Found.Pnp8 (window)
open Found.Pnp9 (nbV forR windows)
open Found.Pnp20
open Found.Pnp21
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr tr_len mapI appI app_nil'' revApp_app)
open Found.Pnp25 (encList encList_app)
open Found.Pnp26 (winJ loop_inv)
open Found.Pnp28 (seqI)
open Found.Pnp29

/-! ## Rows -/

def row (k : Nat) (delta : List Bool -> Nat -> Bool) (W' t : Nat) : List Bool :=
  encList (X k delta (W' + 1) t 0) ++ winJ k delta (W' + 1) t 1 W'

def tRows (k : Nat) (delta : List Bool -> Nat -> Bool) (W' : Nat) : Nat -> Nat -> List Bool
  | _, 0 => []
  | t, m + 1 => row k delta W' t ++ tRows k delta W' (t + 1) m

theorem app_assoc3 (A B C : List Bool) : (A ++ B) ++ C = A ++ (B ++ C) := Found.Pnp19.app_assoc' A B C

theorem winJ_snoc (k : Nat) (delta : List Bool -> Nat -> Bool) (W t : Nat) :
    forall m a, winJ k delta W t a (m + 1) = winJ k delta W t a m ++ encList (X k delta W t (a + m)) := by
  intro m
  induction m with
  | zero => intro a; show encList (X k delta W t a) ++ [] = [] ++ encList (X k delta W t (a + 0)); rw [app_nil'']; rfl
  | succ m ih =>
    intro a
    show encList (X k delta W t a) ++ winJ k delta W t (a + 1) (m + 1) =
      (encList (X k delta W t a) ++ winJ k delta W t (a + 1) m) ++ encList (X k delta W t (a + (m + 1)))
    rw [ih (a + 1), app_assoc3, Nat.add_right_comm a 1 m]
    rfl

theorem row_eq (k : Nat) (delta : List Bool -> Nat -> Bool) (W' t : Nat) :
    forall m, encList (forR (m + 1) fun j => X k delta (W' + 1) t j) =
      encList (X k delta (W' + 1) t 0) ++ winJ k delta (W' + 1) t 1 m := by
  intro m
  induction m with
  | zero => show encList ([] ++ X k delta (W' + 1) t 0) = encList (X k delta (W' + 1) t 0) ++ []; rw [app_nil'']; rfl
  | succ m ih =>
    show encList (forR (m + 1) (fun j => X k delta (W' + 1) t j) ++ X k delta (W' + 1) t (m + 1)) = _
    rw [encList_app, ih, winJ_snoc, app_assoc3, Nat.add_comm 1 m]

theorem tRows_snoc (k : Nat) (delta : List Bool -> Nat -> Bool) (W' : Nat) :
    forall m t, tRows k delta W' t (m + 1) = tRows k delta W' t m ++ row k delta W' (t + m) := by
  intro m
  induction m with
  | zero => intro t; show row k delta W' t ++ [] = [] ++ row k delta W' (t + 0); rw [app_nil'']; rfl
  | succ m ih =>
    intro t
    show row k delta W' t ++ tRows k delta W' (t + 1) (m + 1) = (row k delta W' t ++ tRows k delta W' (t + 1) m) ++ _
    rw [ih (t + 1), app_assoc3, Nat.add_right_comm t 1 m]
    rfl

/-- The window clauses of the tableau are the rows, in order. -/
theorem windows_rows (k : Nat) (delta : List Bool -> Nat -> Bool) (W' : Nat) :
    forall T, encList (windows delta k (W' + 1) T) = tRows k delta W' 0 T := by
  intro T
  induction T with
  | zero => rfl
  | succ T ih =>
    show encList (windows delta k (W' + 1) T ++ forR (W' + 1) (fun j => X k delta (W' + 1) T j)) = _
    rw [encList_app, ih, row_eq, tRows_snoc, Nat.zero_add]
    rfl

/-! ## The time loop -/

def tloop (k : Nat) (delta : List Bool -> Nat -> Bool) : List Ins :=
  appI (appI [.pop 11 ((rnd k delta).length + 2) 1 1] (mapI (shift 1) (rnd k delta))) [.jmp 0]

def Pt (W' : Nat) (x : Nat -> List Bool) : Prop :=
  x 1 = [] /\ x 2 = [] /\ (Exists fun t => x 3 = tr t /\ x 4 = tr (t + 1)) /\ x 9 = tr (W' + 1) /\ x 10 = tr W'

/-- What a round does to the registers (no program needed). -/
theorem rnd_facts (k : Nat) (delta : List Bool -> Nat -> Bool) (W' t : Nat) (x : Nat -> List Bool)
    (h1 : x 1 = []) (h2 : x 2 = []) (h3 : x 3 = tr t) (h4 : x 4 = tr (t + 1)) :
    rndF k delta W' x 0 = revApp (row k delta W' t) (x 0) /\ rndF k delta W' x 1 = [] /\ rndF k delta W' x 2 = [] /\
    rndF k delta W' x 3 = tr (t + 1) /\ rndF k delta W' x 4 = tr (t + 2) := by
  have h82 : st8 k delta W' x 2 = tr W' := by show tr W' ++ x 2 = tr W'; rw [h2, app_nil'']
  have sp := Found.Pnp26.iter_spec k delta (W' + 1) t W' 0 (st8 k delta W' x) h82 h3 h4 rfl rfl rfl
  have c3 : Found.Pnp26.cntOf (st5 W' x) 3 = t := by show (x 3).length = t; rw [h3, tr_len]
  have c4 : Found.Pnp26.cntOf (st5 W' x) 4 = t + 1 := by show (x 4).length = t + 1; rw [h4, tr_len]
  have c5 : Found.Pnp26.cntOf (st5 W' x) 5 = Found.Pnp9.leftIdx (W' + 1) 0 := by
    show (tr (W' + 1) ++ []).length = W' + 1; rw [app_nil'', tr_len]
  have hb := Found.Pnp25.bOps_bits (Found.Pnp26.cntOf (st5 W' x)) 3 4 5 6 7 k (W' + 1) t 0 delta c3 c4 c5 rfl rfl k
  refine And.intro ?_ (And.intro (sp.2.2.2.2.1.trans h1) (And.intro (Found.Pnp28.iter_two k delta _ _ h82) (And.intro ?_ ?_)))
  · show iter 2 (Found.Pnp26.fB k delta) (tr W') (st8 k delta W' x) 0 = _
    rw [sp.1]
    show revApp (winJ k delta (W' + 1) t (0 + 1) W')
      (revApp (Found.Pnp24.bits (Found.Pnp26.cntOf (st5 W' x)) (Found.Pnp25.bOps 3 4 5 6 7 k delta k)) (x 0)) = _
    rw [hb, ← revApp_app]
    rfl
  · show true :: iter 2 (Found.Pnp26.fB k delta) (tr W') (st8 k delta W' x) 3 = tr (t + 1)
    rw [sp.2.2.2.2.2.1]; rfl
  · show true :: iter 2 (Found.Pnp26.fB k delta) (tr W') (st8 k delta W' x) 4 = tr (t + 2)
    rw [sp.2.2.2.2.2.2]; rfl

theorem tIter (k : Nat) (delta : List Bool -> Nat -> Bool) (W' : Nat) :
    forall m t (x : Nat -> List Bool), x 1 = [] -> x 2 = [] -> x 3 = tr t -> x 4 = tr (t + 1) ->
      iter 11 (rndF k delta W') (tr m) x 0 = revApp (tRows k delta W' t m) (x 0) := by
  intro m
  induction m with
  | zero => intro t x _ _ _ _; rfl
  | succ m ih =>
    intro t x h1 h2 h3 h4
    have r := rnd_facts k delta W' t (upd x 11 (tr m)) h1 h2 h3 h4
    show iter 11 (rndF k delta W') (tr m) (rndF k delta W' (upd x 11 (tr m))) 0 = _
    rw [ih (t + 1) _ r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2, r.1, ← revApp_app]
    rfl

/-- The time loop from o: from t = 0 with register 11 holding T ones, it pushes the
encoding of all window clauses of the tableau onto register 0. -/
theorem tloop_run (prog : List Ins) (o k : Nat) (delta : List Bool -> Nat -> Bool) (W' T : Nat)
    (hf : Frag prog o (tloop k delta)) (x : Nat -> List Bool)
    (h1 : x 1 = []) (h2 : x 2 = []) (h3 : x 3 = tr 0) (h4 : x 4 = tr 1)
    (h9 : x 9 = tr (W' + 1)) (h10 : x 10 = tr W') (h11 : x 11 = tr T) :
    Runs prog (steps 11 (rndCost k delta W') (rndF k delta W') (tr T) x) o x (o + ((rnd k delta).length + 2))
      (iter 11 (rndF k delta W') (tr T) x) /\
    iter 11 (rndF k delta W') (tr T) x 0 = revApp (encList (windows delta k (W' + 1) T)) (x 0) := by
  have fa := Found.Pnp23.frag_app_l prog o _ _ hf
  have fb : Frag prog (o + 1) (rnd k delta) := Found.Pnp23.frag_app prog o [.pop 11 ((rnd k delta).length + 2) 1 1] _ fa
  have i0 : nthI prog o = some (.pop 11 (o + ((rnd k delta).length + 2)) (o + 1) (o + 1)) := fa 0 _ rfl
  have hl : (appI [.pop 11 ((rnd k delta).length + 2) 1 1] (mapI (shift 1) (rnd k delta))).length = 1 + (rnd k delta).length := by
    rw [Found.Pnp24.len_appI, Found.Pnp24.len_mapI]; rfl
  have i1 : nthI prog (o + 1 + (rnd k delta).length) = some (.jmp o) := by
    have e := hf ((appI [.pop 11 ((rnd k delta).length + 2) 1 1] (mapI (shift 1) (rnd k delta))).length + 0) (.jmp 0)
      (Found.Pnp23.nthI_app_r _ [.jmp 0] 0)
    rw [hl, Nat.add_zero, ← Nat.add_assoc] at e
    exact e
  have hbody : forall y, Pt W' y -> Runs prog (rndCost k delta W' y) (o + 1) y (o + 1 + (rnd k delta).length) (rndF k delta W' y) := by
    intro y hy
    exact Exists.elim hy.2.2.1 fun t ht => (rnd_run prog (o + 1) k delta W' t fb y hy.1 hy.2.1 ht.1 ht.2 hy.2.2.2.1 hy.2.2.2.2).1
  have hP1 : forall y b l, Pt W' y -> y 11 = b :: l -> Pt W' (upd y 11 l) := fun y _ _ hy _ => hy
  have hP2 : forall y, Pt W' y -> Pt W' (rndF k delta W' y) := by
    intro y hy
    exact Exists.elim hy.2.2.1 fun t ht => by
      have r := rnd_facts k delta W' t y hy.1 hy.2.1 ht.1 ht.2
      exact And.intro r.2.1 (And.intro r.2.2.1 (And.intro (Exists.intro (t + 1) (And.intro r.2.2.2.1 r.2.2.2.2))
        (And.intro ((rndF_keep k delta W' y 9 (Nat.le_refl 9)).trans hy.2.2.2.1)
          ((rndF_keep k delta W' y 10 (Nat.le_succ 9)).trans hy.2.2.2.2))))
  have hx : Pt W' x := And.intro h1 (And.intro h2 (And.intro (Exists.intro 0 (And.intro h3 h4)) (And.intro h9 h10)))
  have L := loop_inv 11 (rndCost k delta W') (rndF k delta W') (Pt W') prog o (rnd k delta).length
    (o + ((rnd k delta).length + 2)) i0 i1 hbody (fun y => rndF_keep k delta W' y 11 (Nat.le_of_ble_eq_true rfl)) hP1 hP2 (tr T) x h11 hx
  refine And.intro L ?_
  rw [tIter k delta W' T 0 x h1 h2 h3 h4, windows_rows]

end Found.Pnp30

#print axioms Found.Pnp30.app_assoc3
#print axioms Found.Pnp30.winJ_snoc
#print axioms Found.Pnp30.row_eq
#print axioms Found.Pnp30.tRows_snoc
#print axioms Found.Pnp30.windows_rows
#print axioms Found.Pnp30.rnd_facts
#print axioms Found.Pnp30.tIter
#print axioms Found.Pnp30.tloop_run
