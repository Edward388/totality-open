/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 33. found/Pnp33 -- the accept clause and the layout pins (CL3b, 14).

  After the window and boundary clauses, the tableau CNF of a Turing machine (Pnp11,
  Pnp14) has the accept clause [(true, (T, (0, 0)))] and the pin clauses of the layout
  pins allPins pos0 q0 m W (cell pos0 holds the head and the start state q0, every other
  cell is pinned to "no head"). Here W = pos0 + 1 + r. Proved:
    * the accept clause is a block that reads T from any counter register R (not 0, 1);
    * the layout pins of cells 0 .. pos0 are fixed by the machine, so they are one fixed
      EMIT block;
    * for a cell j other than pos0 the layout pins are all false (cell_false), and the
      layout pins of W = pos0 + 1 + r cells split into the fixed part and r such cells;
    * CLOOP (pop register 12, holding r ones; block for cell j in register 14; push a one
      on 14) pushes the pin clauses of cells a, a + 1, ..., a + r - 1, and changes no
      register other than 0, 12 and 14.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp32

namespace Found.Pnp33

open Found.Pnp9 (V)
open Found.Pnp11 (pinCl accCl)
open Found.Pnp14 (allPins cellPins)
open Found.Pnp19 (un app_assoc' app_nil')
open Found.Pnp20
open Found.Pnp21
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr tr_len mapI appI app_nil'' revApp_app)
open Found.Pnp24 (Op cmp bits cost Good block_run)
open Found.Pnp25 (encList encList_app bits_app)
open Found.Pnp26 (cntOf loop_inv)
open Found.Pnp28 (seqI frag_seq)
open Found.Pnp31 (good_app)

theorem pinCl_app (B : List (Nat × (Nat × Bool))) : forall A, pinCl (A ++ B) = pinCl A ++ pinCl B := by
  intro A
  induction A with
  | nil => rfl
  | cons e A ih =>
    cases e with
    | mk j bv =>
      cases bv with
      | mk b v => exact congrArg (fun l => [(v, (0, (j, b)))] :: l) ih

/-! ## The accept clause -/

def accOps (R : Nat) : List Op := [.emit [true, true, true], .un R, .emit [false, false, false]]

theorem acc_bits (cnt : Nat -> Nat) (R T : Nat) (h : cnt R = T) : bits cnt (accOps R) = encList [accCl T] := by
  show [true, true, true] ++ (un (cnt R) ++ ([false, false, false] ++ [])) = _
  rw [h]
  show true :: true :: true :: (un T ++ ([false, false] ++ [false])) =
    true :: true :: true :: (((un T ++ [false, false]) ++ [false]) ++ [])
  rw [app_nil'', app_assoc']

/-- The accept block, with T in register R. -/
theorem acc_run (prog : List Ins) (o R T : Nat) (hf : Frag prog o (cmp 1 0 (accOps R)))
    (h1R : Nat.beq R 1 = false) (h0R : Nat.beq R 0 = false) (x : Nat -> List Bool) (h1 : x 1 = []) (hR : x R = tr T) :
    Runs prog (cost (cntOf x) (accOps R)) o x (o + (cmp 1 0 (accOps R)).length)
      (upd x 0 (revApp (encList [accCl T]) (x 0))) := by
  have hg : Good 1 0 x (cntOf x) (accOps R) :=
    And.intro (And.intro h1R (And.intro h0R (Found.Pnp26.tr_cnt x R T hR))) True.intro
  have c : cntOf x R = T := by show (x R).length = T; rw [hR, tr_len]
  have r := block_run 1 0 prog rfl (cntOf x) (accOps R) o x hf h1 hg
  rw [acc_bits (cntOf x) R T c] at r
  exact r

/-! ## A fixed block -/

theorem fixed_run (prog : List Ins) (o : Nat) (w : List Bool) (hf : Frag prog o (cmp 1 0 [.emit w]))
    (x : Nat -> List Bool) (h1 : x 1 = []) :
    Runs prog (cost (cntOf x) [.emit w]) o x (o + (cmp 1 0 [.emit w]).length) (upd x 0 (revApp w (x 0))) := by
  have r := block_run 1 0 prog rfl (cntOf x) [.emit w] o x hf h1 True.intro
  have e : bits (cntOf x) [.emit w] = w := app_nil'' w
  rw [e] at r
  exact r

/-! ## Layout pins away from the head cell -/

def fc (j : Nat) : Nat -> List (Nat × (Nat × Bool))
  | 0 => [(j, (1, false))]
  | i + 1 => fc j i ++ [(j, (i + 2, false))]

theorem cell_false (pos0 : Nat) (q0 : List Bool) (j : Nat) (h : Nat.beq j pos0 = false) :
    forall i, cellPins pos0 q0 j i = fc j i := by
  intro i
  induction i with
  | zero => exact congrArg (fun z => [(j, (1, z))]) h
  | succ i ih =>
    show cellPins pos0 q0 j i ++ [(j, (i + 2, Nat.beq j pos0 && Found.Pnp7.nthd q0 i))] = fc j i ++ [(j, (i + 2, false))]
    rw [ih]
    exact congrArg (fun z => fc j i ++ [(j, (i + 2, z))]) (congrArg (fun z => z && Found.Pnp7.nthd q0 i) h)

def fcRows (m : Nat) : Nat -> Nat -> List (Nat × (Nat × Bool))
  | _, 0 => []
  | a, r + 1 => fc a m ++ fcRows m (a + 1) r

theorem fcRows_snoc (m : Nat) : forall r a, fcRows m a (r + 1) = fcRows m a r ++ fc (a + r) m := by
  intro r
  induction r with
  | zero => intro a; show fc a m ++ [] = [] ++ fc (a + 0) m; rw [app_nil']; rfl
  | succ r ih =>
    intro a
    show fc a m ++ fcRows m (a + 1) (r + 1) = (fc a m ++ fcRows m (a + 1) r) ++ _
    rw [ih (a + 1), app_assoc', Nat.add_right_comm a 1 r]
    rfl

theorem allPins_split (pos0 : Nat) (q0 : List Bool) (m : Nat) :
    forall r, allPins pos0 q0 m (pos0 + 1 + r) = allPins pos0 q0 m (pos0 + 1) ++ fcRows m (pos0 + 1) r := by
  intro r
  induction r with
  | zero => show allPins pos0 q0 m (pos0 + 1) = allPins pos0 q0 m (pos0 + 1) ++ []; rw [app_nil']
  | succ r ih =>
    have hlt : pos0 < pos0 + 1 + r := Nat.lt_of_lt_of_le (Nat.lt_succ_self pos0) (Nat.le_add_right (pos0 + 1) r)
    have hne : Nat.beq (pos0 + 1 + r) pos0 = false :=
      Found.Pnp2.beq_false_of_ne _ _ (fun e => Nat.lt_irrefl pos0 (Eq.subst (motive := fun z => pos0 < z) e hlt))
    show allPins pos0 q0 m (pos0 + 1 + r) ++ cellPins pos0 q0 (pos0 + 1 + r) m = _
    rw [ih, cell_false pos0 q0 (pos0 + 1 + r) hne m, fcRows_snoc, app_assoc']

/-! ## The block of one cell -/

def uo (b : Nat) : List Op := [.emit [true, true, false, false], .un 14, .emit (un b ++ [false])]

theorem uo_bits (cnt : Nat -> Nat) (j b : Nat) (h : cnt 14 = j) :
    bits cnt (uo b) = encList (pinCl [(j, (b, false))]) := by
  show [true, true, false, false] ++ (un (cnt 14) ++ ((un b ++ [false]) ++ [])) = _
  rw [h]
  show true :: true :: false :: false :: (un j ++ ((un b ++ [false]) ++ [])) =
    true :: true :: false :: false :: (((un j ++ un b) ++ [false]) ++ [])
  rw [app_nil'', app_nil'', app_assoc']

def fcOps : Nat -> List Op
  | 0 => uo 1
  | i + 1 => fcOps i ++ uo (i + 2)

theorem fc_bits (cnt : Nat -> Nat) (j : Nat) (h : cnt 14 = j) :
    forall i, bits cnt (fcOps i) = encList (pinCl (fc j i)) := by
  intro i
  induction i with
  | zero => exact uo_bits cnt j 1 h
  | succ i ih =>
    show bits cnt (fcOps i ++ uo (i + 2)) = encList (pinCl (fc j i ++ [(j, (i + 2, false))]))
    rw [bits_app, ih, pinCl_app, encList_app, uo_bits cnt j (i + 2) h]

theorem good_fc (x : Nat -> List Bool) (j : Nat) (h14 : x 14 = tr j) : forall i, Good 1 0 x (cntOf x) (fcOps i) := by
  have g : forall b, Good 1 0 x (cntOf x) (uo b) := fun _ =>
    And.intro (And.intro rfl (And.intro rfl (Found.Pnp26.tr_cnt x 14 j h14))) True.intro
  intro i
  induction i with
  | zero => exact g 1
  | succ i ih => exact good_app x (cntOf x) _ _ ih (g (i + 2))

def cbody (m : Nat) : List Ins := seqI (cmp 1 0 (fcOps m)) [.push 14 true]

def fcF (m : Nat) (x : Nat -> List Bool) : Nat -> List Bool :=
  let y := upd x 0 (revApp (bits (cntOf x) (fcOps m)) (x 0))
  upd y 14 (true :: y 14)

def nbc (m : Nat) (x : Nat -> List Bool) : Nat := cost (cntOf x) (fcOps m) + 1

theorem len_cbody (m : Nat) : (cbody m).length = (cmp 1 0 (fcOps m)).length + 1 := Found.Pnp29.len_seq _ _

theorem cbody_run (prog : List Ins) (o m j : Nat) (hf : Frag prog o (cbody m)) (x : Nat -> List Bool)
    (h1 : x 1 = []) (h14 : x 14 = tr j) :
    Runs prog (nbc m x) o x (o + (cbody m).length) (fcF m x) := by
  have g := frag_seq prog o _ _ hf
  have r1 := block_run 1 0 prog rfl (cntOf x) (fcOps m) o x g.1 h1 (good_fc x j h14 m)
  have i0 : nthI prog (o + (cmp 1 0 (fcOps m)).length) = some (.push 14 true) := g.2 0 _ rfl
  have r2 : Runs prog 1 (o + (cmp 1 0 (fcOps m)).length) (upd x 0 (revApp (bits (cntOf x) (fcOps m)) (x 0)))
      (o + (cmp 1 0 (fcOps m)).length + 1) (fcF m x) := by
    show (run prog 0 (exec (Cfg.mk (o + (cmp 1 0 (fcOps m)).length) _) (nthI prog (o + (cmp 1 0 (fcOps m)).length)))).pc = _ /\
      forall i, (run prog 0 (exec (Cfg.mk (o + (cmp 1 0 (fcOps m)).length)
        (upd x 0 (revApp (bits (cntOf x) (fcOps m)) (x 0)))) (nthI prog (o + (cmp 1 0 (fcOps m)).length)))).regs i = _
    rw [i0]
    exact And.intro rfl (fun _ => rfl)
  have r3 := runs_seq prog _ _ _ _ _ x _ _ r1 r2
  rw [len_cbody, <- Nat.add_assoc]
  exact r3

theorem fcF_facts (m j : Nat) (x : Nat -> List Bool) (h1 : x 1 = []) (h14 : x 14 = tr j) :
    fcF m x 0 = revApp (encList (pinCl (fc j m))) (x 0) /\ fcF m x 1 = [] /\ fcF m x 14 = tr (j + 1) := by
  have c14 : cntOf x 14 = j := by show (x 14).length = j; rw [h14, tr_len]
  refine And.intro ?_ (And.intro h1 ?_)
  · show revApp (bits (cntOf x) (fcOps m)) (x 0) = _
    rw [fc_bits (cntOf x) j c14 m]
  · show true :: x 14 = tr (j + 1)
    rw [h14]
    rfl

theorem fcF_keep (m : Nat) (x : Nat -> List Bool) (i : Nat) (h0 : Nat.beq i 0 = false) (h14 : Nat.beq i 14 = false) :
    fcF m x i = x i :=
  (upd_other _ 14 i _ h14).trans (upd_other x 0 i _ h0)

/-! ## The cell loop for the layout pins -/

def cloop (m : Nat) : List Ins :=
  appI (appI [.pop 12 ((cbody m).length + 2) 1 1] (mapI (shift 1) (cbody m))) [.jmp 0]

theorem cIter (m : Nat) : forall r a (x : Nat -> List Bool), x 1 = [] -> x 14 = tr a ->
    iter 12 (fcF m) (tr r) x 0 = revApp (encList (pinCl (fcRows m a r))) (x 0) := by
  intro r
  induction r with
  | zero => intro a x _ _; rfl
  | succ r ih =>
    intro a x h1 h14
    have q := fcF_facts m a (upd x 12 (tr r)) h1 h14
    show iter 12 (fcF m) (tr r) (fcF m (upd x 12 (tr r))) 0 = _
    rw [ih (a + 1) _ q.2.1 q.2.2, q.1, <- revApp_app, <- encList_app, <- pinCl_app]
    rfl

theorem cIter_keep (m i : Nat) (h0 : Nat.beq i 0 = false) (h12 : Nat.beq i 12 = false) (h14 : Nat.beq i 14 = false) :
    forall (l : List Bool) (x : Nat -> List Bool), iter 12 (fcF m) l x i = x i := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons b l ih =>
    intro x
    show iter 12 (fcF m) l (fcF m (upd x 12 l)) i = x i
    rw [ih, fcF_keep m _ i h0 h14]
    exact upd_other x 12 i l h12

def Pc (x : Nat -> List Bool) : Prop := x 1 = [] /\ Exists fun j => x 14 = tr j

theorem cloop_run (prog : List Ins) (o m a r : Nat) (hf : Frag prog o (cloop m)) (x : Nat -> List Bool)
    (h1 : x 1 = []) (h14 : x 14 = tr a) (h12 : x 12 = tr r) :
    Runs prog (steps 12 (nbc m) (fcF m) (tr r) x) o x (o + ((cbody m).length + 2)) (iter 12 (fcF m) (tr r) x) /\
    iter 12 (fcF m) (tr r) x 0 = revApp (encList (pinCl (fcRows m a r))) (x 0) := by
  have fa := Found.Pnp23.frag_app_l prog o _ _ hf
  have fbd : Frag prog (o + 1) (cbody m) := Found.Pnp23.frag_app prog o [.pop 12 ((cbody m).length + 2) 1 1] _ fa
  have i0 : nthI prog o = some (.pop 12 (o + ((cbody m).length + 2)) (o + 1) (o + 1)) := fa 0 _ rfl
  have hl : (appI [.pop 12 ((cbody m).length + 2) 1 1] (mapI (shift 1) (cbody m))).length = 1 + (cbody m).length := by
    rw [Found.Pnp24.len_appI, Found.Pnp24.len_mapI]; rfl
  have i1 : nthI prog (o + 1 + (cbody m).length) = some (.jmp o) := by
    have e := hf ((appI [.pop 12 ((cbody m).length + 2) 1 1] (mapI (shift 1) (cbody m))).length + 0) (.jmp 0)
      (Found.Pnp23.nthI_app_r _ [.jmp 0] 0)
    rw [hl, Nat.add_zero, <- Nat.add_assoc] at e
    exact e
  have hbody : forall y, Pc y -> Runs prog (nbc m y) (o + 1) y (o + 1 + (cbody m).length) (fcF m y) := by
    intro y hy
    exact Exists.elim hy.2 fun j hj => cbody_run prog (o + 1) m j fbd y hy.1 hj
  have hP2 : forall y, Pc y -> Pc (fcF m y) := by
    intro y hy
    exact Exists.elim hy.2 fun j hj => by
      have q := fcF_facts m j y hy.1 hj
      exact And.intro q.2.1 (Exists.intro (j + 1) q.2.2)
  have L := loop_inv 12 (nbc m) (fcF m) Pc prog o (cbody m).length (o + ((cbody m).length + 2)) i0 i1 hbody
    (fun y => fcF_keep m y 12 rfl rfl) (fun y _ _ hy _ => hy) hP2 (tr r) x h12 (And.intro h1 (Exists.intro a h14))
  exact And.intro L (cIter m r a x h1 h14)

/-- The layout pins of W = pos0 + 1 + r cells: the fixed part, then what CLOOP writes from
cell pos0 + 1. -/
theorem allPins_enc (pos0 : Nat) (q0 : List Bool) (m r : Nat) :
    encList (pinCl (allPins pos0 q0 m (pos0 + 1 + r))) =
      encList (pinCl (allPins pos0 q0 m (pos0 + 1))) ++ encList (pinCl (fcRows m (pos0 + 1) r)) := by
  rw [allPins_split, pinCl_app, encList_app]

end Found.Pnp33

#print axioms Found.Pnp33.pinCl_app
#print axioms Found.Pnp33.acc_bits
#print axioms Found.Pnp33.acc_run
#print axioms Found.Pnp33.fixed_run
#print axioms Found.Pnp33.cell_false
#print axioms Found.Pnp33.fcRows_snoc
#print axioms Found.Pnp33.allPins_split
#print axioms Found.Pnp33.uo_bits
#print axioms Found.Pnp33.fc_bits
#print axioms Found.Pnp33.good_fc
#print axioms Found.Pnp33.len_cbody
#print axioms Found.Pnp33.cbody_run
#print axioms Found.Pnp33.fcF_facts
#print axioms Found.Pnp33.fcF_keep
#print axioms Found.Pnp33.cIter
#print axioms Found.Pnp33.cIter_keep
#print axioms Found.Pnp33.cloop_run
#print axioms Found.Pnp33.allPins_enc
