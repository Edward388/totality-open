/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 31. found/Pnp31 -- the boundary unit clauses of the tableau (CL3b, 12).

  The tableau CNF (Pnp9) ends with the unit clauses [(false, (t, (W, b)))] for t <= T,
  b < k. For time t (register 3) and the width W (register 9) the k unit clauses of t are
  a straight-line block (Pnp24): per bit b, emit [true, true, false], the unary codes of
  registers 3 and 9, the fixed unary code of b, and [false]. BLOOP pops register 12
  (T + 1 ones) and runs that block, then pushes a one on register 3. Proved:
    * the block of time t writes the encodings of the k unit clauses of t, in order;
    * the block body runs as a fragment and keeps the invariant (register 1 empty,
      register 3 = t for some t, register 9 = W) and register 12;
    * from t = 0 with register 12 holding T + 1 ones, BLOOP pushes onto register 0 the
      encoding of all boundary clauses of the tableau, Pnp9.bounds, in order;
    * the loop changes no register other than 0, 3 and 12.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp30

namespace Found.Pnp31

open Found.Pnp9 (V forR bounds)
open Found.Pnp19 (un app_assoc')
open Found.Pnp20
open Found.Pnp21
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr tr_len mapI appI app_nil'' revApp_app)
open Found.Pnp24 (Op cmp bits cost Good block_run)
open Found.Pnp25 (encList encList_app bits_app)
open Found.Pnp26 (cntOf loop_inv)
open Found.Pnp28 (seqI frag_seq)

/-! ## The block of one time -/

/-- The unit clauses of time t. -/
def U (k W t : Nat) : List (List (Bool × V)) := forR k fun b => [[(false, (t, (W, b)))]]

def uOps (RT RW b : Nat) : List Op := [.emit [true, true, false], .un RT, .un RW, .emit (un b), .emit [false]]

theorem u_bits (cnt : Nat -> Nat) (RT RW t W b : Nat) (hT : cnt RT = t) (hW : cnt RW = W) :
    bits cnt (uOps RT RW b) = encList [[(false, (t, (W, b)))]] := by
  show [true, true, false] ++ (un (cnt RT) ++ (un (cnt RW) ++ (un b ++ ([false] ++ [])))) = _
  rw [hT, hW]
  show true :: true :: false :: (un t ++ (un W ++ (un b ++ [false]))) =
    true :: true :: false :: (((un t ++ (un W ++ un b)) ++ [false]) ++ [])
  rw [app_nil'', app_assoc', app_assoc']

def bdOps (RT RW : Nat) : Nat -> List Op
  | 0 => []
  | b + 1 => bdOps RT RW b ++ uOps RT RW b

theorem bd_bits (cnt : Nat -> Nat) (RT RW t W : Nat) (hT : cnt RT = t) (hW : cnt RW = W) :
    forall n, bits cnt (bdOps RT RW n) = encList (U n W t) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show bits cnt (bdOps RT RW n ++ uOps RT RW n) = encList (U n W t ++ [[(false, (t, (W, n)))]])
    rw [bits_app, ih, encList_app, u_bits cnt RT RW t W n hT hW]

theorem good_app (x : Nat -> List Bool) (cnt : Nat -> Nat) :
    forall (A B : List Op), Good 1 0 x cnt A -> Good 1 0 x cnt B -> Good 1 0 x cnt (A ++ B) := by
  intro A
  induction A with
  | nil => intro B _ hB; exact hB
  | cons op A ih =>
    intro B hA hB
    cases op with
    | emit w => exact ih B hA hB
    | un R => exact And.intro hA.1 (ih B hA.2 hB)

theorem good_bd (x : Nat -> List Bool) (t W : Nat) (h3 : x 3 = tr t) (h9 : x 9 = tr W) :
    forall n, Good 1 0 x (cntOf x) (bdOps 3 9 n) := by
  have c3 : x 3 = tr (cntOf x 3) := Found.Pnp26.tr_cnt x 3 t h3
  have c9 : x 9 = tr (cntOf x 9) := Found.Pnp26.tr_cnt x 9 W h9
  intro n
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    exact good_app x (cntOf x) _ _ ih
      (And.intro (And.intro rfl (And.intro rfl c3)) (And.intro (And.intro rfl (And.intro rfl c9)) True.intro))

/-! ## The body: the block, then t := t + 1 -/

def bbody (k : Nat) : List Ins := seqI (cmp 1 0 (bdOps 3 9 k)) [.push 3 true]

def fb (k : Nat) (x : Nat -> List Bool) : Nat -> List Bool :=
  let y := upd x 0 (revApp (bits (cntOf x) (bdOps 3 9 k)) (x 0))
  upd y 3 (true :: y 3)

def nbb (k : Nat) (x : Nat -> List Bool) : Nat := cost (cntOf x) (bdOps 3 9 k) + 1

theorem len_bbody (k : Nat) : (bbody k).length = (cmp 1 0 (bdOps 3 9 k)).length + 1 :=
  Found.Pnp29.len_seq _ _

theorem bbody_run (prog : List Ins) (o k t W : Nat) (hf : Frag prog o (bbody k)) (x : Nat -> List Bool)
    (h1 : x 1 = []) (h3 : x 3 = tr t) (h9 : x 9 = tr W) :
    Runs prog (nbb k x) o x (o + (bbody k).length) (fb k x) := by
  have g := frag_seq prog o _ _ hf
  have r1 := block_run 1 0 prog rfl (cntOf x) (bdOps 3 9 k) o x g.1 h1 (good_bd x t W h3 h9 k)
  have i0 : nthI prog (o + (cmp 1 0 (bdOps 3 9 k)).length) = some (.push 3 true) := g.2 0 _ rfl
  have r2 : Runs prog 1 (o + (cmp 1 0 (bdOps 3 9 k)).length) (upd x 0 (revApp (bits (cntOf x) (bdOps 3 9 k)) (x 0)))
      (o + (cmp 1 0 (bdOps 3 9 k)).length + 1) (fb k x) := by
    show (run prog 0 (exec (Cfg.mk (o + (cmp 1 0 (bdOps 3 9 k)).length) _) (nthI prog (o + (cmp 1 0 (bdOps 3 9 k)).length)))).pc = _ /\
      forall i, (run prog 0 (exec (Cfg.mk (o + (cmp 1 0 (bdOps 3 9 k)).length)
        (upd x 0 (revApp (bits (cntOf x) (bdOps 3 9 k)) (x 0)))) (nthI prog (o + (cmp 1 0 (bdOps 3 9 k)).length)))).regs i = _
    rw [i0]
    exact And.intro rfl (fun _ => rfl)
  have r3 := runs_seq prog _ _ _ _ _ x _ _ r1 r2
  rw [len_bbody, <- Nat.add_assoc]
  exact r3

/-- What the body does to the registers (no program needed). -/
theorem fb_facts (k t W : Nat) (x : Nat -> List Bool) (h1 : x 1 = []) (h3 : x 3 = tr t) (h9 : x 9 = tr W) :
    fb k x 0 = revApp (encList (U k W t)) (x 0) /\ fb k x 1 = [] /\ fb k x 3 = tr (t + 1) /\ fb k x 9 = tr W := by
  have c3 : cntOf x 3 = t := by show (x 3).length = t; rw [h3, tr_len]
  have c9 : cntOf x 9 = W := by show (x 9).length = W; rw [h9, tr_len]
  refine And.intro ?_ (And.intro h1 (And.intro ?_ h9))
  · show revApp (bits (cntOf x) (bdOps 3 9 k)) (x 0) = _
    rw [bd_bits (cntOf x) 3 9 t W c3 c9 k]
  · show true :: x 3 = tr (t + 1)
    rw [h3]
    rfl

/-- The body changes no register other than 0 and 3. -/
theorem fb_keep (k : Nat) (x : Nat -> List Bool) (i : Nat) (h0 : Nat.beq i 0 = false) (h3 : Nat.beq i 3 = false) :
    fb k x i = x i :=
  (upd_other _ 3 i _ h3).trans (upd_other x 0 i _ h0)

/-! ## The loop -/

def bloop (k : Nat) : List Ins :=
  appI (appI [.pop 12 ((bbody k).length + 2) 1 1] (mapI (shift 1) (bbody k))) [.jmp 0]

def bRows (k W : Nat) : Nat -> Nat -> List Bool
  | _, 0 => []
  | t, m + 1 => encList (U k W t) ++ bRows k W (t + 1) m

theorem bRows_snoc (k W : Nat) :
    forall m t, bRows k W t (m + 1) = bRows k W t m ++ encList (U k W (t + m)) := by
  intro m
  induction m with
  | zero => intro t; show encList (U k W t) ++ [] = [] ++ encList (U k W (t + 0)); rw [app_nil'']; rfl
  | succ m ih =>
    intro t
    show encList (U k W t) ++ bRows k W (t + 1) (m + 1) = (encList (U k W t) ++ bRows k W (t + 1) m) ++ _
    rw [ih (t + 1), app_assoc', Nat.add_right_comm t 1 m]
    rfl

theorem bounds_rows (k W : Nat) : forall n, encList (forR n fun t => U k W t) = bRows k W 0 n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show encList (forR n (fun t => U k W t) ++ U k W n) = _
    rw [encList_app, ih, bRows_snoc, Nat.zero_add]

theorem bIter (k W : Nat) :
    forall m t (x : Nat -> List Bool), x 1 = [] -> x 3 = tr t -> x 9 = tr W ->
      iter 12 (fb k) (tr m) x 0 = revApp (bRows k W t m) (x 0) := by
  intro m
  induction m with
  | zero => intro t x _ _ _; rfl
  | succ m ih =>
    intro t x h1 h3 h9
    have r := fb_facts k t W (upd x 12 (tr m)) h1 h3 h9
    show iter 12 (fb k) (tr m) (fb k (upd x 12 (tr m))) 0 = _
    rw [ih (t + 1) _ r.2.1 r.2.2.1 r.2.2.2, r.1, <- revApp_app]
    rfl

theorem iter_keep (k : Nat) (i : Nat) (h0 : Nat.beq i 0 = false) (h3 : Nat.beq i 3 = false) (h12 : Nat.beq i 12 = false) :
    forall (l : List Bool) (x : Nat -> List Bool), iter 12 (fb k) l x i = x i := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons b l ih =>
    intro x
    show iter 12 (fb k) l (fb k (upd x 12 l)) i = x i
    rw [ih, fb_keep k _ i h0 h3]
    exact upd_other x 12 i l h12

def Pb (W : Nat) (x : Nat -> List Bool) : Prop :=
  x 1 = [] /\ (Exists fun t => x 3 = tr t) /\ x 9 = tr W

/-- The boundary loop from o: from t = 0 with register 12 holding T + 1 ones, it pushes
the encoding of all boundary clauses of the tableau onto register 0. -/
theorem bloop_run (prog : List Ins) (o k W T : Nat) (hf : Frag prog o (bloop k)) (x : Nat -> List Bool)
    (h1 : x 1 = []) (h3 : x 3 = tr 0) (h9 : x 9 = tr W) (h12 : x 12 = tr (T + 1)) :
    Runs prog (steps 12 (nbb k) (fb k) (tr (T + 1)) x) o x (o + ((bbody k).length + 2)) (iter 12 (fb k) (tr (T + 1)) x) /\
    iter 12 (fb k) (tr (T + 1)) x 0 = revApp (encList (bounds k W T)) (x 0) := by
  have fa := Found.Pnp23.frag_app_l prog o _ _ hf
  have fbd : Frag prog (o + 1) (bbody k) := Found.Pnp23.frag_app prog o [.pop 12 ((bbody k).length + 2) 1 1] _ fa
  have i0 : nthI prog o = some (.pop 12 (o + ((bbody k).length + 2)) (o + 1) (o + 1)) := fa 0 _ rfl
  have hl : (appI [.pop 12 ((bbody k).length + 2) 1 1] (mapI (shift 1) (bbody k))).length = 1 + (bbody k).length := by
    rw [Found.Pnp24.len_appI, Found.Pnp24.len_mapI]; rfl
  have i1 : nthI prog (o + 1 + (bbody k).length) = some (.jmp o) := by
    have e := hf ((appI [.pop 12 ((bbody k).length + 2) 1 1] (mapI (shift 1) (bbody k))).length + 0) (.jmp 0)
      (Found.Pnp23.nthI_app_r _ [.jmp 0] 0)
    rw [hl, Nat.add_zero, <- Nat.add_assoc] at e
    exact e
  have hbody : forall y, Pb W y -> Runs prog (nbb k y) (o + 1) y (o + 1 + (bbody k).length) (fb k y) := by
    intro y hy
    exact Exists.elim hy.2.1 fun t ht => bbody_run prog (o + 1) k t W fbd y hy.1 ht hy.2.2
  have hP1 : forall y b l, Pb W y -> y 12 = b :: l -> Pb W (upd y 12 l) := fun y _ _ hy _ => hy
  have hP2 : forall y, Pb W y -> Pb W (fb k y) := by
    intro y hy
    exact Exists.elim hy.2.1 fun t ht => by
      have r := fb_facts k t W y hy.1 ht hy.2.2
      exact And.intro r.2.1 (And.intro (Exists.intro (t + 1) r.2.2.1) r.2.2.2)
  have hx : Pb W x := And.intro h1 (And.intro (Exists.intro 0 h3) h9)
  have L := loop_inv 12 (nbb k) (fb k) (Pb W) prog o (bbody k).length (o + ((bbody k).length + 2)) i0 i1 hbody
    (fun y => fb_keep k y 12 rfl rfl) hP1 hP2 (tr (T + 1)) x h12 hx
  refine And.intro L ?_
  rw [bIter k W (T + 1) 0 x h1 h3 h9]
  show revApp (bRows k W 0 (T + 1)) (x 0) = revApp (encList (forR (T + 1) fun t => U k W t)) (x 0)
  rw [bounds_rows]

end Found.Pnp31

#print axioms Found.Pnp31.u_bits
#print axioms Found.Pnp31.bd_bits
#print axioms Found.Pnp31.good_app
#print axioms Found.Pnp31.good_bd
#print axioms Found.Pnp31.len_bbody
#print axioms Found.Pnp31.bbody_run
#print axioms Found.Pnp31.fb_facts
#print axioms Found.Pnp31.fb_keep
#print axioms Found.Pnp31.bRows_snoc
#print axioms Found.Pnp31.bounds_rows
#print axioms Found.Pnp31.bIter
#print axioms Found.Pnp31.iter_keep
#print axioms Found.Pnp31.bloop_run
