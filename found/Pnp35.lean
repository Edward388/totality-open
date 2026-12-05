/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 35. found/Pnp35 -- the whole tableau writer (CL3b, 16).

  WRITER = TLOOP (window clauses); COPY 3 -> 15 (T); COPY 4 -> 12 (T + 1); CLEAR 3;
  BLOOP (boundary clauses); the accept block (T from 15); the fixed block of the layout
  pins of cells 0 .. pos0; EMIT pos0 + 1 ones on 14; COPY 10 -> 12; DROP 12 pos0 (12 = r);
  CLOOP (layout pins of cells pos0 + 1 .. W - 1); CLEAR 14; EMIT s ones on 14; the input
  loop (pins of the input at cells s, s + 1, ...); push 0 on 0.
  Proved: from registers 0 .. 4 = [], [], [], [], 1; 9 = W = pos0 + r + 1; 10 = W - 1;
  11 = T; 12, 14, 15 empty; 13 = the input l, the writer runs as one fragment and leaves on
  register 0 the reversed CNF encoding (Pnp19.encCNF) of the whole tableau CNF of the
  machine with layout and input pins (Pnp11.full, Pnp14.allPins, inPins), and keeps every
  register from 16 on.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp34
import found.Pnp41

namespace Found.Pnp35

open Found.Pnp9 (V windows bounds)
open Found.Pnp11 (pinCl accCl full)
open Found.Pnp14 (allPins inPins)
open Found.Pnp19 (encCNF)
open Found.Pnp20
open Found.Pnp21
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr tr_len mapI appI app_nil'' revApp_app revApp_tr)
open Found.Pnp24 (cmp pushAll_eq len_appI len_mapI len_emit)
open Found.Pnp25 (encList encList_app)
open Found.Pnp27 (clear copyF clear_run copy_run)
open Found.Pnp28 (seqI frag_seq)
open Found.Pnp29 (len_seq rnd rndF)
open Found.Pnp30 (tloop tloop_run)
open Found.Pnp31 (bloop bbody bloop_run fb)
open Found.Pnp32 (inLoop inLoop_run inpOf iter2 fp)
open Found.Pnp33 (accOps acc_run fixed_run cloop cbody cloop_run fcF fcRows pinCl_app allPins_enc)
open Found.Pnp34 (dropI drop_run iter_inv iter_empty tIter_regs tIter_keep full_enc)

/-! ## Lengths and small runs -/

theorem len_tloop (k : Nat) (delta : List Bool -> Nat -> Bool) : (tloop k delta).length = (rnd k delta).length + 2 := by
  show (appI (appI [_] (mapI (shift 1) (rnd k delta))) [_]).length = _
  rw [len_appI, len_appI, len_mapI]
  show 1 + (rnd k delta).length + 1 = (rnd k delta).length + 2
  rw [Nat.add_comm 1 (rnd k delta).length]

theorem len_bloop (k : Nat) : (bloop k).length = (bbody k).length + 2 := by
  show (appI (appI [_] (mapI (shift 1) (bbody k))) [_]).length = _
  rw [len_appI, len_appI, len_mapI]
  show 1 + (bbody k).length + 1 = (bbody k).length + 2
  rw [Nat.add_comm 1 (bbody k).length]

theorem len_cloop (m : Nat) : (cloop m).length = (cbody m).length + 2 := by
  show (appI (appI [_] (mapI (shift 1) (cbody m))) [_]).length = _
  rw [len_appI, len_appI, len_mapI]
  show 1 + (cbody m).length + 1 = (cbody m).length + 2
  rw [Nat.add_comm 1 (cbody m).length]

theorem len_drop (r : Nat) : forall d, (dropI r d).length = d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show (seqI [Ins.pop r 1 1 1] (dropI r d)).length = d + 1
    rw [len_seq, ih]
    exact Nat.add_comm 1 d

theorem runs_len (prog : List Ins) (n o : Nat) (x y : Nat -> List Bool) (a b : Nat) (e : a = b)
    (h : Runs prog n o x (o + a) y) : Runs prog n o x (o + b) y :=
  Eq.subst (motive := fun z => Runs prog n o x (o + z) y) e h

theorem seq_runs (prog : List Ins) (o : Nat) (p q : List Ins) (n1 n2 : Nat) (x y z : Nat -> List Bool)
    (h1 : Runs prog n1 o x (o + p.length) y) (h2 : Runs prog n2 (o + p.length) y (o + p.length + q.length) z) :
    Runs prog (n1 + n2) o x (o + (seqI p q).length) z := by
  have r := runs_seq prog _ _ _ _ _ x y z h1 h2
  rw [len_seq, <- Nat.add_assoc]
  exact r

theorem push_run (prog : List Ins) (o r : Nat) (b : Bool) (hf : Frag prog o [.push r b]) (x : Nat -> List Bool) :
    Runs prog 1 o x (o + [Ins.push r b].length) (upd x r (b :: x r)) := by
  have i0 : nthI prog o = some (.push r b) := hf 0 _ rfl
  show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = _ /\
    forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = _
  rw [i0]
  exact And.intro rfl (fun _ => rfl)

theorem ne16 (i a : Nat) (hi : 16 <= i) (ha : a + 1 <= 16) : Nat.beq i a = false :=
  Found.Pnp2.beq_false_of_ne i a (fun e => Nat.lt_irrefl a (Nat.lt_of_lt_of_le ha (Eq.subst (motive := fun z => 16 <= z) e hi)))

/-! ## The writer -/

/-- The fixed bits of the layout pins of cells 0 .. pos0. -/
def hw (m pos0 : Nat) (q0 : List Bool) : List Bool := encList (pinCl (allPins pos0 q0 m (pos0 + 1)))

def writer (k : Nat) (delta : List Bool -> Nat -> Bool) (m pos0 : Nat) (q0 : List Bool) (s : Nat) : List Ins :=
  seqI (tloop k delta) (seqI (copyF 3 1 15) (seqI (copyF 4 1 12) (seqI (clear 3) (seqI (bloop k)
  (seqI (cmp 1 0 (accOps 15)) (seqI (cmp 1 0 [.emit (hw m pos0 q0)]) (seqI (emit 14 (tr (pos0 + 1)))
  (seqI (copyF 10 1 12) (seqI (dropI 12 pos0) (seqI (cloop m) (seqI (clear 14) (seqI (emit 14 (tr s))
  (seqI inLoop [.push 0 false])))))))))))))

/-- The step bound of the writer (L is the input length). -/
def WB (k : Nat) (delta : List Bool -> Nat -> Bool) (m pos0 : Nat) (q0 : List Bool) (s r T L : Nat) : Nat :=
  (T * (Found.Pnp40.RB k delta (pos0 + r) T (pos0 + r + 2) + 2) + 1) +
  ((4 * T + 1 + (3 * T + 1)) +
  ((4 * (T + 1) + 1 + (3 * (T + 1) + 1)) +
  ((2 * T + 1) +
  (((T + 1) * (Found.Pnp41.Bb k (pos0 + r + 1) T + 2) + 1) +
  ((Found.Pnp38.esum (accOps 15) + (accOps 15).length * Found.Pnp39.KK T) +
  (((hw m pos0 q0).length + 0) +
  ((pos0 + 1) +
  ((4 * (pos0 + r) + 1 + (3 * (pos0 + r) + 1)) +
  (pos0 +
  ((r * (Found.Pnp41.Bc m (pos0 + 1) r + 2) + 1) +
  ((2 * (pos0 + 1 + r) + 1) +
  (s +
  ((L * (Found.Pnp41.Bp s L + 2) + 1) + 1)))))))))))))

theorem writer_run (prog : List Ins) (o k : Nat) (delta : List Bool -> Nat -> Bool) (m pos0 : Nat) (q0 : List Bool)
    (s r T : Nat) (l : List Bool) (hf : Frag prog o (writer k delta m pos0 q0 s)) (x : Nat -> List Bool)
    (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = tr 1)
    (h5 : x 5 = []) (h6 : x 6 = []) (h7 : x 7 = [])
    (h9 : x 9 = tr (pos0 + r + 1)) (h10 : x 10 = tr (pos0 + r)) (h11 : x 11 = tr T) (h12 : x 12 = [])
    (h13 : x 13 = l) (h14 : x 14 = []) (h15 : x 15 = []) :
    Exists fun N => Exists fun y => Runs prog N o x (o + (writer k delta m pos0 q0 s).length) y /\
      y 0 = revApp (encCNF (full delta k (pos0 + r + 1) T (allPins pos0 q0 m (pos0 + r + 1) ++ inPins (inpOf s l)))) [] /\
      (forall i, 16 <= i -> y i = x i) /\ N <= WB k delta m pos0 q0 s r T l.length := by
  -- the pieces of the code
  have g0 := frag_seq prog o _ _ hf
  have g1 := frag_seq prog _ _ _ g0.2
  have g2 := frag_seq prog _ _ _ g1.2
  have g3 := frag_seq prog _ _ _ g2.2
  have g4 := frag_seq prog _ _ _ g3.2
  have g5 := frag_seq prog _ _ _ g4.2
  have g6 := frag_seq prog _ _ _ g5.2
  have g7 := frag_seq prog _ _ _ g6.2
  have g8 := frag_seq prog _ _ _ g7.2
  have g9 := frag_seq prog _ _ _ g8.2
  have g10 := frag_seq prog _ _ _ g9.2
  have g11 := frag_seq prog _ _ _ g10.2
  have g12 := frag_seq prog _ _ _ g11.2
  have g13 := frag_seq prog _ _ _ g12.2
  -- 1. the time loop
  have T1 := tloop_run prog o k delta (pos0 + r) T g0.1 x h1 h2 h3 h4 h9 h10 h11
  let x1 := iter 11 (rndF k delta (pos0 + r)) (tr T) x
  have R1 := runs_len prog _ _ _ _ _ _ (len_tloop k delta).symm T1.1
  have t1 := tIter_regs k delta (pos0 + r) T 0 x h1 h2 h3 h4
  have k1 : forall i, 12 <= i -> x1 i = x i := fun i hi => tIter_keep k delta (pos0 + r) i hi (tr T) x
  have Q1 := iter_inv 11 (rndF k delta (pos0 + r)) (fun y => y 9 = tr (pos0 + r + 1) /\ y 10 = tr (pos0 + r))
    (fun y l' hy => And.intro ((Found.Pnp29.rndF_keep k delta (pos0 + r) (upd y 11 l') 9 (Nat.le_refl 9)).trans hy.1)
      ((Found.Pnp29.rndF_keep k delta (pos0 + r) (upd y 11 l') 10 (Nat.le_succ 9)).trans hy.2)) (tr T) x (And.intro h9 h10)
  have e1_3 : x1 3 = tr T := t1.2.1.trans (congrArg tr (Nat.zero_add T))
  have e1_4 : x1 4 = tr (T + 1) := t1.2.2.trans (congrArg (fun z => tr (z + 1)) (Nat.zero_add T))
  -- 2. COPY 3 -> 15
  let x2 := upd x1 15 (tr T ++ x1 15)
  have R2 := runs_len prog _ _ _ _ 9 (copyF 3 1 15).length rfl (copy_run prog _ 3 1 15 g1.1 rfl rfl rfl T x1 e1_3 t1.1)
  -- 3. COPY 4 -> 12
  let x3 := upd x2 12 (tr (T + 1) ++ x2 12)
  have R3 := runs_len prog _ _ _ _ 9 (copyF 4 1 12).length rfl (copy_run prog _ 4 1 12 g2.1 rfl rfl rfl (T + 1) x2 e1_4 t1.1)
  -- 4. CLEAR 3
  let x4 := upd x3 3 []
  have R4 := runs_len prog _ _ _ _ 2 (clear 3).length rfl (clear_run prog _ 3 g3.1 (x3 3) x3 rfl)
  -- 5. the boundary loop
  have e4_12 : x4 12 = tr (T + 1) := by
    show tr (T + 1) ++ x1 12 = tr (T + 1)
    rw [k1 12 (Nat.le_refl 12), h12, app_nil'']
  have B5 := bloop_run prog _ k (pos0 + r + 1) T g4.1 x4 t1.1 rfl Q1.1 e4_12
  let x5 := iter 12 (fb k) (tr (T + 1)) x4
  have R5 := runs_len prog _ _ _ _ _ _ (len_bloop k).symm B5.1
  have e5_1 : x5 1 = [] := iter_inv 12 (fb k) (fun y => y 1 = []) (fun _ _ hy => hy) (tr (T + 1)) x4 t1.1
  have e5_12 : x5 12 = [] := iter_empty 12 (fb k) (fun y => Found.Pnp31.fb_keep k y 12 rfl rfl) (tr (T + 1)) x4 e4_12
  have k5 : forall i, Nat.beq i 0 = false -> Nat.beq i 3 = false -> Nat.beq i 12 = false -> x5 i = x4 i :=
    fun i a b c => Found.Pnp31.iter_keep k i a b c (tr (T + 1)) x4
  have e5_15 : x5 15 = tr T := by
    rw [k5 15 rfl rfl rfl]
    show tr T ++ x1 15 = tr T
    rw [k1 15 (Nat.le_of_ble_eq_true rfl), h15, app_nil'']
  -- 6. the accept block
  let x6 := upd x5 0 (revApp (encList [accCl T]) (x5 0))
  have R6 := acc_run prog _ 15 T g5.1 rfl rfl x5 e5_1 e5_15
  -- 7. the fixed layout pins
  let x7 := upd x6 0 (revApp (hw m pos0 q0) (x6 0))
  have R7 := fixed_run prog _ (hw m pos0 q0) g6.1 x6 e5_1
  -- 8. EMIT pos0 + 1 ones on 14
  let x8 := pushAll x7 14 (tr (pos0 + 1))
  have R8 := runs_len prog _ _ _ _ _ _ (len_emit 14 (tr (pos0 + 1))).symm (frag_emit_run prog 14 (tr (pos0 + 1)) _ x7 g7.1)
  have p8 : forall i, x8 i = upd x7 14 (revApp (tr (pos0 + 1)) (x7 14)) i := fun i => pushAll_eq 14 (tr (pos0 + 1)) x7 i
  have e8_1 : x8 1 = [] := (p8 1).trans e5_1
  have e8_10 : x8 10 = tr (pos0 + r) := by
    rw [p8 10]
    show x5 10 = _
    rw [k5 10 rfl rfl rfl]
    exact Q1.2
  have e8_12 : x8 12 = [] := (p8 12).trans e5_12
  have e8_14 : x8 14 = tr (pos0 + 1) := by
    rw [p8 14, upd_same]
    show revApp (tr (pos0 + 1)) (x5 14) = _
    rw [k5 14 rfl rfl rfl]
    show revApp (tr (pos0 + 1)) (x1 14) = _
    rw [k1 14 (Nat.le_of_ble_eq_true rfl), h14, revApp_tr, app_nil'']
  -- 9. COPY 10 -> 12
  let x9 := upd x8 12 (tr (pos0 + r) ++ x8 12)
  have R9 := runs_len prog _ _ _ _ 9 (copyF 10 1 12).length rfl (copy_run prog _ 10 1 12 g8.1 rfl rfl rfl (pos0 + r) x8 e8_10 e8_1)
  -- 10. DROP 12 pos0
  have e9_12 : x9 12 = tr (r + pos0) := by
    show tr (pos0 + r) ++ x8 12 = _
    rw [e8_12, app_nil'', Nat.add_comm pos0 r]
  let x10 := upd x9 12 (tr r)
  have R10 := runs_len prog _ _ _ _ _ _ (len_drop 12 pos0).symm (drop_run prog 12 pos0 _ r x9 g9.1 e9_12)
  -- 11. the layout pin loop
  have C11 := cloop_run prog _ m (pos0 + 1) r g10.1 x10 e8_1 e8_14 (upd_same x9 12 (tr r))
  let x11 := iter 12 (fcF m) (tr r) x10
  have R11 := runs_len prog _ _ _ _ _ _ (len_cloop m).symm C11.1
  have e11_1 : x11 1 = [] := iter_inv 12 (fcF m) (fun y => y 1 = []) (fun _ _ hy => hy) (tr r) x10 e8_1
  have k11 : forall i, Nat.beq i 0 = false -> Nat.beq i 12 = false -> Nat.beq i 14 = false -> x11 i = x10 i :=
    fun i a b c => Found.Pnp33.cIter_keep m i a b c (tr r) x10
  -- 12. CLEAR 14
  let x12 := upd x11 14 []
  have R12 := runs_len prog _ _ _ _ 2 (clear 14).length rfl (clear_run prog _ 14 g11.1 (x11 14) x11 rfl)
  -- 13. EMIT s ones on 14
  let x13 := pushAll x12 14 (tr s)
  have R13 := runs_len prog _ _ _ _ _ _ (len_emit 14 (tr s)).symm (frag_emit_run prog 14 (tr s) _ x12 g12.1)
  have p13 : forall i, x13 i = upd x12 14 (revApp (tr s) (x12 14)) i := fun i => pushAll_eq 14 (tr s) x12 i
  have e13_1 : x13 1 = [] := (p13 1).trans e11_1
  have e13_14 : x13 14 = tr s := by
    rw [p13 14, upd_same]
    show revApp (tr s) [] = tr s
    rw [revApp_tr, app_nil'']
  have e13_13 : x13 13 = l := by
    rw [p13 13]
    show x11 13 = l
    rw [k11 13 rfl rfl rfl]
    show x8 13 = l
    rw [p8 13]
    show x5 13 = l
    rw [k5 13 rfl rfl rfl]
    show x1 13 = l
    rw [k1 13 (Nat.le_of_ble_eq_true rfl), h13]
  -- 14. the input loop
  have I14 := inLoop_run prog _ s g13.1 l x13 e13_1 e13_13 e13_14
  let x14 := iter2 13 fp l x13
  -- 15. push 0
  let x15 := upd x14 0 (false :: x14 0)
  have R15 := push_run prog _ 0 false g13.2 x14
  -- the whole run
  have RUN := seq_runs prog _ _ _ _ _ _ _ _ R1 (seq_runs prog _ _ _ _ _ _ _ _ R2 (seq_runs prog _ _ _ _ _ _ _ _ R3
    (seq_runs prog _ _ _ _ _ _ _ _ R4 (seq_runs prog _ _ _ _ _ _ _ _ R5 (seq_runs prog _ _ _ _ _ _ _ _ R6
    (seq_runs prog _ _ _ _ _ _ _ _ R7 (seq_runs prog _ _ _ _ _ _ _ _ R8 (seq_runs prog _ _ _ _ _ _ _ _ R9
    (seq_runs prog _ _ _ _ _ _ _ _ R10 (seq_runs prog _ _ _ _ _ _ _ _ R11 (seq_runs prog _ _ _ _ _ _ _ _ R12
    (seq_runs prog _ _ _ _ _ _ _ _ R13 (seq_runs prog _ _ _ _ _ _ _ _ (runs_len prog _ _ _ _ 37 inLoop.length rfl I14.1) R15)))))))))))))
  -- register 0
  have z13 : x13 0 = revApp (encList (pinCl (fcRows m (pos0 + 1) r)))
      (revApp (hw m pos0 q0) (revApp (encList [accCl T]) (revApp (encList (bounds k (pos0 + r + 1) T))
        (revApp (encList (windows delta k (pos0 + r + 1) T)) [])))) := by
    rw [p13 0]
    show iter 12 (fcF m) (tr r) x10 0 = _
    rw [C11.2]
    show revApp _ (x8 0) = _
    rw [p8 0]
    show revApp _ (revApp (hw m pos0 q0) (revApp (encList [accCl T]) (iter 12 (fb k) (tr (T + 1)) x4 0))) = _
    rw [B5.2]
    show revApp _ (revApp _ (revApp _ (revApp _ (iter 11 (rndF k delta (pos0 + r)) (tr T) x 0)))) = _
    rw [T1.2, h0]
  have ea : encList (pinCl (allPins pos0 q0 m (pos0 + r + 1))) =
      hw m pos0 q0 ++ encList (pinCl (fcRows m (pos0 + 1) r)) := by
    rw [Nat.add_right_comm pos0 r 1, allPins_enc]
    rfl
  have Z : x15 0 = revApp (encCNF (full delta k (pos0 + r + 1) T (allPins pos0 q0 m (pos0 + r + 1) ++ inPins (inpOf s l)))) [] := by
    show revApp [false] (iter2 13 fp l x13 0) = _
    rw [I14.2, z13, full_enc, pinCl_app, encList_app, ea]
    repeat rw [revApp_app]
  -- registers from 16 on
  have K : forall i, 16 <= i -> x15 i = x i := by
    intro i hi
    have n0 := ne16 i 0 hi (Nat.le_of_ble_eq_true rfl)
    have n3 := ne16 i 3 hi (Nat.le_of_ble_eq_true rfl)
    have n12 := ne16 i 12 hi (Nat.le_of_ble_eq_true rfl)
    have n13 := ne16 i 13 hi (Nat.le_of_ble_eq_true rfl)
    have n14 := ne16 i 14 hi (Nat.le_of_ble_eq_true rfl)
    have n15 := ne16 i 15 hi (Nat.le_refl 16)
    have a14 : x14 i = x13 i := Found.Pnp32.pIter_keep i n0 n13 n14 l x13
    have a13 : x13 i = x11 i := (p13 i).trans ((upd_other x12 14 i _ n14).trans (upd_other x11 14 i _ n14))
    have a11 : x11 i = x8 i := (k11 i n0 n12 n14).trans ((upd_other x9 12 i _ n12).trans (upd_other x8 12 i _ n12))
    have a8 : x8 i = x5 i := (p8 i).trans ((upd_other x7 14 i _ n14).trans ((upd_other x6 0 i _ n0).trans (upd_other x5 0 i _ n0)))
    have a5 : x5 i = x1 i := (k5 i n0 n3 n12).trans ((upd_other x3 3 i _ n3).trans ((upd_other x2 12 i _ n12).trans (upd_other x1 15 i _ n15)))
    have a1 : x1 i = x i := k1 i (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hi)
    exact (upd_other x14 0 i _ n0).trans (a14.trans (a13.trans (a11.trans (a8.trans (a5.trans a1)))))
  -- the step bound
  have b1 := Found.Pnp40.tloop_steps_le k delta (pos0 + r) T x
    (And.intro h1 (And.intro h2 (And.intro (Exists.intro 0 (And.intro h3 (And.intro h4
      (Nat.le_of_eq ((congrArg (fun z => 0 + z.length) h11).trans ((congrArg (fun z => 0 + z) (tr_len T)).trans (Nat.zero_add T)))))))
      (And.intro (Nat.le_trans (Nat.le_of_eq (congrArg List.length h5)) (Nat.zero_le _)) (And.intro (Nat.le_trans (Nat.le_of_eq (congrArg List.length h6)) (Nat.zero_le _)) (Nat.le_trans (Nat.le_of_eq (congrArg List.length h7)) (Nat.zero_le _))))))) h11
  have b4 : 2 * (x3 3).length + 1 <= 2 * T + 1 := Nat.le_of_eq (by
    show 2 * (x1 3).length + 1 = 2 * T + 1
    rw [e1_3, tr_len])
  have b5 := Found.Pnp41.bloop_steps_le k (pos0 + r + 1) T x4
    (And.intro (Nat.le_of_eq (by show ([] : List Bool).length + (x4 12).length = T + 1; rw [e4_12, tr_len]; exact Nat.zero_add _)) Q1.1) e4_12
  have b6 := Found.Pnp38.cost_le (Found.Pnp26.cntOf x5) T (accOps 15)
    (And.intro (Nat.le_of_eq ((congrArg List.length e5_15).trans (tr_len T))) True.intro)
  have b11 := Found.Pnp41.cloop_steps_le m (pos0 + 1) r x10
    (Nat.le_of_eq (by show (x8 14).length + (tr r).length = pos0 + 1 + r; rw [e8_14, tr_len, tr_len])) (upd_same x9 12 (tr r))
  have b12 : 2 * (x11 14).length + 1 <= 2 * (pos0 + 1 + r) + 1 := Nat.le_of_eq (by
    show 2 * (iter 12 (fcF m) (tr r) x10 14).length + 1 = _
    rw [Found.Pnp41.cIter_14 m r (pos0 + 1) x10 e8_14, tr_len])
  have b14 := Found.Pnp41.inLoop_steps_le s l x13 (Nat.le_of_eq (by rw [e13_14, e13_13, tr_len])) e13_13
  have BND := Nat.add_le_add b1 (Nat.add_le_add (Nat.le_refl (4 * T + 1 + (3 * T + 1)))
    (Nat.add_le_add (Nat.le_refl (4 * (T + 1) + 1 + (3 * (T + 1) + 1))) (Nat.add_le_add b4 (Nat.add_le_add b5
    (Nat.add_le_add b6 (Nat.add_le_add (Nat.le_refl ((hw m pos0 q0).length + 0))
    (Nat.add_le_add (Nat.le_of_eq (tr_len (pos0 + 1))) (Nat.add_le_add (Nat.le_refl (4 * (pos0 + r) + 1 + (3 * (pos0 + r) + 1)))
    (Nat.add_le_add (Nat.le_refl pos0) (Nat.add_le_add b11 (Nat.add_le_add b12 (Nat.add_le_add (Nat.le_of_eq (tr_len s))
    (Nat.add_le_add b14 (Nat.le_refl 1))))))))))))))
  exact Exists.intro _ (Exists.intro x15 (And.intro RUN (And.intro Z (And.intro K BND))))

end Found.Pnp35

#print axioms Found.Pnp35.len_tloop
#print axioms Found.Pnp35.len_bloop
#print axioms Found.Pnp35.len_cloop
#print axioms Found.Pnp35.len_drop
#print axioms Found.Pnp35.runs_len
#print axioms Found.Pnp35.seq_runs
#print axioms Found.Pnp35.push_run
#print axioms Found.Pnp35.ne16
#print axioms Found.Pnp35.writer_run
