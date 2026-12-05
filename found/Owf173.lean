/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 173. found/Owf173 -- the q token, second half: the call, its first bit, the
  xor with the token bit and the double removal (T332L, the Goldreich--Levin law, 6).

  From the state of Owf172 (qst, with 13 = c :: T, N = 1^m, 27 = the predictor input Y) the
  clocked call of Owf170 (counter 3, relocation 14, through 6 into 12) runs I on Y; the code
  qT then pops the first bit of the output into 10 (false when the output is empty), clears 12,
  pops 10 and c, and removes two marks from the counter 7 exactly when xb bit c holds.
    * pbit, tlB: first bit and rest of a list; pbit_opt: pbit of the output is Owf27.predBit;
    * bit_run, tl_run, xr_run: the three parts of qT;
    * tail_run: qT as a whole;
    * q2_run: the second half, ending in the decoder state Owf171.gst with the new counter.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf172

namespace Found.Owf173

open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp36 (upd_self runs_post)
open Found.Pnp56 (beq_lt beq_gt beq_add_r)
open Found.Pnp59 (inpR)
open Found.Pnp67 (relocP)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons bsel)
open Found.Owf4 (resRM)
open Found.Owf7 (xb)
open Found.Owf126 (onesC)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf162 (blkF)
open Found.Owf163 (allNe an_cons)
open Found.Owf168 (tl2)
open Found.Owf169 (clrA rng pop_clear)
open Found.Owf170 (optL e1 callB call_out)
open Found.Owf171 (gst gst_val pt_of)
open Found.Owf172 (qst)

def pbit : List Bool -> Bool
  | [] => false
  | b :: _ => b

def tlB : List Bool -> List Bool
  | [] => []
  | _ :: l => l

theorem pbit_opt (o : Option (List Bool)) : pbit (optL o) = Found.Owf27.predBit o := by
  cases o with
  | none => rfl
  | some z =>
    cases z with
    | nil => rfl
    | cons b l => rfl

theorem tlB_len : forall u : List Bool, (tlB u).length <= u.length
  | [] => Nat.le_refl 0
  | _ :: l => Nat.le_succ l.length

theorem tr_ones : forall m : Nat, tr m = onesC m
  | 0 => rfl
  | m + 1 => congrArg (true :: ·) (tr_ones m)

theorem upd_upd (x : Nat -> List Bool) (r : Nat) (a b : List Bool) : forall i, upd (upd x r a) r b i = upd x r b i := by
  intro i
  show selR (Nat.beq i r) b (selR (Nat.beq i r) a (x i)) = selR (Nat.beq i r) b (x i)
  cases Nat.beq i r with
  | true => rfl
  | false => rfl

theorem bsel_same (b : Bool) (w : Nat) : bsel b w w = w := by
  cases b with
  | true => rfl
  | false => rfl

/-! ## The code after the call -/

def qT (X L0 : Nat) : List Ins :=
  [.pop 12 (X + 1) (X + 3) (X + 5), .push 10 false, .jmp (X + 7), .push 10 false, .jmp (X + 7),
    .push 10 true, .jmp (X + 7),
    .pop 12 (X + 8) (X + 7) (X + 7),
    .pop 10 L0 (X + 9) (X + 10),
    .pop 13 L0 L0 (X + 11),
    .pop 13 L0 (X + 11) L0,
    .pop 7 L0 (X + 12) (X + 12),
    .pop 7 L0 L0 L0]

theorem bit_run (prog : List Ins) (X L0 : Nat) (hs : Sub prog X (qT X L0)) (u : List Bool) (x : Nat -> List Bool)
    (h12 : x 12 = u) (h10 : x 10 = []) :
    Runs prog 3 X x (X + 7) (upd (upd x 12 (tlB u)) 10 [pbit u]) := by
  have i0 : nthI prog X = some (.pop 12 (X + 1) (X + 3) (X + 5)) := hs 0 _ rfl
  cases u with
  | nil =>
    have s0 := run1_pop_nil prog X 12 _ _ _ i0 x h12
    have s1 := run1_push prog (X + 1) 10 false (hs 1 _ rfl) x
    have s2 := run1_jmp prog (X + 2) (X + 7) (hs 2 _ rfl) (upd x 10 (false :: x 10))
    refine runs_post prog _ _ _ _ _ _ (runs_seq prog 2 1 X (X + 2) (X + 7) x _ _ (runs_seq prog 1 1 X (X + 1) (X + 2) x x _ s0 s1) s2) ?_
    intro i
    rw [h10]
    show selR (Nat.beq i 10) [false] (x i) = selR (Nat.beq i 10) [false] (upd x 12 [] i)
    rw [upd_self x 12 [] h12 i]
  | cons b l =>
    have s0 := run1_pop_cons prog X 12 _ _ _ i0 x b l h12
    cases b with
    | false =>
      have s1 := run1_push prog (X + 3) 10 false (hs 3 _ rfl) (upd x 12 l)
      have s2 := run1_jmp prog (X + 4) (X + 7) (hs 4 _ rfl) (upd (upd x 12 l) 10 (false :: upd x 12 l 10))
      refine runs_post prog _ _ _ _ _ _ (runs_seq prog 2 1 X (X + 4) (X + 7) x _ _
        (runs_seq prog 1 1 X (X + 3) (X + 4) x _ _ s0 s1) s2) ?_
      intro i
      rw [upd_other x 12 10 l rfl, h10]
      rfl
    | true =>
      have s1 := run1_push prog (X + 5) 10 true (hs 5 _ rfl) (upd x 12 l)
      have s2 := run1_jmp prog (X + 6) (X + 7) (hs 6 _ rfl) (upd (upd x 12 l) 10 (true :: upd x 12 l 10))
      refine runs_post prog _ _ _ _ _ _ (runs_seq prog 2 1 X (X + 6) (X + 7) x _ _
        (runs_seq prog 1 1 X (X + 5) (X + 6) x _ _ s0 s1) s2) ?_
      intro i
      rw [upd_other x 12 10 l rfl, h10]
      rfl

theorem tl_run (prog : List Ins) (X L0 : Nat) (hs : Sub prog X (qT X L0)) (k : List Bool) (x : Nat -> List Bool)
    (h7 : x 7 = k) : Exists fun K => K <= 2 /\ Runs prog K (X + 11) x L0 (upd x 7 (tl2 k)) := by
  have i0 : nthI prog (X + 11) = some (.pop 7 L0 (X + 12) (X + 12)) := hs 11 _ rfl
  have i1 : nthI prog (X + 12) = some (.pop 7 L0 L0 L0) := hs 12 _ rfl
  cases k with
  | nil =>
    exact Exists.intro 1 (And.intro (Nat.le_succ 1) (runs_post prog _ _ _ _ _ _
      (run1_pop_nil prog (X + 11) 7 _ _ _ i0 x h7) (fun i => (upd_self x 7 [] h7 i).symm)))
  | cons b l =>
    have s0 := run1_pop_cons prog (X + 11) 7 _ _ _ i0 x b l h7
    rw [bsel_same] at s0
    cases l with
    | nil =>
      have s1 := run1_pop_nil prog (X + 12) 7 _ _ _ i1 (upd x 7 []) (upd_same x 7 [])
      exact Exists.intro 2 (And.intro (Nat.le_refl 2) (runs_seq prog 1 1 _ _ _ x _ _ s0 s1))
    | cons b' l' =>
      have s1 := run1_pop_cons prog (X + 12) 7 _ _ _ i1 (upd x 7 (b' :: l')) b' l' (upd_same x 7 _)
      rw [bsel_same] at s1
      exact Exists.intro 2 (And.intro (Nat.le_refl 2) (runs_post prog _ _ _ _ _ _
        (runs_seq prog 1 1 _ _ _ x _ _ s0 s1) (upd_upd x 7 _ _)))

theorem xr_run (prog : List Ins) (X L0 : Nat) (hs : Sub prog X (qT X L0)) (p c : Bool) (T k : List Bool)
    (x : Nat -> List Bool) (h10 : x 10 = [p]) (h13 : x 13 = c :: T) (h7 : x 7 = k) :
    Exists fun K => K <= 4 /\
      Runs prog K (X + 8) x L0 (upd (upd (upd x 10 []) 13 T) 7 (cond (xb p c) (tl2 k) k)) := by
  have i8 : nthI prog (X + 8) = some (.pop 10 L0 (X + 9) (X + 10)) := hs 8 _ rfl
  have i9 : nthI prog (X + 9) = some (.pop 13 L0 L0 (X + 11)) := hs 9 _ rfl
  have i10 : nthI prog (X + 10) = some (.pop 13 L0 (X + 11) L0) := hs 10 _ rfl
  have s0 := run1_pop_cons prog (X + 8) 10 _ _ _ i8 x p [] h10
  let x1 := upd x 10 []
  have x1_13 : x1 13 = c :: T := (upd_other x 10 13 [] rfl).trans h13
  have x2_7 : upd x1 13 T 7 = k := (upd_other x1 13 7 T rfl).trans ((upd_other x 10 7 [] rfl).trans h7)
  cases p with
  | false =>
    have s1 := run1_pop_cons prog (X + 9) 13 _ _ _ i9 x1 c T x1_13
    cases c with
    | false =>
      exact Exists.intro 2 (And.intro (Nat.le_succ_of_le (Nat.le_succ 2)) (runs_post prog _ _ _ _ _ _
        (runs_seq prog 1 1 _ _ _ x _ _ s0 s1) (fun i => (upd_self _ 7 k x2_7 i).symm)))
    | true =>
      have ⟨K, hK⟩ := tl_run prog X L0 hs k (upd x1 13 T) x2_7
      exact Exists.intro (2 + K) (And.intro (Nat.add_le_add_left hK.1 2)
        (runs_seq prog 2 K _ _ _ x _ _ (runs_seq prog 1 1 _ _ _ x _ _ s0 s1) hK.2))
  | true =>
    have s1 := run1_pop_cons prog (X + 10) 13 _ _ _ i10 x1 c T x1_13
    cases c with
    | true =>
      exact Exists.intro 2 (And.intro (Nat.le_succ_of_le (Nat.le_succ 2)) (runs_post prog _ _ _ _ _ _
        (runs_seq prog 1 1 _ _ _ x _ _ s0 s1) (fun i => (upd_self _ 7 k x2_7 i).symm)))
    | false =>
      have ⟨K, hK⟩ := tl_run prog X L0 hs k (upd x1 13 T) x2_7
      exact Exists.intro (2 + K) (And.intro (Nat.add_le_add_left hK.1 2)
        (runs_seq prog 2 K _ _ _ x _ _ (runs_seq prog 1 1 _ _ _ x _ _ s0 s1) hK.2))

def tailS (x : Nat -> List Bool) (u : List Bool) (c : Bool) (T k : List Bool) : Nat -> List Bool :=
  upd (upd (upd (upd (upd (upd x 12 (tlB u)) 10 [pbit u]) 12 []) 10 []) 13 T) 7 (cond (xb (pbit u) c) (tl2 k) k)

theorem tail_run (prog : List Ins) (X L0 : Nat) (hs : Sub prog X (qT X L0)) (u : List Bool) (c : Bool)
    (T k : List Bool) (x : Nat -> List Bool) (h12 : x 12 = u) (h10 : x 10 = []) (h13 : x 13 = c :: T)
    (h7 : x 7 = k) : Exists fun K => K <= 3 + (u.length + 1) + 4 /\ Runs prog K X x L0 (tailS x u c T k) := by
  have s0 := bit_run prog X L0 hs u x h12 h10
  let x1 := upd (upd x 12 (tlB u)) 10 [pbit u]
  have x1_12 : x1 12 = tlB u := (upd_other _ 10 12 _ rfl).trans (upd_same x 12 _)
  have s1 := pop_clear prog (X + 7) 12 (hs 7 _ rfl) (tlB u) x1 x1_12
  let x2 := upd x1 12 []
  have x2_10 : x2 10 = [pbit u] := (upd_other x1 12 10 [] rfl).trans (upd_same _ 10 _)
  have x2_13 : x2 13 = c :: T :=
    (upd_other x1 12 13 [] rfl).trans ((upd_other _ 10 13 _ rfl).trans ((upd_other x 12 13 _ rfl).trans h13))
  have x2_7 : x2 7 = k :=
    (upd_other x1 12 7 [] rfl).trans ((upd_other _ 10 7 _ rfl).trans ((upd_other x 12 7 _ rfl).trans h7))
  have ⟨K, hK⟩ := xr_run prog X L0 hs (pbit u) c T k x2 x2_10 x2_13 x2_7
  refine Exists.intro (3 + ((tlB u).length + 1) + K) (And.intro ?_
    (runs_seq prog _ K X (X + 8) L0 x x2 _ (runs_seq prog 3 _ X (X + 7) (X + 8) x x1 x2 s0 s1) hK.2))
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right (tlB_len u) 1) 3) hK.1

/-! ## The second half -/

theorem gst_hi (T N D F cnt cb : List Bool) (j : Nat) (h : 14 <= j) : gst T N D F cnt cb j = [] := by
  have b13 : Nat.beq j 13 = false := beq_gt j 13 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 13) h)
  have b2 : Nat.beq j 2 = false := beq_gt j 2 (Nat.lt_of_lt_of_le (Nat.le_add_left 3 11) h)
  have b4 : Nat.beq j 4 = false := beq_gt j 4 (Nat.lt_of_lt_of_le (Nat.le_add_left 5 9) h)
  have b5 : Nat.beq j 5 = false := beq_gt j 5 (Nat.lt_of_lt_of_le (Nat.le_add_left 6 8) h)
  have b7 : Nat.beq j 7 = false := beq_gt j 7 (Nat.lt_of_lt_of_le (Nat.le_add_left 8 6) h)
  have b8 : Nat.beq j 8 = false := beq_gt j 8 (Nat.lt_of_lt_of_le (Nat.le_add_left 9 5) h)
  rw [gst_val, b13, b2, b4, b5, b7, b8]
  rfl

def q2B (Yl m K : Nat) : Nat := callB Yl m K + (3 + (m + 1) + 4)

theorem q2_run (prog : List Ins) (o L0 : Nat) (I : List Ins)
    (hb : Sub prog o (blkF o 3 (relocP 14 I).length (e1 o 14 I + 10) 0 (relocP 14 I)))
    (hm1 : Frag prog (e1 o 14 I) (move (16 + 14) 6))
    (hm2 : Frag prog (e1 o 14 I + 5) (move 6 12))
    (hc : Sub prog (e1 o 14 I + 10) (clrA (e1 o 14 I + 10) (3 :: rng 14 (maxR I + 17))))
    (hq : Sub prog (e1 o 14 I + 10 + (maxR I + 17 + 1)) (qT (e1 o 14 I + 10 + (maxR I + 17 + 1)) L0))
    (m : Nat) (c : Bool) (T D F cnt cb Y : List Bool) (x : Nat -> List Bool)
    (hx : forall i, x i = qst (c :: T) (tr m) D F cnt cb Y i) :
    Exists fun K => Exists fun y => K <= q2B Y.length m (maxR I + 17) /\ Runs prog K o x L0 y /\
      forall i, y i = gst T (tr m) D F (cond (xb (Found.Owf27.predBit (resRM I m Y)) c) (tl2 cnt) cnt) cb i := by
  have hR : forall i, x (i + 14) = inpR Y i := by
    intro i
    rw [hx]
    show selR (Nat.beq (i + 14) (13 + 14)) Y (selR (Nat.beq (i + 14) 3) (revApp (tr m) [])
      (gst (c :: T) (tr m) D F cnt cb (i + 14))) = selR (Nat.beq i 13) Y []
    rw [beq_add_r, beq_gt (i + 14) 3 (Nat.lt_of_lt_of_le (Nat.le_add_left 4 10) (Nat.le_add_left 14 i)),
      gst_hi _ _ _ _ _ _ (i + 14) (Nat.le_add_left 14 i)]
    rfl
  have hC : x 3 = onesC m := (hx 3).trans ((Found.Owf137.revApp_tr m).trans (tr_ones m))
  have ⟨N1, R1, h1⟩ := call_out prog o 3 14 6 12 I (Nat.le_add_left 4 10) (Nat.le_add_left 7 7) (Nat.le_add_left 13 1)
    rfl rfl rfl hb hm1 hm2 hc m Y x hR hC (hx 6) (hx 12)
  have k1 : forall i, i < 14 -> Nat.beq i 3 = false -> Nat.beq i 12 = false -> R1 i = x i := h1.2.2.2.2.2
  have ⟨K2, hK2⟩ := tail_run prog _ L0 hq (optL (resRM I m Y)) c T cnt R1 h1.2.2.1
    ((k1 10 (Nat.le_add_left 11 3) rfl rfl).trans (hx 10)) ((k1 13 (Nat.le_add_left 14 0) rfl rfl).trans (hx 13))
    ((k1 7 (Nat.le_add_left 8 6) rfl rfl).trans (hx 7))
  refine Exists.intro (N1 + K2) (Exists.intro _ (And.intro ?_ (And.intro (runs_seq prog N1 K2 _ _ _ x R1 _ h1.2.1 hK2.2) ?_)))
  · refine Nat.add_le_add h1.1 (Nat.le_trans hK2.1 ?_)
    have hl : (optL (resRM I m Y)).length <= m := by
      cases e : resRM I m Y with
      | none => exact Nat.zero_le m
      | some z => exact Found.Owf124.res_len I m Y z e
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hl 1) 3) 4
  · rw [← pbit_opt]
    refine pt_of _ _ [7, 13, 10, 12, 3] ?_ ?_
    · refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ True.intro))))
      show R1 3 = []
      exact h1.2.2.2.2.1
    · intro i hi
      have c1 := an_cons i 7 _ hi
      have c2 := an_cons i 13 _ c1.2
      have c3 := an_cons i 10 _ c2.2
      have c4 := an_cons i 12 _ c3.2
      have c5 := an_cons i 3 _ c4.2
      show selR (Nat.beq i 7) _ (selR (Nat.beq i 13) _ (selR (Nat.beq i 10) _ (selR (Nat.beq i 12) _
        (selR (Nat.beq i 10) _ (selR (Nat.beq i 12) _ (R1 i)))))) = _
      rw [c1.1, c2.1, c3.1, c4.1]
      show R1 i = _
      cases Nat.lt_or_ge i 14 with
      | inl hlt =>
        rw [k1 i hlt c5.1 c4.1, hx i]
        show selR (Nat.beq i 27) _ (selR (Nat.beq i 3) _ _) = _
        rw [beq_lt i 27 (Nat.lt_of_lt_of_le hlt (Nat.le_add_left 14 13)), c5.1, gst_val, gst_val, c2.1, c1.1]
        rfl
      | inr hge =>
        have ⟨d, hd⟩ := Found.Owf10.exists_add 14 i hge
        rw [gst_hi _ _ _ _ _ _ i hge, ← hd, Nat.add_comm 14 d]
        exact h1.2.2.2.1 d

end Found.Owf173

#print axioms Found.Owf173.pbit_opt
#print axioms Found.Owf173.tlB_len
#print axioms Found.Owf173.tr_ones
#print axioms Found.Owf173.upd_upd
#print axioms Found.Owf173.bsel_same
#print axioms Found.Owf173.bit_run
#print axioms Found.Owf173.tl_run
#print axioms Found.Owf173.xr_run
#print axioms Found.Owf173.tail_run
#print axioms Found.Owf173.gst_hi
#print axioms Found.Owf173.q2_run
