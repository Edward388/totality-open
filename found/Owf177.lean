/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 177. found/Owf177 -- the decoder loop: the program GP interprets the token stream
  (T332L, the Goldreich--Levin law, 10).

  From the dispatcher address L0 with the decoder state gst (encT toks) (1^m) D F k cb, the
  program reaches its end H with register 16 holding interp pbM okM toks k cb, where pbM asks the
  compiled predictor IP (clock m) on the input built from F, D and the query, and okM runs the
  compiled f-program IF (clock m) on the candidate and compares with the reverse of F.
    * pbM, okM: the machine predictor and test;
    * costS: the exact step bound, following interp;
    * gst_pop2: two pops of 13 keep the decoder state;
    * loop_run: the loop.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf176

namespace Found.Owf177

open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp36 (upd_self runs_post)
open Found.Pnp70 (run1_pop_nil run1_pop_cons bsel)
open Found.Owf1 (beqL)
open Found.Owf4 (resRM)
open Found.Owf7 (xb)
open Found.Owf125 (rev_rev)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf168 (Tok interp tl2 isNil)
open Found.Owf169 (clrA)
open Found.Owf170 (optL)
open Found.Owf171 (gst gst_val hB h_run eb_run)
open Found.Owf172 (revQ qpB qp_run)
open Found.Owf173 (q2B q2_run upd_upd)
open Found.Owf174 (epB ep_run)
open Found.Owf175 (e2B e2_run)
open Found.Owf176 (encT Parts callC_parts hC qA xq eA xe hE disp)

def pbM (IP : List Ins) (m : Nat) (D F : List Bool) (w : List Bool) : Bool :=
  Found.Owf27.predBit (resRM IP m (revQ F (revQ (revApp w []) (revApp D []))))

def okM (IF : List Ins) (m : Nat) (D F : List Bool) (z : List Bool) : Bool :=
  beqL (optL (resRM IF m (revQ (revApp z []) (revApp D [])))) (revApp F [])

def costS (IP IF : List Ins) (m : Nat) (D F : List Bool) : List Tok -> List Bool -> List Bool -> Nat
  | [], _, _ => 1
  | Tok.q w c :: t, k, cb => 2 + qpB w.length D.length F.length (tr m).length +
      q2B (revQ F (revQ (revApp w []) (revApp D []))).length m (maxR IP + 17) +
      costS IP IF m D F t (cond (xb (pbM IP m D F w) c) (tl2 k) k) cb
  | Tok.h j :: t, k, cb => 2 + hB j k.length + costS IP IF m D F t (tr j) cb
  | Tok.eb :: t, k, cb => 2 + 4 + costS IP IF m D F t k (isNil k :: cb)
  | Tok.ec :: t, k, cb => 2 + epB D.length cb.length (tr m).length +
      e2B (revQ cb (revApp D [])).length m (maxR IF + 17) F.length cb.length +
      cond (okM IF m D F (revApp cb [])) 0 (costS IP IF m D F t k [])

theorem gst_pop2 (x : Nat -> List Bool) (a r T N D F k cb : List Bool) (hx : forall i, x i = gst T N D F k cb i) :
    forall i, upd (upd x 13 a) 13 r i = gst r N D F k cb i := by
  intro i
  rw [upd_upd]
  show selR (Nat.beq i 13) r (x i) = _
  rw [hx i, gst_val, gst_val]
  cases Nat.beq i 13 with
  | true => rfl
  | false => rfl

theorem two_pops (prog : List Ins) (L0 : Nat) (IP IF : List Ins) (hp : Parts prog L0 IP IF)
    (b1 b2 : Bool) (r : List Bool) (x : Nat -> List Bool) (h13 : x 13 = b1 :: b2 :: r) :
    Runs prog 2 L0 x (bsel b1 (bsel b2 (eA L0 IP) (L0 + 17)) (bsel b2 (L0 + 3) (qA L0)))
      (upd (upd x 13 (b2 :: r)) 13 r) := by
  have i0 : nthI prog L0 = some (.pop 13 (hE L0 IP IF) (L0 + 1) (L0 + 2)) := by
    have a := hp.d 0 _ rfl
    rw [Nat.add_zero] at a
    exact a
  have i1 : nthI prog (L0 + 1) = some (.pop 13 (hE L0 IP IF) (L0 + 26) (L0 + 3)) := hp.d 1 _ rfl
  have i2 : nthI prog (L0 + 2) = some (.pop 13 (hE L0 IP IF) (L0 + 17) (eA L0 IP)) := hp.d 2 _ rfl
  have s0 := run1_pop_cons prog L0 13 _ _ _ i0 x b1 (b2 :: r) h13
  cases b1 with
  | false =>
    exact runs_seq prog 1 1 _ _ _ x _ _ s0
      (run1_pop_cons prog (L0 + 1) 13 _ _ _ i1 (upd x 13 (b2 :: r)) b2 r (upd_same x 13 _))
  | true =>
    exact runs_seq prog 1 1 _ _ _ x _ _ s0
      (run1_pop_cons prog (L0 + 2) 13 _ _ _ i2 (upd x 13 (b2 :: r)) b2 r (upd_same x 13 _))

theorem loop_run (prog : List Ins) (L0 : Nat) (IP IF : List Ins) (hp : Parts prog L0 IP IF) (m : Nat) (D F : List Bool) :
    forall (toks : List Tok) (k cb : List Bool) (x : Nat -> List Bool),
      (forall i, x i = gst (encT toks) (tr m) D F k cb i) ->
      Exists fun K => Exists fun y => K <= costS IP IF m D F toks k cb /\ Runs prog K L0 x (hE L0 IP IF) y /\
        y 16 = interp (pbM IP m D F) (okM IF m D F) toks k cb := by
  intro toks
  induction toks with
  | nil =>
    intro k cb x hx
    have i0 : nthI prog L0 = some (.pop 13 (hE L0 IP IF) (L0 + 1) (L0 + 2)) := by
      have a := hp.d 0 _ rfl
      rw [Nat.add_zero] at a
      exact a
    exact Exists.intro 1 (Exists.intro x (And.intro (Nat.le_refl 1)
      (And.intro (run1_pop_nil prog L0 13 _ _ _ i0 x (hx 13)) (hx 16))))
  | cons tk t ih =>
    intro k cb x hx
    cases tk with
    | q w c =>
      have s0 := two_pops prog L0 IP IF hp false false (enc w (c :: encT t)) x (hx 13)
      have g0 := gst_pop2 x (false :: enc w (c :: encT t)) (enc w (c :: encT t)) _ (tr m) D F k cb hx
      have ⟨K1, y1, h1⟩ := qp_run prog (qA L0) hp.q1 w (c :: encT t) (tr m) D F k cb _ g0
      have cp := callC_parts prog (qA L0 + 60) IP hp.qc
      have ⟨K2, y2, h2⟩ := q2_run prog (qA L0 + 60) L0 IP cp.1 cp.2.1 cp.2.2.1 cp.2.2.2 hp.q2 m c (encT t) D F k cb _ y1 h1.2.2
      have ⟨K3, y3, h3⟩ := ih (cond (xb (Found.Owf27.predBit (resRM IP m _)) c) (tl2 k) k) cb y2 h2.2.2
      refine Exists.intro (2 + K1 + K2 + K3) (Exists.intro y3 (And.intro ?_ (And.intro
        (runs_seq prog _ K3 L0 L0 _ x y2 y3 (runs_seq prog _ K2 L0 (qA L0 + 60) L0 x y1 y2
          (runs_seq prog 2 K1 L0 (qA L0) (qA L0 + 60) x _ y1 s0 h1.2.1) h2.2.1) h3.2.1) h3.2.2)))
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h1.1 2) h2.1) h3.1
    | h j =>
      have s0 := two_pops prog L0 IP IF hp false true (enc (tr j) (encT t)) x (hx 13)
      have g0 := gst_pop2 x (true :: enc (tr j) (encT t)) (enc (tr j) (encT t)) _ (tr m) D F k cb hx
      have a0 := sub_app_l _ _ _ _ hp.h
      have r0 : Sub prog (L0 + 3 + 7) (clrA (L0 + 3 + 7) [7] ++ ((move 11 7).map (shift (L0 + 3 + 8)) ++ [.jmp L0])) :=
        sub_app_r _ _ _ _ hp.h
      have a1 := sub_app_l _ _ _ _ r0
      have r1 : Sub prog (L0 + 3 + 8) ((move 11 7).map (shift (L0 + 3 + 8)) ++ [.jmp L0]) := sub_app_r _ _ _ _ r0
      have a2 := sub_app_l _ _ _ _ r1
      have r2 : Sub prog (L0 + 3 + 13) [.jmp L0] := sub_app_r _ _ _ _ r1
      have ⟨K1, y1, h1⟩ := h_run prog (L0 + 3) L0 (sub_frag _ _ _ a0) a1 (sub_frag _ _ _ a2) (r2 0 _ rfl)
        j (encT t) (tr m) D F k cb _ g0
      have ⟨K3, y3, h3⟩ := ih (tr j) cb y1 h1.2.2
      refine Exists.intro (2 + K1 + K3) (Exists.intro y3 (And.intro ?_ (And.intro
        (runs_seq prog _ K3 L0 L0 _ x y1 y3 (runs_seq prog 2 K1 L0 (L0 + 3) L0 x _ y1 s0 h1.2.1) h3.2.1) h3.2.2)))
      exact Nat.add_le_add (Nat.add_le_add_left h1.1 2) h3.1
    | eb =>
      have s0 := two_pops prog L0 IP IF hp true false (encT t) x (hx 13)
      have g0 := gst_pop2 x (false :: encT t) (encT t) _ (tr m) D F k cb hx
      have ⟨K1, y1, h1⟩ := eb_run prog (L0 + 17) L0 hp.eb (encT t) (tr m) D F k cb _ g0
      have ⟨K3, y3, h3⟩ := ih k (isNil k :: cb) y1 h1.2.2
      refine Exists.intro (2 + K1 + K3) (Exists.intro y3 (And.intro ?_ (And.intro
        (runs_seq prog _ K3 L0 L0 _ x y1 y3 (runs_seq prog 2 K1 L0 (L0 + 17) L0 x _ y1 s0 h1.2.1) h3.2.1) h3.2.2)))
      exact Nat.add_le_add (Nat.add_le_add_left h1.1 2) h3.1
    | ec =>
      have s0 := two_pops prog L0 IP IF hp true true (encT t) x (hx 13)
      have g0 := gst_pop2 x (true :: encT t) (encT t) _ (tr m) D F k cb hx
      have ⟨K1, y1, h1⟩ := ep_run prog (eA L0 IP) hp.e1' (encT t) (tr m) D F k cb _ g0
      have cp := callC_parts prog (eA L0 IP + 42) IF hp.ec
      have ⟨K2, y2, h2⟩ := e2_run prog (eA L0 IP + 42) L0 (hE L0 IP IF) IF cp.1 cp.2.1 cp.2.2.1 cp.2.2.2 hp.e2
        m (encT t) D F k cb _ y1 h1.2.2
      have r12 := runs_seq prog 2 K1 L0 (eA L0 IP) (eA L0 IP + 42) x _ y1 s0 h1.2.1
      have ok_eq : okM IF m D F (revApp cb []) =
          beqL (optL (resRM IF m (revQ cb (revApp D [])))) (revApp F []) := by
        show beqL (optL (resRM IF m (revQ (revApp (revApp cb []) []) (revApp D [])))) (revApp F []) = _
        rw [rev_rev]
      show Exists fun K => Exists fun y => K <= 2 + epB D.length cb.length (tr m).length +
          e2B (revQ cb (revApp D [])).length m (maxR IF + 17) F.length cb.length +
          cond (okM IF m D F (revApp cb [])) 0 (costS IP IF m D F t k []) /\ Runs prog K L0 x (hE L0 IP IF) y /\
        y 16 = cond (okM IF m D F (revApp cb [])) (revApp cb []) (interp (pbM IP m D F) (okM IF m D F) t k [])
      rw [ok_eq]
      have r2 := h2.2.1
      cases hv : beqL (optL (resRM IF m (revQ cb (revApp D [])))) (revApp F []) with
      | true =>
        rw [hv] at r2
        exact Exists.intro (2 + K1 + K2) (Exists.intro y2 (And.intro
          (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left h1.1 2) h2.1) (Nat.le_add_right _ _))
          (And.intro (runs_seq prog _ K2 L0 _ _ x y1 y2 r12 r2) (h2.2.2.1 hv))))
      | false =>
        rw [hv] at r2
        have ⟨K3, y3, h3⟩ := ih k [] y2 (h2.2.2.2 hv)
        exact Exists.intro (2 + K1 + K2 + K3) (Exists.intro y3 (And.intro
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h1.1 2) h2.1) h3.1)
          (And.intro (runs_seq prog _ K3 L0 L0 _ x y2 y3 (runs_seq prog _ K2 L0 _ _ x y1 y2 r12 r2) h3.2.1) h3.2.2)))

end Found.Owf177

#print axioms Found.Owf177.gst_pop2
#print axioms Found.Owf177.two_pops
#print axioms Found.Owf177.loop_run
