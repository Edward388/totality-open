/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 175. found/Owf175 -- the ec token, second half: the call of the f-program, the
  comparison with f x and the two exits (T332L, the Goldreich--Levin law, 8).

  From the state Owf172.qst (27 = the f-program input Y, N = 1^m) the clocked call of Owf170
  runs I on Y into 12; the code eT then copies the reverse of register 5 (5 holds the reverse of
  f x) onto 9 (keeping 5), compares 12 with 9 (Pnp70 EQ into 10), clears 12 and 9 and pops the
  bit: when it is true the candidate (8 holds its reverse) is moved onto the output register 16
  and the run jumps to H; otherwise 8 is cleared and the run jumps back to L0 in the decoder
  state with an empty candidate.
    * eT; e2_run: the second half, within e2B steps.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf174

namespace Found.Owf175

open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp36 (upd_self runs_post)
open Found.Pnp38 (runs_len_le)
open Found.Pnp56 (beq_lt beq_gt beq_add_r)
open Found.Pnp59 (inpR)
open Found.Pnp67 (relocP)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons bsel eqP eqAt_of_frag eq_run)
open Found.Owf1 (beqL)
open Found.Owf4 (resRM)
open Found.Owf125 (rev_rev)
open Found.Owf126 (onesC)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (loopF loop_run loopF_other loopF_r dup_val cost_le)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf147 (len_revApp_nil)
open Found.Owf148 (mvR)
open Found.Owf162 (blkF)
open Found.Owf163 (allNe memB an_cons)
open Found.Owf169 (clrA clrC rng pop_clear clr_run)
open Found.Owf170 (optL e1 callB call_out)
open Found.Owf171 (gst gst_val pt_of)
open Found.Owf172 (qst ne2 an2)
open Found.Owf173 (tr_ones gst_hi)

def G0 : List (Nat × Bool) := [(9, false), (6, false)]
def G1 : List (Nat × Bool) := [(9, true), (6, true)]

def eT (X L0 H : Nat) : List Ins :=
  (loopP 5 G0 G1).map (shift X) ++ ((move 6 5).map (shift (X + 7)) ++ ((eqP 12 9 10).map (shift (X + 12)) ++
    (clrA (X + 19) [12, 9] ++
    [.pop 10 (X + 22) (X + 22) (X + 24), .pop 8 (X + 23) (X + 22) (X + 22), .jmp L0] ++
    ((move 8 16).map (shift (X + 24)) ++ [.jmp H]))))

def e2B (Yl m K Fl Cl : Nat) : Nat :=
  callB Yl m K + ((Fl * (2 + 2) + 1) + (3 * Fl + 1) + (m + m + 4) +
    ((m + Fl + (m + m + 4)) + 1 + ((m + Fl + (m + m + 4)) + 1 + 0)) + 1 + ((3 * Cl + 1) + 1))

theorem mem2 (i : Nat) (h : memB i [12, 9] = true) : Nat.beq i 12 = true \/ Nat.beq i 9 = true := by
  cases e : Nat.beq i 12 with
  | true => exact Or.inl rfl
  | false =>
    cases e2 : Nat.beq i 9 with
    | true => exact Or.inr rfl
    | false =>
      have h' : cond (Nat.beq i 12) true (cond (Nat.beq i 9) true false) = true := h
      rw [e, e2] at h'
      exact absurd h' (fun q => Bool.noConfusion q)

theorem e2_run (prog : List Ins) (o L0 H : Nat) (I : List Ins)
    (hb : Sub prog o (blkF o 3 (relocP 14 I).length (e1 o 14 I + 10) 0 (relocP 14 I)))
    (hm1 : Frag prog (e1 o 14 I) (move (16 + 14) 6))
    (hm2 : Frag prog (e1 o 14 I + 5) (move 6 12))
    (hc : Sub prog (e1 o 14 I + 10) (clrA (e1 o 14 I + 10) (3 :: rng 14 (maxR I + 17))))
    (he : Sub prog (e1 o 14 I + 10 + (maxR I + 17 + 1)) (eT (e1 o 14 I + 10 + (maxR I + 17 + 1)) L0 H))
    (m : Nat) (T D F cnt cb Y : List Bool) (x : Nat -> List Bool)
    (hx : forall i, x i = qst T (tr m) D F cnt cb Y i) :
    Exists fun K => Exists fun y => K <= e2B Y.length m (maxR I + 17) F.length cb.length /\
      Runs prog K o x (cond (beqL (optL (resRM I m Y)) (revApp F [])) H L0) y /\
      (beqL (optL (resRM I m Y)) (revApp F []) = true -> y 16 = revApp cb []) /\
      (beqL (optL (resRM I m Y)) (revApp F []) = false -> forall i, y i = gst T (tr m) D F cnt [] i) := by
  let X := e1 o 14 I + 10 + (maxR I + 17 + 1)
  have hR : forall i, x (i + 14) = inpR Y i := by
    intro i
    rw [hx]
    show selR (Nat.beq (i + 14) (13 + 14)) Y (selR (Nat.beq (i + 14) 3) (revApp (tr m) [])
      (gst T (tr m) D F cnt cb (i + 14))) = selR (Nat.beq i 13) Y []
    rw [beq_add_r, beq_gt (i + 14) 3 (Nat.lt_of_lt_of_le (Nat.le_add_left 4 10) (Nat.le_add_left 14 i)),
      gst_hi _ _ _ _ _ _ (i + 14) (Nat.le_add_left 14 i)]
    rfl
  have hC : x 3 = onesC m := (hx 3).trans ((Found.Owf137.revApp_tr m).trans (tr_ones m))
  have ⟨N1, R1, h1⟩ := call_out prog o 3 14 6 12 I (Nat.le_add_left 4 10) (Nat.le_add_left 7 7) (Nat.le_add_left 13 1)
    rfl rfl rfl hb hm1 hm2 hc m Y x hR hC (hx 6) (hx 12)
  have k1 : forall i, i < 14 -> Nat.beq i 3 = false -> Nat.beq i 12 = false -> R1 i = x i := h1.2.2.2.2.2
  have hhi : forall i, 14 <= i -> R1 i = [] := by
    intro i hge
    have ⟨d, hd⟩ := Found.Owf10.exists_add 14 i hge
    rw [← hd, Nat.add_comm 14 d]
    exact h1.2.2.2.1 d
  -- pieces of eT
  have s1 : Sub prog X ((loopP 5 G0 G1).map (shift X)) := sub_app_l _ _ _ _ he
  have r1 := sub_app_r _ _ _ _ he
  have s2 : Sub prog (X + 7) ((move 6 5).map (shift (X + 7))) := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 : Sub prog (X + 12) ((eqP 12 9 10).map (shift (X + 12))) := sub_app_l _ _ _ _ r2
  have r3 := sub_app_r _ _ _ _ r2
  have r3a : Sub prog (X + 19) (clrA (X + 19) [12, 9] ++
      [.pop 10 (X + 22) (X + 22) (X + 24), .pop 8 (X + 23) (X + 22) (X + 22), .jmp L0]) := sub_app_l _ _ _ _ r3
  have s7 : Sub prog (X + 24) ((move 8 16).map (shift (X + 24))) := sub_app_l _ _ _ _ (sub_app_r _ _ _ _ r3)
  have s8 : Sub prog (X + 29) [.jmp H] := sub_app_r _ _ _ _ (sub_app_r _ _ _ _ r3)
  have s4 : Sub prog (X + 19) (clrA (X + 19) [12, 9]) := sub_app_l _ _ _ _ r3a
  have s5 : Sub prog (X + 21) [.pop 10 (X + 22) (X + 22) (X + 24), .pop 8 (X + 23) (X + 22) (X + 22), .jmp L0] :=
    sub_app_r _ _ _ _ r3a
  -- copy 5 onto 9 and 6
  have e1_5 : R1 5 = F := (k1 5 (Nat.le_add_left 6 8) rfl rfl).trans (hx 5)
  have l2 := loop_run prog X 5 G0 G1 (lpAt_of prog X 5 G0 G1 s1) (an2 5 9 6 rfl rfl) (an2 5 9 6 rfl rfl) F R1 e1_5
  let R2 := loopF 5 G0 G1 F R1
  have dv2 := dup_val 5 9 6 rfl rfl rfl F R1
  have e2_9 : R2 9 = revApp F [] := dv2.1.trans (congrArg (revApp F) ((k1 9 (Nat.le_add_left 10 4) rfl rfl).trans (hx 9)))
  have e2_6 : R2 6 = revApp F [] := dv2.2.trans (congrArg (revApp F) ((k1 6 (Nat.le_add_left 7 7) rfl rfl).trans (hx 6)))
  have e2_5 : R2 5 = [] := loopF_r 5 G0 G1 (an2 5 9 6 rfl rfl) (an2 5 9 6 rfl rfl) F R1 e1_5
  have k2 : forall i, Nat.beq i 5 = false -> Nat.beq i 9 = false -> Nat.beq i 6 = false -> R2 i = R1 i :=
    fun i h1 h2 h3 => loopF_other 5 G0 G1 i h1 (ne2 i 9 6 h2 h3) (ne2 i 9 6 h2 h3) F R1
  have ⟨R3, h3⟩ := mvR prog (X + 7) 6 5 (sub_frag _ _ _ s2) rfl (revApp F []) R2 e2_6 e2_5
  have k3 : forall i, Nat.beq i 6 = false -> Nat.beq i 5 = false -> R3 i = R2 i := h3.2.2.2
  -- compare
  let u := optL (resRM I m Y)
  have e3_12 : R3 12 = u := (k3 12 rfl rfl).trans ((k2 12 rfl rfl rfl).trans h1.2.2.1)
  have e3_9 : R3 9 = revApp F [] := (k3 9 rfl rfl).trans e2_9
  have ⟨N4, R4, h4⟩ := eq_run prog (X + 12) 12 9 10 (eqAt_of_frag prog _ 12 9 10 (sub_frag _ _ _ s3)) rfl rfl rfl
    u (revApp F []) R3 e3_12 e3_9
  have k4 : forall i, Nat.beq i 12 = false -> Nat.beq i 9 = false -> Nat.beq i 10 = false -> R4 i = R3 i := h4.2.2.2
  have e3_10 : R3 10 = [] :=
    (k3 10 rfl rfl).trans ((k2 10 rfl rfl rfl).trans ((k1 10 (Nat.le_add_left 11 3) rfl rfl).trans (hx 10)))
  have e4_10 : R4 10 = [beqL u (revApp F [])] := h4.2.2.1.trans (congrArg (List.cons _) e3_10)
  -- clear 12 and 9
  have hul : u.length <= m := by
    show (optL (resRM I m Y)).length <= m
    cases e : resRM I m Y with
    | none => exact Nat.zero_le m
    | some z => exact Found.Owf124.res_len I m Y z e
  have hM : forall r, memB r [12, 9] = true -> (R4 r).length <= m + F.length + (m + m + 4) := by
    intro r hr
    have a := runs_len_le prog _ _ _ R3 R4 h4.2.1 r
    have hN4 : N4 <= m + m + 4 := Nat.le_trans h4.1 (Nat.add_le_add_right (Nat.add_le_add hul hul) 4)
    refine Nat.le_trans a (Nat.add_le_add ?_ hN4)
    cases mem2 r hr with
    | inl e =>
      rw [Found.Pnp2.beq_eq r 12 e, e3_12]
      exact Nat.le_trans hul (Nat.le_add_right m _)
    | inr e =>
      rw [Found.Pnp2.beq_eq r 9 e, e3_9, len_revApp_nil]
      exact Nat.le_add_left _ m
  have ⟨N5, R5, h5⟩ := clr_run prog (m + F.length + (m + m + 4)) [12, 9] (X + 19) R4 s4 hM
  have k5 : forall i, Nat.beq i 12 = false -> Nat.beq i 9 = false -> R5 i = R4 i := fun i a b =>
    h5.2.2.2 i (show cond (Nat.beq i 12) false (cond (Nat.beq i 9) false true) = true by rw [a, b]; rfl)
  have e5_10 : R5 10 = [beqL u (revApp F [])] := (k5 10 rfl rfl).trans e4_10
  have i21 : nthI prog (X + 21) = some (.pop 10 (X + 22) (X + 22) (X + 24)) := s5 0 _ rfl
  have kk : forall i, Nat.beq i 10 = false -> Nat.beq i 12 = false -> Nat.beq i 9 = false -> Nat.beq i 6 = false ->
      Nat.beq i 5 = false -> upd R5 10 [] i = R1 i := fun i a b c d e =>
    (upd_other R5 10 i [] a).trans ((k5 i b c).trans ((k4 i b c a).trans ((k3 i d e).trans (k2 i e c d))))
  have e6_8 : upd R5 10 [] 8 = cb := (kk 8 rfl rfl rfl rfl rfl).trans ((k1 8 (Nat.le_add_left 9 5) rfl rfl).trans (hx 8))
  have pre : Exists fun K => K <= (F.length * (2 + 2) + 1) + (3 * F.length + 1) + (m + m + 4) +
      ((m + F.length + (m + m + 4)) + 1 + ((m + F.length + (m + m + 4)) + 1 + 0)) /\
      Runs prog K X R1 (X + 21) R5 := by
    refine Exists.intro _ (And.intro ?_ (runs_seq prog _ N5 X (X + 19) (X + 21) R1 R4 R5
      (runs_seq prog _ N4 X (X + 12) (X + 19) R1 R3 R4 (runs_seq prog _ _ X (X + 7) (X + 12) R1 R2 R3 l2 h3.1) h4.2.1) h5.2.1))
    rw [len_revApp_nil]
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cost_le G0 G1 2 (Nat.le_refl 2) (Nat.le_refl 2) F)
      (Nat.le_refl _)) ?_) h5.1
    exact Nat.le_trans h4.1 (Nat.add_le_add_right (Nat.add_le_add hul hul) 4)
  have ⟨K5, hK5⟩ := pre
  show Exists fun K => Exists fun y => K <= _ /\ Runs prog K o x (cond (beqL u (revApp F [])) H L0) y /\
    (beqL u (revApp F []) = true -> y 16 = revApp cb []) /\
    (beqL u (revApp F []) = false -> forall i, y i = gst T (tr m) D F cnt [] i)
  have s6 := run1_pop_cons prog (X + 21) 10 _ _ _ i21 R5 _ [] e5_10
  cases hv : beqL u (revApp F []) with
  | false =>
    rw [hv] at s6
    have i22 : nthI prog (X + 22) = some (.pop 8 (X + 22 + 1) (X + 22) (X + 22)) := s5 1 _ rfl
    have s9 := pop_clear prog (X + 22) 8 i22 cb (upd R5 10 []) e6_8
    have s10 := run1_jmp prog (X + 23) L0 (s5 2 _ rfl) (upd (upd R5 10 []) 8 [])
    refine Exists.intro (N1 + (K5 + 1 + (cb.length + 1 + 1))) (Exists.intro (upd (upd R5 10 []) 8 []) (And.intro ?_ (And.intro
      (runs_seq prog N1 _ o X L0 x R1 _ h1.2.1 (runs_seq prog (K5 + 1) _ X (X + 22) L0 R1 _ _
        (runs_seq prog K5 1 X (X + 21) (X + 22) R1 R5 _ hK5.2 s6)
        (runs_seq prog _ 1 (X + 22) (X + 23) L0 _ _ _ s9 s10))) (And.intro (fun h => Bool.noConfusion h) ?_))))
    · refine Nat.add_le_add h1.1 (Nat.add_le_add (Nat.add_le_add_right hK5.1 1) ?_)
      refine Nat.add_le_add_right (Nat.add_le_add_right ?_ 1) 1
      rw [show 3 * cb.length = cb.length + (cb.length + cb.length) by lib_nat]
      exact Nat.le_add_right _ _
    · intro _
      refine pt_of _ _ [8, 10, 12, 9, 6, 5, 3] ?_ ?_
      · refine And.intro (upd_same _ 8 []) (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
          (And.intro ?_ True.intro))))))
        · exact (upd_other _ 8 10 [] rfl).trans (upd_same R5 10 [])
        · exact (upd_other _ 8 12 [] rfl).trans ((upd_other R5 10 12 [] rfl).trans (h5.2.2.1 12 rfl))
        · exact (upd_other _ 8 9 [] rfl).trans ((upd_other R5 10 9 [] rfl).trans (h5.2.2.1 9 rfl))
        · exact (upd_other _ 8 6 [] rfl).trans ((upd_other R5 10 6 [] rfl).trans ((k5 6 rfl rfl).trans
            ((k4 6 rfl rfl rfl).trans h3.2.2.1)))
        · exact (upd_other _ 8 5 [] rfl).trans ((upd_other R5 10 5 [] rfl).trans ((k5 5 rfl rfl).trans
            ((k4 5 rfl rfl rfl).trans (h3.2.1.trans (rev_rev F)))))
        · exact (upd_other _ 8 3 [] rfl).trans ((kk 3 rfl rfl rfl rfl rfl).trans h1.2.2.2.2.1)
      · intro i hi
        have c1 := an_cons i 8 _ hi
        have c2 := an_cons i 10 _ c1.2
        have c3 := an_cons i 12 _ c2.2
        have c4 := an_cons i 9 _ c3.2
        have c5 := an_cons i 6 _ c4.2
        have c6 := an_cons i 5 _ c5.2
        have c7 := an_cons i 3 _ c6.2
        rw [upd_other _ 8 i [] c1.1, kk i c2.1 c3.1 c4.1 c5.1 c6.1]
        cases Nat.lt_or_ge i 14 with
        | inl hlt =>
          rw [k1 i hlt c7.1 c3.1, hx i]
          show selR (Nat.beq i 27) _ (selR (Nat.beq i 3) _ _) = _
          rw [beq_lt i 27 (Nat.lt_of_lt_of_le hlt (Nat.le_add_left 14 13)), c7.1, gst_val, gst_val, c1.1]
          rfl
        | inr hge =>
          rw [gst_hi _ _ _ _ _ _ i hge]
          exact hhi i hge
  | true =>
    rw [hv] at s6
    have e6_16 : upd R5 10 [] 16 = [] := (kk 16 rfl rfl rfl rfl rfl).trans (hhi 16 (Nat.le_add_left 14 2))
    have ⟨R7, h7⟩ := mvR prog (X + 24) 8 16 (sub_frag _ _ _ s7) rfl cb (upd R5 10 []) e6_8 e6_16
    have s10 := run1_jmp prog (X + 29) H (s8 0 _ rfl) R7
    refine Exists.intro (N1 + (K5 + 1 + ((3 * cb.length + 1) + 1))) (Exists.intro R7 (And.intro ?_ (And.intro
      (runs_seq prog N1 _ o X H x R1 _ h1.2.1 (runs_seq prog (K5 + 1) _ X (X + 24) H R1 _ _
        (runs_seq prog K5 1 X (X + 21) (X + 24) R1 R5 _ hK5.2 s6)
        (runs_seq prog _ 1 (X + 24) (X + 29) H _ _ _ h7.1 s10))) (And.intro (fun _ => h7.2.1)
        (fun h => Bool.noConfusion h)))))
    exact Nat.add_le_add h1.1 (Nat.add_le_add_right (Nat.add_le_add_right hK5.1 1) _)

end Found.Owf175

#print axioms Found.Owf175.mem2
#print axioms Found.Owf175.e2_run
