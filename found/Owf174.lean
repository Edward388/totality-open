/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 174. found/Owf174 -- the ec token, first half: building the input of the
  compiled f-program (T332L, the Goldreich--Levin law, 7).

  From the decoder state (Owf171.gst) the fragment eP a writes into register 27 the list
  revQ cb (rev D) (the double pair encoding of the candidate z = rev cb in front of the fixed
  tail), keeps D (4), the candidate (8) and N (2), and copies the reverse of N onto the counter
  register 3: the state Owf172.qst.  With D the reverse of dbl (1 1 a') ++ 1 1 1^n this is
  enc (enc z a') (1^n).
    * eP, ep_run (within epB steps);
    * ey_eq: the value of register 27.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf173

namespace Found.Owf174

open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Owf125 (rev_rev)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (loopF costL loop_run loopF_other loopF_r dup_val cost_le)
open Found.Owf134 (loopP lpAt_of bitsTo flatB loopF_val revApp_app)
open Found.Owf140 (dbl_app app_assoc')
open Found.Owf147 (len_revApp_nil)
open Found.Owf148 (mvR)
open Found.Owf163 (allNe an_cons)
open Found.Owf171 (gst gst_val AllEq pt_of)
open Found.Owf172 (revQ revQ_eq F0 F1 E0 E1 K0 K1 fF27 fF9 qst ne2 ne5 an2 an5)

def eP (a : Nat) : List Ins :=
  (loopP 4 E0 E1).map (shift a) ++ ((move 9 4).map (shift (a + 7)) ++
  ((loopP 8 F0 F1).map (shift (a + 12)) ++ ((move 9 8).map (shift (a + 25)) ++
  ((loopP 2 K0 K1).map (shift (a + 30)) ++ (move 9 2).map (shift (a + 37))))))

def epB (Dl Cl Nl : Nat) : Nat :=
  (Dl * (2 + 2) + 1) + (3 * Dl + 1) + (Cl * (5 + 2) + 1) + (3 * Cl + 1) + (Nl * (2 + 2) + 1) + (3 * Nl + 1)

theorem ep_run (prog : List Ins) (a : Nat) (hs : Sub prog a (eP a))
    (T N D F cnt cb : List Bool) (x : Nat -> List Bool) (hx : forall i, x i = gst T N D F cnt cb i) :
    Exists fun K => Exists fun y => K <= epB D.length cb.length N.length /\ Runs prog K a x (a + 42) y /\
      forall i, y i = qst T N D F cnt cb (revQ cb (revApp D [])) i := by
  have s1 : Sub prog a ((loopP 4 E0 E1).map (shift a)) := sub_app_l _ _ _ _ hs
  have r1 := sub_app_r _ _ _ _ hs
  have s2 : Sub prog (a + 7) ((move 9 4).map (shift (a + 7))) := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s4 : Sub prog (a + 12) ((loopP 8 F0 F1).map (shift (a + 12))) := sub_app_l _ _ _ _ r2
  have r4 := sub_app_r _ _ _ _ r2
  have s5 : Sub prog (a + 25) ((move 9 8).map (shift (a + 25))) := sub_app_l _ _ _ _ r4
  have r5 := sub_app_r _ _ _ _ r4
  have s6 : Sub prog (a + 30) ((loopP 2 K0 K1).map (shift (a + 30))) := sub_app_l _ _ _ _ r5
  have s7 : Sub prog (a + 37) ((move 9 2).map (shift (a + 37))) := sub_app_r _ _ _ _ r5
  -- copy D onto 27 and 9
  have l2 := loop_run prog a 4 E0 E1 (lpAt_of prog _ 4 E0 E1 s1) (an2 4 27 9 rfl rfl) (an2 4 27 9 rfl rfl) D x (hx 4)
  let R2 := loopF 4 E0 E1 D x
  have dv2 := dup_val 4 27 9 rfl rfl rfl D x
  have e2_27 : R2 27 = revApp D [] := dv2.1.trans (congrArg (revApp D) (hx 27))
  have e2_9 : R2 9 = revApp D [] := dv2.2.trans (congrArg (revApp D) (hx 9))
  have e2_4 : R2 4 = [] := loopF_r 4 E0 E1 (an2 4 27 9 rfl rfl) (an2 4 27 9 rfl rfl) D x (hx 4)
  have k2 : forall i, Nat.beq i 4 = false -> Nat.beq i 27 = false -> Nat.beq i 9 = false -> R2 i = x i :=
    fun i h1 h2 h3 => loopF_other 4 E0 E1 i h1 (ne2 i 27 9 h2 h3) (ne2 i 27 9 h2 h3) D x
  -- move 9 back to 4
  have ⟨R3, h3⟩ := mvR prog (a + 7) 9 4 (sub_frag _ _ _ s2) rfl (revApp D []) R2 e2_9 e2_4
  have k3 : forall i, Nat.beq i 9 = false -> Nat.beq i 4 = false -> R3 i = R2 i := h3.2.2.2
  -- the candidate doubled twice onto 27, copied onto 9
  have e3_8 : R3 8 = cb := (k3 8 rfl rfl).trans ((k2 8 rfl rfl rfl).trans (hx 8))
  have e3_9 : R3 9 = [] := h3.2.2.1
  have l5 := loop_run prog (a + 12) 8 F0 F1 (lpAt_of prog _ 8 F0 F1 s4) (an5 8 27 9 rfl rfl) (an5 8 27 9 rfl rfl) cb R3 e3_8
  let R5 := loopF 8 F0 F1 cb R3
  have e5_27 : R5 27 = revQ cb (revApp D []) :=
    (loopF_val 8 27 F0 F1 rfl cb R3).trans ((fF27 _ _).trans (congrArg (revQ cb) ((k3 27 rfl rfl).trans e2_27)))
  have e5_9 : R5 9 = revApp cb [] :=
    (loopF_val 8 9 F0 F1 rfl cb R3).trans ((congrArg (fun l => revApp l (R3 9)) (fF9 cb)).trans (congrArg (revApp cb) e3_9))
  have e5_8 : R5 8 = [] := loopF_r 8 F0 F1 (an5 8 27 9 rfl rfl) (an5 8 27 9 rfl rfl) cb R3 e3_8
  have k5 : forall i, Nat.beq i 8 = false -> Nat.beq i 27 = false -> Nat.beq i 9 = false -> R5 i = R3 i :=
    fun i h1 h2 h3 => loopF_other 8 F0 F1 i h1 (ne5 i 27 9 h2 h3) (ne5 i 27 9 h2 h3) cb R3
  -- move 9 back to 8
  have ⟨R6, h6⟩ := mvR prog (a + 25) 9 8 (sub_frag _ _ _ s5) rfl (revApp cb []) R5 e5_9 e5_8
  have k6 : forall i, Nat.beq i 9 = false -> Nat.beq i 8 = false -> R6 i = R5 i := h6.2.2.2
  -- copy N onto 3 and 9
  have e6_2 : R6 2 = N :=
    (k6 2 rfl rfl).trans ((k5 2 rfl rfl rfl).trans ((k3 2 rfl rfl).trans ((k2 2 rfl rfl rfl).trans (hx 2))))
  have l7 := loop_run prog (a + 30) 2 K0 K1 (lpAt_of prog _ 2 K0 K1 s6) (an2 2 3 9 rfl rfl) (an2 2 3 9 rfl rfl) N R6 e6_2
  let R7 := loopF 2 K0 K1 N R6
  have dv7 := dup_val 2 3 9 rfl rfl rfl N R6
  have e6_3 : R6 3 = [] :=
    (k6 3 rfl rfl).trans ((k5 3 rfl rfl rfl).trans ((k3 3 rfl rfl).trans ((k2 3 rfl rfl rfl).trans (hx 3))))
  have e7_3 : R7 3 = revApp N [] := dv7.1.trans (congrArg (revApp N) e6_3)
  have e7_9 : R7 9 = revApp N [] := dv7.2.trans (congrArg (revApp N) h6.2.2.1)
  have e7_2 : R7 2 = [] := loopF_r 2 K0 K1 (an2 2 3 9 rfl rfl) (an2 2 3 9 rfl rfl) N R6 e6_2
  have k7 : forall i, Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 9 = false -> R7 i = R6 i :=
    fun i h1 h2 h3 => loopF_other 2 K0 K1 i h1 (ne2 i 3 9 h2 h3) (ne2 i 3 9 h2 h3) N R6
  -- move 9 back to 2
  have ⟨R8, h8⟩ := mvR prog (a + 37) 9 2 (sub_frag _ _ _ s7) rfl (revApp N []) R7 e7_9 e7_2
  have k8 : forall i, Nat.beq i 9 = false -> Nat.beq i 2 = false -> R8 i = R7 i := h8.2.2.2
  refine Exists.intro _ (Exists.intro R8 (And.intro ?_ (And.intro
    (runs_seq prog _ _ a (a + 37) (a + 42) x R7 R8
      (runs_seq prog _ _ a (a + 30) (a + 37) x R6 R7
        (runs_seq prog _ _ a (a + 25) (a + 30) x R5 R6
          (runs_seq prog _ _ a (a + 12) (a + 25) x R3 R5
            (runs_seq prog _ _ a (a + 7) (a + 12) x R2 R3 l2 h3.1) l5) h6.1) l7) h8.1) ?_)))
  · rw [len_revApp_nil, len_revApp_nil, len_revApp_nil]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (cost_le E0 E1 2 (Nat.le_refl 2) (Nat.le_refl 2) D) (Nat.le_refl _))
      (cost_le F0 F1 5 (Nat.le_refl 5) (Nat.le_refl 5) cb)) (Nat.le_refl _))
      (cost_le K0 K1 2 (Nat.le_refl 2) (Nat.le_refl 2) N)) (Nat.le_refl _)
  · refine pt_of R8 _ [27, 3, 2, 9, 8, 4] ?_ ?_
    · refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ True.intro)))))
      · exact (k8 27 rfl rfl).trans ((k7 27 rfl rfl rfl).trans ((k6 27 rfl rfl).trans e5_27))
      · exact (k8 3 rfl rfl).trans e7_3
      · exact h8.2.1.trans (rev_rev N)
      · exact h8.2.2.1
      · exact (k8 8 rfl rfl).trans ((k7 8 rfl rfl rfl).trans (h6.2.1.trans (rev_rev cb)))
      · exact (k8 4 rfl rfl).trans ((k7 4 rfl rfl rfl).trans ((k6 4 rfl rfl).trans ((k5 4 rfl rfl rfl).trans
          (h3.2.1.trans (rev_rev D)))))
    · intro i hi
      have c1 := an_cons i 27 _ hi
      have c2 := an_cons i 3 _ c1.2
      have c3 := an_cons i 2 _ c2.2
      have c4 := an_cons i 9 _ c3.2
      have c5 := an_cons i 8 _ c4.2
      have c6 := an_cons i 4 _ c5.2
      rw [k8 i c4.1 c3.1, k7 i c3.1 c2.1 c4.1, k6 i c4.1 c5.1, k5 i c5.1 c1.1 c4.1, k3 i c4.1 c6.1,
        k2 i c6.1 c1.1 c4.1, hx i]
      show _ = selR (Nat.beq i 27) _ (selR (Nat.beq i 3) _ _)
      rw [c1.1, c2.1]
      rfl

/-- Register 27 is the input of the compiled f-program. -/
theorem ey_eq (z a' : List Bool) (n : Nat) :
    revQ (revApp z []) (revApp (revApp (dbl (true :: true :: a') ++ (true :: true :: tr n)) []) []) =
      enc (enc z a') (tr n) := by
  rw [rev_rev, revQ_eq]
  show dbl (dbl z) ++ (dbl (true :: true :: a') ++ (true :: true :: tr n)) =
    dbl (dbl z ++ (true :: true :: a')) ++ (true :: true :: tr n)
  rw [dbl_app, app_assoc']

end Found.Owf174

#print axioms Found.Owf174.ep_run
#print axioms Found.Owf174.ey_eq
