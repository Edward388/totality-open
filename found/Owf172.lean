/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 172. found/Owf172 -- the q token, first half: building the predictor input
  (T332L, the Goldreich--Levin law, 5).

  From the decoder state (Owf171.gst) with 13 = enc w T, the fragment qP a writes into
  register 27 (= 13 + 14, the input register of a call relocated to 14) the list
  revQ F (revQ (rev w) (rev D)), keeps D (register 4), F (register 5) and N (register 2),
  and copies the reverse of N onto the counter register 3.  With F the reverse of f x, D the
  reverse of the fixed tail dbl (1 1 a') ++ 1 1 1^n and N = 1^m this is the input
  enc (enc (f x ++ w) a') (1^n) of the compiled predictor, with clock m.
    * revQ, revQ_eq: four pushes per popped bit give the double pair encoding;
    * fq27, fF27, fF9: the values of the loops;
    * qst: the state after the half; qp_run: the run, within qpB steps;
    * qy_eq: the value of register 27 as the predictor input.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf171

namespace Found.Owf172

open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Owf125 (rev_rev)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (loopF costL loop_run loopF_other loopF_r dup_val cost_le)
open Found.Owf134 (loopP lpAt_of bitsTo flatB loopF_val revApp_app)
open Found.Owf140 (uo_X uo_S uo_o dbl_app app_assoc')
open Found.Owf147 (len_revApp_nil)
open Found.Owf148 (mvR unR)
open Found.Owf163 (allNe an_cons)
open Found.Owf171 (gst gst_val AllEq pt_of)

/-! ## Four pushes per bit -/

def revQ : List Bool -> List Bool -> List Bool
  | [], m => m
  | b :: l, m => revQ l (false :: false :: false :: b :: m)

theorem revQ_eq : forall (a m : List Bool), revQ (revApp a []) m = dbl (dbl a) ++ m := by
  have g : forall (u v : List Bool) (k : List Bool), revQ (revApp u v) k = revQ v (revQ (revApp u []) k) := by
    intro u
    induction u with
    | nil => intro v k; rfl
    | cons c u ihu =>
      intro v k
      show revQ (revApp u (c :: v)) k = revQ v (revQ (revApp u [c]) k)
      rw [ihu (c :: v) k, ihu [c] k]
      rfl
  intro a
  induction a with
  | nil => intro m; rfl
  | cons b a ih =>
    intro m
    show revQ (revApp a [b]) m = dbl (dbl (b :: a)) ++ m
    rw [g a [b] m, ih m]
    rfl

def Q0 : List (Nat × Bool) := [(27, false), (27, false), (27, false), (27, false)]
def Q1 : List (Nat × Bool) := [(27, true), (27, false), (27, false), (27, false)]
def F0 : List (Nat × Bool) := [(27, false), (27, false), (27, false), (27, false), (9, false)]
def F1 : List (Nat × Bool) := [(27, true), (27, false), (27, false), (27, false), (9, true)]
def E0 : List (Nat × Bool) := [(27, false), (9, false)]
def E1 : List (Nat × Bool) := [(27, true), (9, true)]
def K0 : List (Nat × Bool) := [(3, false), (9, false)]
def K1 : List (Nat × Bool) := [(3, true), (9, true)]

theorem fq27 : forall (l m : List Bool), revApp (flatB 27 Q0 Q1 l) m = revQ l m := by
  intro l
  induction l with
  | nil => intro m; rfl
  | cons b l ih =>
    intro m
    show revApp (bitsTo 27 (Found.Owf133.selA b Q1 Q0) ++ flatB 27 Q0 Q1 l) m = revQ l (false :: false :: false :: b :: m)
    rw [revApp_app]
    cases b with
    | false => exact ih _
    | true => exact ih _

theorem fF27 : forall (l m : List Bool), revApp (flatB 27 F0 F1 l) m = revQ l m := by
  intro l
  induction l with
  | nil => intro m; rfl
  | cons b l ih =>
    intro m
    show revApp (bitsTo 27 (Found.Owf133.selA b F1 F0) ++ flatB 27 F0 F1 l) m = revQ l (false :: false :: false :: b :: m)
    rw [revApp_app]
    cases b with
    | false => exact ih _
    | true => exact ih _

theorem fF9 : forall l : List Bool, flatB 9 F0 F1 l = l := by
  intro l
  induction l with
  | nil => rfl
  | cons b l ih =>
    show bitsTo 9 (Found.Owf133.selA b F1 F0) ++ flatB 9 F0 F1 l = b :: l
    rw [ih]
    cases b with
    | false => rfl
    | true => rfl

/-! ## The fragment -/

def qP (a : Nat) : List Ins :=
  (Found.Pnp71.unencP 13 11).map (shift a) ++ ((loopP 4 E0 E1).map (shift (a + 7)) ++
  ((move 9 4).map (shift (a + 14)) ++ ((loopP 11 Q0 Q1).map (shift (a + 19)) ++
  ((loopP 5 F0 F1).map (shift (a + 30)) ++ ((move 9 5).map (shift (a + 43)) ++
  ((loopP 2 K0 K1).map (shift (a + 48)) ++ (move 9 2).map (shift (a + 55))))))))

def qst (T N D F cnt cb Y : List Bool) : Nat -> List Bool := fun i =>
  selR (Nat.beq i 27) Y (selR (Nat.beq i 3) (revApp N []) (gst T N D F cnt cb i))

def qpB (W Dl Fl Nl : Nat) : Nat :=
  (4 * W + 2) + (Dl * (2 + 2) + 1) + (3 * Dl + 1) + (W * (4 + 2) + 1) + (Fl * (5 + 2) + 1) + (3 * Fl + 1) +
    (Nl * (2 + 2) + 1) + (3 * Nl + 1)

theorem ne2 (i a c : Nat) (h1 : Nat.beq i a = false) (h2 : Nat.beq i c = false) :
    Nat.beq i a = false /\ Nat.beq i c = false /\ True := And.intro h1 (And.intro h2 True.intro)

theorem ne4 (i a : Nat) (h : Nat.beq i a = false) :
    Nat.beq i a = false /\ Nat.beq i a = false /\ Nat.beq i a = false /\ Nat.beq i a = false /\ True :=
  And.intro h (And.intro h (And.intro h (And.intro h True.intro)))

theorem ne5 (i a c : Nat) (h : Nat.beq i a = false) (h2 : Nat.beq i c = false) :
    Nat.beq i a = false /\ Nat.beq i a = false /\ Nat.beq i a = false /\ Nat.beq i a = false /\
      Nat.beq i c = false /\ True :=
  And.intro h (And.intro h (And.intro h (And.intro h (And.intro h2 True.intro))))

theorem an2 (r a c : Nat) (h1 : Nat.beq a r = false) (h2 : Nat.beq c r = false) :
    Nat.beq a r = false /\ Nat.beq c r = false /\ True := And.intro h1 (And.intro h2 True.intro)

theorem an5 (r a c : Nat) (h : Nat.beq a r = false) (h2 : Nat.beq c r = false) :
    Nat.beq a r = false /\ Nat.beq a r = false /\ Nat.beq a r = false /\ Nat.beq a r = false /\
      Nat.beq c r = false /\ True :=
  And.intro h (And.intro h (And.intro h (And.intro h (And.intro h2 True.intro))))

theorem qp_run (prog : List Ins) (a : Nat) (hs : Sub prog a (qP a))
    (w T N D F cnt cb : List Bool) (x : Nat -> List Bool) (hx : forall i, x i = gst (enc w T) N D F cnt cb i) :
    Exists fun K => Exists fun y => K <= qpB w.length D.length F.length N.length /\ Runs prog K a x (a + 60) y /\
      forall i, y i = qst T N D F cnt cb (revQ F (revQ (revApp w []) (revApp D []))) i := by
  have s0 := sub_app_l _ _ _ _ hs
  have r0 := sub_app_r _ _ _ _ hs
  have s1 : Sub prog (a + 7) ((loopP 4 E0 E1).map (shift (a + 7))) := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 : Sub prog (a + 14) ((move 9 4).map (shift (a + 14))) := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 : Sub prog (a + 19) ((loopP 11 Q0 Q1).map (shift (a + 19))) := sub_app_l _ _ _ _ r2
  have r3 := sub_app_r _ _ _ _ r2
  have s4 : Sub prog (a + 30) ((loopP 5 F0 F1).map (shift (a + 30))) := sub_app_l _ _ _ _ r3
  have r4 := sub_app_r _ _ _ _ r3
  have s5 : Sub prog (a + 43) ((move 9 5).map (shift (a + 43))) := sub_app_l _ _ _ _ r4
  have r5 := sub_app_r _ _ _ _ r4
  have s6 : Sub prog (a + 48) ((loopP 2 K0 K1).map (shift (a + 48))) := sub_app_l _ _ _ _ r5
  have s7 : Sub prog (a + 55) ((move 9 2).map (shift (a + 55))) := sub_app_r _ _ _ _ r5
  -- unpack w onto 11
  have u1 := unR prog a 11 (sub_frag _ _ _ s0) rfl w T x (hx 13)
  let U1 := Found.Pnp71.unOut 13 11 x w T
  have k1 : forall i, Nat.beq i 11 = false -> Nat.beq i 13 = false -> U1 i = x i :=
    fun i h1 h2 => uo_o 13 11 i h1 h2 x w T
  have e1_11 : U1 11 = revApp w [] := (uo_X 13 11 x w T).trans (congrArg (revApp w) (hx 11))
  -- copy D onto 27 and 9
  have e1_4 : U1 4 = D := (k1 4 rfl rfl).trans (hx 4)
  have l2 := loop_run prog (a + 7) 4 E0 E1 (lpAt_of prog _ 4 E0 E1 s1) (an2 4 27 9 rfl rfl) (an2 4 27 9 rfl rfl) D U1 e1_4
  let R2 := loopF 4 E0 E1 D U1
  have dv2 := dup_val 4 27 9 rfl rfl rfl D U1
  have e2_27 : R2 27 = revApp D [] := dv2.1.trans (congrArg (revApp D) ((k1 27 rfl rfl).trans (hx 27)))
  have e2_9 : R2 9 = revApp D [] := dv2.2.trans (congrArg (revApp D) ((k1 9 rfl rfl).trans (hx 9)))
  have e2_4 : R2 4 = [] := loopF_r 4 E0 E1 (an2 4 27 9 rfl rfl) (an2 4 27 9 rfl rfl) D U1 e1_4
  have k2 : forall i, Nat.beq i 4 = false -> Nat.beq i 27 = false -> Nat.beq i 9 = false -> R2 i = U1 i :=
    fun i h1 h2 h3 => loopF_other 4 E0 E1 i h1 (ne2 i 27 9 h2 h3) (ne2 i 27 9 h2 h3) D U1
  -- move 9 back to 4
  have ⟨R3, h3⟩ := mvR prog (a + 14) 9 4 (sub_frag _ _ _ s2) rfl (revApp D []) R2 e2_9 e2_4
  have k3 : forall i, Nat.beq i 9 = false -> Nat.beq i 4 = false -> R3 i = R2 i := h3.2.2.2
  -- w doubled twice onto 27
  have e3_11 : R3 11 = revApp w [] := (k3 11 rfl rfl).trans ((k2 11 rfl rfl rfl).trans e1_11)
  have l4 := loop_run prog (a + 19) 11 Q0 Q1 (lpAt_of prog _ 11 Q0 Q1 s3) (ne4 27 11 rfl) (ne4 27 11 rfl)
    (revApp w []) R3 e3_11
  let R4 := loopF 11 Q0 Q1 (revApp w []) R3
  have e4_27 : R4 27 = revQ (revApp w []) (revApp D []) :=
    (loopF_val 11 27 Q0 Q1 rfl (revApp w []) R3).trans ((fq27 _ _).trans
      (congrArg (revQ (revApp w [])) ((k3 27 rfl rfl).trans e2_27)))
  have e4_11 : R4 11 = [] := loopF_r 11 Q0 Q1 (ne4 27 11 rfl) (ne4 27 11 rfl) _ R3 e3_11
  have k4 : forall i, Nat.beq i 11 = false -> Nat.beq i 27 = false -> R4 i = R3 i :=
    fun i h1 h2 => loopF_other 11 Q0 Q1 i h1 (ne4 i 27 h2) (ne4 i 27 h2) _ R3
  -- F doubled twice onto 27, copied onto 9
  have e4_5 : R4 5 = F := (k4 5 rfl rfl).trans ((k3 5 rfl rfl).trans ((k2 5 rfl rfl rfl).trans ((k1 5 rfl rfl).trans (hx 5))))
  have e4_9 : R4 9 = [] := (k4 9 rfl rfl).trans h3.2.2.1
  have l5 := loop_run prog (a + 30) 5 F0 F1 (lpAt_of prog _ 5 F0 F1 s4) (an5 5 27 9 rfl rfl) (an5 5 27 9 rfl rfl) F R4 e4_5
  let R5 := loopF 5 F0 F1 F R4
  have e5_27 : R5 27 = revQ F (revQ (revApp w []) (revApp D [])) :=
    (loopF_val 5 27 F0 F1 rfl F R4).trans ((fF27 _ _).trans (congrArg (revQ F) e4_27))
  have e5_9 : R5 9 = revApp F [] :=
    (loopF_val 5 9 F0 F1 rfl F R4).trans ((congrArg (fun l => revApp l (R4 9)) (fF9 F)).trans (congrArg (revApp F) e4_9))
  have e5_5 : R5 5 = [] := loopF_r 5 F0 F1 (an5 5 27 9 rfl rfl) (an5 5 27 9 rfl rfl) F R4 e4_5
  have k5 : forall i, Nat.beq i 5 = false -> Nat.beq i 27 = false -> Nat.beq i 9 = false -> R5 i = R4 i :=
    fun i h1 h2 h3 => loopF_other 5 F0 F1 i h1 (ne5 i 27 9 h2 h3) (ne5 i 27 9 h2 h3) F R4
  -- move 9 back to 5
  have ⟨R6, h6⟩ := mvR prog (a + 43) 9 5 (sub_frag _ _ _ s5) rfl (revApp F []) R5 e5_9 e5_5
  have k6 : forall i, Nat.beq i 9 = false -> Nat.beq i 5 = false -> R6 i = R5 i := h6.2.2.2
  -- copy N onto 3 and 9
  have e6_2 : R6 2 = N :=
    (k6 2 rfl rfl).trans ((k5 2 rfl rfl rfl).trans ((k4 2 rfl rfl).trans ((k3 2 rfl rfl).trans
      ((k2 2 rfl rfl rfl).trans ((k1 2 rfl rfl).trans (hx 2))))))
  have l7 := loop_run prog (a + 48) 2 K0 K1 (lpAt_of prog _ 2 K0 K1 s6) (an2 2 3 9 rfl rfl) (an2 2 3 9 rfl rfl) N R6 e6_2
  let R7 := loopF 2 K0 K1 N R6
  have dv7 := dup_val 2 3 9 rfl rfl rfl N R6
  have e6_3 : R6 3 = [] :=
    (k6 3 rfl rfl).trans ((k5 3 rfl rfl rfl).trans ((k4 3 rfl rfl).trans ((k3 3 rfl rfl).trans
      ((k2 3 rfl rfl rfl).trans ((k1 3 rfl rfl).trans (hx 3))))))
  have e7_3 : R7 3 = revApp N [] := dv7.1.trans (congrArg (revApp N) e6_3)
  have e7_9 : R7 9 = revApp N [] := dv7.2.trans (congrArg (revApp N) h6.2.2.1)
  have e7_2 : R7 2 = [] := loopF_r 2 K0 K1 (an2 2 3 9 rfl rfl) (an2 2 3 9 rfl rfl) N R6 e6_2
  have k7 : forall i, Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 9 = false -> R7 i = R6 i :=
    fun i h1 h2 h3 => loopF_other 2 K0 K1 i h1 (ne2 i 3 9 h2 h3) (ne2 i 3 9 h2 h3) N R6
  -- move 9 back to 2
  have ⟨R8, h8⟩ := mvR prog (a + 55) 9 2 (sub_frag _ _ _ s7) rfl (revApp N []) R7 e7_9 e7_2
  have k8 : forall i, Nat.beq i 9 = false -> Nat.beq i 2 = false -> R8 i = R7 i := h8.2.2.2
  refine Exists.intro _ (Exists.intro R8 (And.intro ?_ (And.intro
    (runs_seq prog _ _ a (a + 55) (a + 60) x R7 R8
      (runs_seq prog _ _ a (a + 48) (a + 55) x R6 R7
        (runs_seq prog _ _ a (a + 43) (a + 48) x R5 R6
          (runs_seq prog _ _ a (a + 30) (a + 43) x R4 R5
            (runs_seq prog _ _ a (a + 19) (a + 30) x R3 R4
              (runs_seq prog _ _ a (a + 14) (a + 19) x R2 R3
                (runs_seq prog _ _ a (a + 7) (a + 14) x U1 R2 u1 l2) h3.1) l4) l5) h6.1) l7) h8.1) ?_)))
  · rw [len_revApp_nil, len_revApp_nil, len_revApp_nil]
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.le_refl _) (cost_le E0 E1 2 (Nat.le_refl 2) (Nat.le_refl 2) D)) (Nat.le_refl _))
      ?_) (cost_le F0 F1 5 (Nat.le_refl 5) (Nat.le_refl 5) F)) (Nat.le_refl _))
      (cost_le K0 K1 2 (Nat.le_refl 2) (Nat.le_refl 2) N)) (Nat.le_refl _)
    have c := cost_le Q0 Q1 4 (Nat.le_refl 4) (Nat.le_refl 4) (revApp w [])
    rw [len_revApp_nil] at c
    exact c
  · refine pt_of R8 _ [27, 3, 2, 9, 5, 11, 4, 13] ?_ ?_
    · refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
        (And.intro ?_ (And.intro ?_ True.intro)))))))
      · exact (k8 27 rfl rfl).trans ((k7 27 rfl rfl rfl).trans ((k6 27 rfl rfl).trans e5_27))
      · exact (k8 3 rfl rfl).trans e7_3
      · exact h8.2.1.trans (rev_rev N)
      · exact h8.2.2.1
      · exact (k8 5 rfl rfl).trans ((k7 5 rfl rfl rfl).trans (h6.2.1.trans (rev_rev F)))
      · exact (k8 11 rfl rfl).trans ((k7 11 rfl rfl rfl).trans ((k6 11 rfl rfl).trans ((k5 11 rfl rfl rfl).trans e4_11)))
      · exact (k8 4 rfl rfl).trans ((k7 4 rfl rfl rfl).trans ((k6 4 rfl rfl).trans ((k5 4 rfl rfl rfl).trans
          ((k4 4 rfl rfl).trans (h3.2.1.trans (rev_rev D))))))
      · exact (k8 13 rfl rfl).trans ((k7 13 rfl rfl rfl).trans ((k6 13 rfl rfl).trans ((k5 13 rfl rfl rfl).trans
          ((k4 13 rfl rfl).trans ((k3 13 rfl rfl).trans ((k2 13 rfl rfl rfl).trans (uo_S 13 11 rfl x w T)))))))
    · intro i hi
      have c1 := an_cons i 27 _ hi
      have c2 := an_cons i 3 _ c1.2
      have c3 := an_cons i 2 _ c2.2
      have c4 := an_cons i 9 _ c3.2
      have c5 := an_cons i 5 _ c4.2
      have c6 := an_cons i 11 _ c5.2
      have c7 := an_cons i 4 _ c6.2
      have c8 := an_cons i 13 _ c7.2
      rw [k8 i c4.1 c3.1, k7 i c3.1 c2.1 c4.1, k6 i c4.1 c5.1, k5 i c5.1 c1.1 c4.1, k4 i c6.1 c1.1, k3 i c4.1 c7.1,
        k2 i c7.1 c1.1 c4.1, k1 i c6.1 c8.1, hx i]
      show _ = selR (Nat.beq i 27) _ (selR (Nat.beq i 3) _ _)
      rw [c1.1, c2.1, gst_val, gst_val, c8.1]
      rfl

/-- Register 27 is the input of the compiled predictor. -/
theorem qy_eq (fx w a' : List Bool) (n : Nat) :
    revQ (revApp fx []) (revQ (revApp w []) (revApp (revApp (dbl (true :: true :: a') ++ (true :: true :: tr n)) []) [])) =
      enc (enc (fx ++ w) a') (tr n) := by
  rw [rev_rev, revQ_eq, revQ_eq]
  show dbl (dbl fx) ++ (dbl (dbl w) ++ (dbl (true :: true :: a') ++ (true :: true :: tr n))) =
    dbl (dbl (fx ++ w) ++ (true :: true :: a')) ++ (true :: true :: tr n)
  rw [dbl_app, dbl_app, dbl_app, app_assoc', app_assoc']

end Found.Owf172

#print axioms Found.Owf172.revQ_eq
#print axioms Found.Owf172.fq27
#print axioms Found.Owf172.fF27
#print axioms Found.Owf172.fF9
#print axioms Found.Owf172.ne2
#print axioms Found.Owf172.ne4
#print axioms Found.Owf172.ne5
#print axioms Found.Owf172.an2
#print axioms Found.Owf172.an5
#print axioms Found.Owf172.qp_run
#print axioms Found.Owf172.qy_eq
