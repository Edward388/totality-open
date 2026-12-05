/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 215. found/Owf215 -- an iteration stage: a clocked block called j times in a loop
  (T332L, the general generator, P5b 1).

  IterO Q I reads enc (1^n) (enc (1^j) x) and writes iterL (stepI Q I n) j x, where
  stepI Q I n x = optL (resRM I (pe Q n) (enc x (1^n))) is one clocked run of I (the empty list
  on a timeout).  After unpacking (1 = rev x, 2 = 1^n, 4 = 1^j) and computing 3 = 1^(pe Q n)
  (Pnp36.comp), the loop pops 4, builds enc x (1^n) on register 33 = 20 + 13 (two copies of 1^n,
  two marks, the doubled x), copies the counter onto 11, calls the block relocated to 20 with
  Owf170.call_out (output on 14, every register from 20 on cleared), moves 14 back onto 1 and
  jumps back; at the end 1 is moved onto the output register.
  The loop state is ist x n m j: 1 = rev x, 2 = 1^n, 3 = 1^m, 4 = 1^j, every other register empty.
    * iterL, stepI, ist, ist_of, ist_at;
    * IterO and its offsets; callB_mono, itB;
    * it_loop: j rounds within j itB steps; it_res: the whole stage.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf214

namespace Found.Owf215

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd selR nthI revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp56 (beq_lt beq_gt beq_add_r)
open Found.Pnp59 (inpR inpR_13)
open Found.Pnp67 (relocP)
open Found.Pnp70 (run1_jmp run1_pop_nil run1_pop_cons)
open Found.Owf4 (resRM)
open Found.Owf125 (rev_rev res_of_runs app_nil')
open Found.Owf127 (maxR)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (pushI pushL loopF costL loop_run dup_val loopF_r loopF_other cost_le revDbl_eq dbl_val)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (inp_other revApp_tr)
open Found.Owf140 (uo_X uo_S uo_o enc_len)
open Found.Owf147 (len_revApp_nil tr_len)
open Found.Owf148 (mvR unR)
open Found.Owf162 (blkF blkF_len)
open Found.Owf165 (DB0 DB1 P33 p33_val p33_other)
open Found.Owf169 (clrA clrA_len rng rng_len)
open Found.Owf170 (optL e1 callB call_out)
open Found.Owf173 (tr_ones)

/-- Iterate a function. -/
def iterL (g : List Bool -> List Bool) : Nat -> List Bool -> List Bool
  | 0, x => x
  | j + 1, x => iterL g j (g x)

/-- One clocked run of the block. -/
def stepI (Q : PE) (I : List Ins) (n : Nat) (x : List Bool) : List Bool :=
  optL (resRM I (pe Q n) (enc x (tr n)))

/-- The loop state. -/
def ist (x : List Bool) (n m j : Nat) (i : Nat) : List Bool :=
  selR (Nat.beq i 1) (revApp x []) (selR (Nat.beq i 2) (tr n) (selR (Nat.beq i 3) (tr m) (selR (Nat.beq i 4) (tr j) [])))

theorem ist_of (y : Nat -> List Bool) (x : List Bool) (n m j : Nat) (h1 : y 1 = revApp x []) (h2 : y 2 = tr n)
    (h3 : y 3 = tr m) (h4 : y 4 = tr j)
    (ho : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false -> y i = []) :
    forall i, y i = ist x n m j i := by
  intro i
  cases e1 : Nat.beq i 1 with
  | true => rw [Found.Pnp2.beq_eq i 1 e1]; exact h1
  | false =>
    cases e2 : Nat.beq i 2 with
    | true => rw [Found.Pnp2.beq_eq i 2 e2]; exact h2
    | false =>
      cases e3 : Nat.beq i 3 with
      | true => rw [Found.Pnp2.beq_eq i 3 e3]; exact h3
      | false =>
        cases e4 : Nat.beq i 4 with
        | true => rw [Found.Pnp2.beq_eq i 4 e4]; exact h4
        | false =>
          show y i = selR (Nat.beq i 1) _ (selR (Nat.beq i 2) _ (selR (Nat.beq i 3) _ (selR (Nat.beq i 4) _ [])))
          rw [e1, e2, e3, e4]
          exact ho i e1 e2 e3 e4

theorem ist_at (x : List Bool) (n m j : Nat) (i : Nat) (h1 : Nat.beq i 1 = false) (h2 : Nat.beq i 2 = false)
    (h3 : Nat.beq i 3 = false) (h4 : Nat.beq i 4 = false) : ist x n m j i = [] := by
  show selR (Nat.beq i 1) _ (selR (Nat.beq i 2) _ (selR (Nat.beq i 3) _ (selR (Nat.beq i 4) _ []))) = []
  rw [h1, h2, h3, h4]
  rfl

def DN0 : List (Nat × Bool) := [(33, false), (5, false)]
def DN1 : List (Nat × Bool) := [(33, true), (5, true)]
def DC0 : List (Nat × Bool) := [(11, false), (6, false)]
def DC1 : List (Nat × Bool) := [(11, true), (6, true)]

/-- Offsets: the loop head, the block, the move back and the exit. -/
def hH (Q : PE) : Nat := 19 + (Found.Pnp36.comp 6 2 Q 3 20).length
def oB (Q : PE) : Nat := hH Q + 34
def oE (Q : PE) (I : List Ins) : Nat := e1 (oB Q) 20 I
def oA (Q : PE) (I : List Ins) : Nat := oE Q I + 10 + (maxR I + 17 + 1)

def IterO (Q : PE) (I : List Ins) : List Ins :=
  (Found.Pnp71.unencP 13 2).map (shift 0) ++ ((Found.Pnp71.unencP 13 4).map (shift 7) ++
  ((move 13 1).map (shift 14) ++ ((Found.Pnp36.comp 6 2 Q 3 20).map (shift 19) ++
  ([Ins.pop 4 (oA Q I + 6) (hH Q + 1) (hH Q + 1)] ++ ((loopP 2 DN0 DN1).map (shift (hH Q + 1)) ++
  ((move 5 2).map (shift (hH Q + 8)) ++ (pushI P33 ++ ((loopP 1 DB0 DB1).map (shift (hH Q + 15)) ++
  ((loopP 3 DC0 DC1).map (shift (hH Q + 22)) ++ ((move 6 3).map (shift (hH Q + 29)) ++
  (blkF (oB Q) 11 (relocP 20 I).length (oE Q I + 10) 0 (relocP 20 I) ++
  ((move 36 12).map (shift (oE Q I)) ++ ((move 12 14).map (shift (oE Q I + 5)) ++
  (clrA (oE Q I + 10) (11 :: rng 20 (maxR I + 17)) ++ ((move 14 1).map (shift (oA Q I)) ++
  ([Ins.jmp (hH Q)] ++ (move 1 16).map (shift (oA Q I + 6))))))))))))))))))

theorem lenI_app : forall (a b : List Ins), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [lenI_app a b, Nat.add_assoc, Nat.add_comm b.length 1, Nat.add_assoc]

theorem callB_mono (Y Y' m K : Nat) (h : Y <= Y') : callB Y m K <= callB Y' m K :=
  Nat.add_le_add_left (Nat.mul_le_mul_right (K + 1) (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right h m) _) 1)) _

/-- The cost of one round. -/
def itB (n m W K : Nat) : Nat :=
  1 + (n * (2 + 2) + 1) + (3 * n + 1) + 2 + (W * (2 + 2) + 1) + (m * (2 + 2) + 1) + (3 * m + 1) +
    callB (W + W + 2 + n) m K + (3 * m + 1) + 1

/-- The pieces of the program at their offsets. -/
structure Parts (Q : PE) (I : List Ins) : Prop where
  p0 : Frag (IterO Q I) 0 (Found.Pnp71.unencP 13 2)
  p7 : Frag (IterO Q I) 7 (Found.Pnp71.unencP 13 4)
  p14 : Frag (IterO Q I) 14 (move 13 1)
  p19 : Frag (IterO Q I) 19 (Found.Pnp36.comp 6 2 Q 3 20)
  pH : nthI (IterO Q I) (hH Q) = some (Ins.pop 4 (oA Q I + 6) (hH Q + 1) (hH Q + 1))
  pH1 : Sub (IterO Q I) (hH Q + 1) ((loopP 2 DN0 DN1).map (shift (hH Q + 1)))
  pH8 : Frag (IterO Q I) (hH Q + 8) (move 5 2)
  pH13 : Sub (IterO Q I) (hH Q + 13) (pushI P33)
  pH15 : Sub (IterO Q I) (hH Q + 15) ((loopP 1 DB0 DB1).map (shift (hH Q + 15)))
  pH22 : Sub (IterO Q I) (hH Q + 22) ((loopP 3 DC0 DC1).map (shift (hH Q + 22)))
  pH29 : Frag (IterO Q I) (hH Q + 29) (move 6 3)
  pB : Sub (IterO Q I) (oB Q) (blkF (oB Q) 11 (relocP 20 I).length (oE Q I + 10) 0 (relocP 20 I))
  pE : Frag (IterO Q I) (oE Q I) (move 36 12)
  pE5 : Frag (IterO Q I) (oE Q I + 5) (move 12 14)
  pC : Sub (IterO Q I) (oE Q I + 10) (clrA (oE Q I + 10) (11 :: rng 20 (maxR I + 17)))
  pA : Frag (IterO Q I) (oA Q I) (move 14 1)
  pA5 : nthI (IterO Q I) (oA Q I + 5) = some (Ins.jmp (hH Q))
  pX : Frag (IterO Q I) (oA Q I + 6) (move 1 16)
  len : (IterO Q I).length = oA Q I + 6 + 5

set_option maxHeartbeats 0 in
theorem parts (Q : PE) (I : List Ins) : Parts Q I := by
  let prog := IterO Q I
  have h0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 : Sub prog 19 ((Found.Pnp36.comp 6 2 Q 3 20).map (shift 19)) := sub_app_l _ _ _ _ r2
  have r3 := sub_app_r _ _ _ _ r2
  rw [Found.Owf130.map_len (shift 19) (Found.Pnp36.comp 6 2 Q 3 20)] at r3
  have s4 : Sub prog (hH Q) [Ins.pop 4 (oA Q I + 6) (hH Q + 1) (hH Q + 1)] := sub_app_l _ _ _ _ r3
  have r4 := sub_app_r _ _ _ _ r3
  have s5 : Sub prog (hH Q + 1) ((loopP 2 DN0 DN1).map (shift (hH Q + 1))) := sub_app_l _ _ _ _ r4
  have r5 := sub_app_r _ _ _ _ r4
  have s6 : Sub prog (hH Q + 8) ((move 5 2).map (shift (hH Q + 8))) := sub_app_l _ _ _ _ r5
  have r6 := sub_app_r _ _ _ _ r5
  have s7 : Sub prog (hH Q + 13) (pushI P33) := sub_app_l _ _ _ _ r6
  have r7 := sub_app_r _ _ _ _ r6
  have s8 : Sub prog (hH Q + 15) ((loopP 1 DB0 DB1).map (shift (hH Q + 15))) := sub_app_l _ _ _ _ r7
  have r8 := sub_app_r _ _ _ _ r7
  have s9 : Sub prog (hH Q + 22) ((loopP 3 DC0 DC1).map (shift (hH Q + 22))) := sub_app_l _ _ _ _ r8
  have r9 := sub_app_r _ _ _ _ r8
  have s10 : Sub prog (hH Q + 29) ((move 6 3).map (shift (hH Q + 29))) := sub_app_l _ _ _ _ r9
  have r10 := sub_app_r _ _ _ _ r9
  have s11 : Sub prog (oB Q) (blkF (oB Q) 11 (relocP 20 I).length (oE Q I + 10) 0 (relocP 20 I)) :=
    sub_app_l _ _ _ _ r10
  have r11 := sub_app_r _ _ _ _ r10
  rw [blkF_len] at r11
  have s12 : Sub prog (oE Q I) ((move 36 12).map (shift (oE Q I))) := sub_app_l _ _ _ _ r11
  have r12 := sub_app_r _ _ _ _ r11
  have s13 : Sub prog (oE Q I + 5) ((move 12 14).map (shift (oE Q I + 5))) := sub_app_l _ _ _ _ r12
  have r13 := sub_app_r _ _ _ _ r12
  have s14 : Sub prog (oE Q I + 10) (clrA (oE Q I + 10) (11 :: rng 20 (maxR I + 17))) := sub_app_l _ _ _ _ r13
  have r14 := sub_app_r _ _ _ _ r13
  rw [clrA_len] at r14
  have e14 : (11 :: rng 20 (maxR I + 17)).length = maxR I + 17 + 1 := congrArg Nat.succ (rng_len 20 _)
  rw [e14] at r14
  have s15 : Sub prog (oA Q I) ((move 14 1).map (shift (oA Q I))) := sub_app_l _ _ _ _ r14
  have r15 := sub_app_r _ _ _ _ r14
  have s16 : Sub prog (oA Q I + 5) [Ins.jmp (hH Q)] := sub_app_l _ _ _ _ r15
  have s17 : Sub prog (oA Q I + 6) ((move 1 16).map (shift (oA Q I + 6))) := sub_app_r _ _ _ _ r15
  refine Parts.mk (sub_frag _ _ _ s0) (sub_frag _ _ _ s1) (sub_frag _ _ _ s2) (sub_frag _ _ _ s3) (s4 0 _ rfl)
    s5 (sub_frag _ _ _ s6) s7 s8 s9 (sub_frag _ _ _ s10) s11 (sub_frag _ _ _ s12) (sub_frag _ _ _ s13) s14
    (sub_frag _ _ _ s15) (s16 0 _ rfl) (sub_frag _ _ _ s17) ?_
  show (List.map (shift 0) (Found.Pnp71.unencP 13 2) ++ _).length = _
  repeat rw [lenI_app]
  repeat rw [Found.Owf130.map_len]
  rw [blkF_len, clrA_len, e14]
  show 7 + (7 + (5 + ((Found.Pnp36.comp 6 2 Q 3 20).length + (1 + (7 + (5 + (2 + (7 + (7 + (5 +
    ((relocP 20 I).length + (relocP 20 I).length + 2 + (5 + (5 + ((maxR I + 17 + 1) + (5 + (1 + 5)))))))))))))))) =
    19 + (Found.Pnp36.comp 6 2 Q 3 20).length + 34 + ((relocP 20 I).length + (relocP 20 I).length) + 2 + 10 +
      (maxR I + 17 + 1) + 6 + 5
  generalize (Found.Pnp36.comp 6 2 Q 3 20).length = A
  generalize (relocP 20 I).length = B
  generalize maxR I = C
  lib_nat

theorem runs_zero (prog : List Ins) (o : Nat) (x : Nat -> List Bool) : Runs prog 0 o x o x :=
  And.intro rfl (fun _ => rfl)

theorem beq20 (i k : Nat) (hi : i < 20) (hk : 20 <= k) : Nat.beq i k = false :=
  beq_lt i k (Nat.lt_of_lt_of_le hi hk)

/-- One round of the loop. -/
theorem it_round (Q : PE) (I : List Ins) (P : Parts Q I) (n W : Nat) (_hmW : pe Q n <= W) (j : Nat)
    (x : List Bool) (hx : x.length <= W) (R : Nat -> List Bool) (hR : forall i, R i = ist x n (pe Q n) (j + 1) i) :
    Exists fun N => Exists fun y => N <= itB n (pe Q n) W (maxR I + 17) /\
      Runs (IterO Q I) N (hH Q) R (hH Q) y /\ forall i, y i = ist (stepI Q I n x) n (pe Q n) j i := by
  let m := pe Q n
  let prog := IterO Q I
  have Rz : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      R i = [] := fun i a b c d => (hR i).trans (ist_at x n m (j + 1) i a b c d)
  have h4 : R 4 = true :: tr j := hR 4
  have s0 := run1_pop_cons prog (hH Q) 4 (oA Q I + 6) (hH Q + 1) (hH Q + 1) P.pH R true (tr j) h4
  let R1 := upd R 4 (tr j)
  have k1 : forall i, Nat.beq i 4 = false -> R1 i = R i := fun i h => upd_other R 4 i _ h
  -- two copies of 1^n
  have l2 := loop_run prog (hH Q + 1) 2 DN0 DN1 (lpAt_of prog _ 2 DN0 DN1 P.pH1)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr n) R1
    ((k1 2 rfl).trans (hR 2))
  let R2 := loopF 2 DN0 DN1 (tr n) R1
  have dv2 := dup_val 2 33 5 rfl rfl rfl (tr n) R1
  have k2 : forall i, Nat.beq i 2 = false -> Nat.beq i 33 = false -> Nat.beq i 5 = false -> R2 i = R1 i :=
    fun i a b c => loopF_other 2 DN0 DN1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ R1
  have r2_2 : R2 2 = [] := loopF_r 2 DN0 DN1 (And.intro rfl (And.intro rfl True.intro))
    (And.intro rfl (And.intro rfl True.intro)) (tr n) R1 ((k1 2 rfl).trans (hR 2))
  have r2_33 : R2 33 = tr n := dv2.1.trans ((congrArg (revApp (tr n)) ((k1 33 rfl).trans (Rz 33 rfl rfl rfl rfl))).trans (revApp_tr n))
  have r2_5 : R2 5 = tr n := dv2.2.trans ((congrArg (revApp (tr n)) ((k1 5 rfl).trans (Rz 5 rfl rfl rfl rfl))).trans (revApp_tr n))
  have ⟨R3, h3⟩ := mvR prog (hH Q + 8) 5 2 P.pH8 rfl (tr n) R2 r2_5 r2_2
  have k3 : forall i, Nat.beq i 5 = false -> Nat.beq i 2 = false -> R3 i = R2 i := h3.2.2.2
  -- two marks, then the doubled x
  have p4 := Found.Owf133.pushes_run prog P33 (hH Q + 13) R3 P.pH13
  let R4 := pushL P33 R3
  have r4_33 : R4 33 = true :: true :: tr n := (p33_val R3).trans (congrArg (fun l => true :: true :: l)
    ((k3 33 rfl rfl).trans r2_33))
  have r4_1 : R4 1 = revApp x [] := (p33_other R3 1 rfl).trans ((k3 1 rfl rfl).trans ((k2 1 rfl rfl rfl).trans
    ((k1 1 rfl).trans (hR 1))))
  have l5 := loop_run prog (hH Q + 15) 1 DB0 DB1 (lpAt_of prog _ 1 DB0 DB1 P.pH15)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp x []) R4 r4_1
  let R5 := loopF 1 DB0 DB1 (revApp x []) R4
  have k5 : forall i, Nat.beq i 1 = false -> Nat.beq i 33 = false -> R5 i = R4 i :=
    fun i a b => loopF_other 1 DB0 DB1 i a (And.intro b (And.intro b True.intro)) (And.intro b (And.intro b True.intro)) _ R4
  have r5_1 : R5 1 = [] := loopF_r 1 DB0 DB1 (And.intro rfl (And.intro rfl True.intro))
    (And.intro rfl (And.intro rfl True.intro)) (revApp x []) R4 r4_1
  have r5_33 : R5 33 = enc x (tr n) := by
    show loopF 1 [(33, false), (33, false)] [(33, true), (33, false)] (revApp x []) R4 33 = dbl x ++ true :: true :: tr n
    rw [dbl_val 1 33 rfl (revApp x []) R4, revDbl_eq, r4_33]
  -- the counter on 11, a copy back on 3
  have r5_3 : R5 3 = tr m := (k5 3 rfl rfl).trans ((p33_other R3 3 rfl).trans ((k3 3 rfl rfl).trans
    ((k2 3 rfl rfl rfl).trans ((k1 3 rfl).trans (hR 3)))))
  have z5 : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      Nat.beq i 5 = false -> Nat.beq i 33 = false -> R5 i = [] := fun i a b c d e f =>
    (k5 i a f).trans ((p33_other R3 i f).trans ((k3 i e b).trans ((k2 i b f e).trans ((k1 i d).trans (Rz i a b c d)))))
  have l6 := loop_run prog (hH Q + 22) 3 DC0 DC1 (lpAt_of prog _ 3 DC0 DC1 P.pH22)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr m) R5 r5_3
  let R6 := loopF 3 DC0 DC1 (tr m) R5
  have dv6 := dup_val 3 11 6 rfl rfl rfl (tr m) R5
  have k6 : forall i, Nat.beq i 3 = false -> Nat.beq i 11 = false -> Nat.beq i 6 = false -> R6 i = R5 i :=
    fun i a b c => loopF_other 3 DC0 DC1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ R5
  have r6_3 : R6 3 = [] := loopF_r 3 DC0 DC1 (And.intro rfl (And.intro rfl True.intro))
    (And.intro rfl (And.intro rfl True.intro)) (tr m) R5 r5_3
  have r6_11 : R6 11 = tr m := dv6.1.trans ((congrArg (revApp (tr m)) (z5 11 rfl rfl rfl rfl rfl rfl)).trans (revApp_tr m))
  have r6_6 : R6 6 = tr m := dv6.2.trans ((congrArg (revApp (tr m)) (z5 6 rfl rfl rfl rfl rfl rfl)).trans (revApp_tr m))
  have ⟨R7, h7⟩ := mvR prog (hH Q + 29) 6 3 P.pH29 rfl (tr m) R6 r6_6 r6_3
  have k7 : forall i, Nat.beq i 6 = false -> Nat.beq i 3 = false -> R7 i = R6 i := h7.2.2.2
  -- the call
  have hR7 : forall i, R7 (i + 20) = inpR (enc x (tr n)) i := by
    intro i
    have b6 : Nat.beq (i + 20) 6 = false := beq_gt _ 6 (Nat.lt_of_lt_of_le (Nat.le_add_left 7 13) (Nat.le_add_left 20 i))
    have b3 : Nat.beq (i + 20) 3 = false := beq_gt _ 3 (Nat.lt_of_lt_of_le (Nat.le_add_left 4 16) (Nat.le_add_left 20 i))
    have b11 : Nat.beq (i + 20) 11 = false := beq_gt _ 11 (Nat.lt_of_lt_of_le (Nat.le_add_left 12 8) (Nat.le_add_left 20 i))
    cases e : Nat.beq i 13 with
    | true =>
      rw [Found.Pnp2.beq_eq i 13 e]
      exact ((k7 33 rfl rfl).trans ((k6 33 rfl rfl rfl).trans r5_33)).trans (inpR_13 _).symm
    | false =>
      have b33 : Nat.beq (i + 20) 33 = false := (beq_add_r i 13 20).trans e
      have b1 : Nat.beq (i + 20) 1 = false := beq_gt _ 1 (Nat.lt_of_lt_of_le (Nat.le_add_left 2 18) (Nat.le_add_left 20 i))
      have b2 : Nat.beq (i + 20) 2 = false := beq_gt _ 2 (Nat.lt_of_lt_of_le (Nat.le_add_left 3 17) (Nat.le_add_left 20 i))
      have b4 : Nat.beq (i + 20) 4 = false := beq_gt _ 4 (Nat.lt_of_lt_of_le (Nat.le_add_left 5 15) (Nat.le_add_left 20 i))
      have b5 : Nat.beq (i + 20) 5 = false := beq_gt _ 5 (Nat.lt_of_lt_of_le (Nat.le_add_left 6 14) (Nat.le_add_left 20 i))
      rw [k7 _ b6 b3, k6 _ b3 b11 b6, z5 _ b1 b2 b3 b4 b5 b33, inp_other _ i e]
  have hC : R7 11 = Found.Owf126.onesC m := ((k7 11 rfl rfl).trans r6_11).trans (tr_ones m)
  have hT : R7 12 = [] := (k7 12 rfl rfl).trans ((k6 12 rfl rfl rfl).trans (z5 12 rfl rfl rfl rfl rfl rfl))
  have hU : R7 14 = [] := (k7 14 rfl rfl).trans ((k6 14 rfl rfl rfl).trans (z5 14 rfl rfl rfl rfl rfl rfl))
  have ⟨N8, R8, h8⟩ := call_out prog (oB Q) 11 20 12 14 I (Nat.le_add_left 12 8) (Nat.le_add_left 13 7)
    (Nat.le_add_left 15 5) rfl rfl rfl P.pB P.pE P.pE5 P.pC m (enc x (tr n)) R7 hR7 hC hT hU
  have k8 : forall i, i < 20 -> Nat.beq i 11 = false -> Nat.beq i 14 = false -> R8 i = R7 i := h8.2.2.2.2.2
  have r8_1 : R8 1 = [] := (k8 1 (Nat.le_add_left 2 18) rfl rfl).trans ((k7 1 rfl rfl).trans ((k6 1 rfl rfl rfl).trans r5_1))
  have ⟨R9, h9⟩ := mvR prog (oA Q I) 14 1 P.pA rfl (stepI Q I n x) R8 h8.2.2.1 r8_1
  have j10 := run1_jmp prog (oA Q I + 5) (hH Q) P.pA5 R9
  have all := runs_seq prog _ _ _ _ _ R R9 R9 (runs_seq prog _ _ _ _ _ R R8 R9 (runs_seq prog _ _ _ _ _ R R7 R8
    (runs_seq prog _ _ _ _ _ R R6 R7 (runs_seq prog _ _ _ _ _ R R5 R6 (runs_seq prog _ _ _ _ _ R R4 R5
    (runs_seq prog _ _ _ _ _ R R3 R4 (runs_seq prog _ _ _ _ _ R R2 R3 (runs_seq prog _ _ _ _ _ R R1 R2 s0 l2)
    h3.1) p4) l5) l6) h7.1) h8.2.1) h9.1) j10
  refine Exists.intro _ (Exists.intro R9 (And.intro ?_ (And.intro all ?_)))
  · have c2 := cost_le DN0 DN1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr n)
    have c5 := cost_le DB0 DB1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp x [])
    have c6 := cost_le DC0 DC1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr m)
    rw [tr_len] at c2 c6
    rw [len_revApp_nil] at c5
    have hy : (enc x (tr n)).length <= W + W + 2 + n := by
      rw [enc_len, tr_len]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hx hx) 2) n
    have hs : (stepI Q I n x).length <= m := Found.Owf186.olen I m _
    rw [tr_len, tr_len]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl 1) c2) (Nat.le_refl _)) (Nat.le_refl 2))
      (Nat.le_trans c5 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hx) 1))) c6) (Nat.le_refl _))
      (Nat.le_trans h8.1 (callB_mono _ _ m _ hy)))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hs) 1)) (Nat.le_refl 1)
  · refine ist_of R9 _ n m j h9.2.1 ?_ ?_ ?_ ?_
    · exact (h9.2.2.2 2 rfl rfl).trans ((k8 2 (Nat.le_add_left 3 17) rfl rfl).trans ((k7 2 rfl rfl).trans
        ((k6 2 rfl rfl rfl).trans ((k5 2 rfl rfl).trans ((p33_other R3 2 rfl).trans (h3.2.1.trans (revApp_tr n)))))))
    · exact (h9.2.2.2 3 rfl rfl).trans ((k8 3 (Nat.le_add_left 4 16) rfl rfl).trans (h7.2.1.trans (revApp_tr m)))
    · exact (h9.2.2.2 4 rfl rfl).trans ((k8 4 (Nat.le_add_left 5 15) rfl rfl).trans ((k7 4 rfl rfl).trans
        ((k6 4 rfl rfl rfl).trans ((k5 4 rfl rfl).trans ((p33_other R3 4 rfl).trans ((k3 4 rfl rfl).trans
        ((k2 4 rfl rfl rfl).trans (upd_same R 4 _))))))))
    · intro i a b c d
      cases e14 : Nat.beq i 14 with
      | true => rw [Found.Pnp2.beq_eq i 14 e14]; exact h9.2.2.1
      | false =>
        rw [h9.2.2.2 i e14 a]
        cases Nat.lt_or_ge i 20 with
        | inr hge =>
          have ⟨dd, hd⟩ := Found.Owf10.exists_add 20 i hge
          rw [← hd, Nat.add_comm 20 dd]
          exact h8.2.2.2.1 dd
        | inl hlt =>
          cases e11 : Nat.beq i 11 with
          | true => rw [Found.Pnp2.beq_eq i 11 e11]; exact h8.2.2.2.2.1
          | false =>
            rw [k8 i hlt e11 e14]
            cases e6 : Nat.beq i 6 with
            | true => rw [Found.Pnp2.beq_eq i 6 e6]; exact h7.2.2.1
            | false =>
              rw [k7 i e6 c, k6 i c e11 e6]
              cases e5 : Nat.beq i 5 with
              | true =>
                rw [Found.Pnp2.beq_eq i 5 e5]
                exact (k5 5 rfl rfl).trans ((p33_other R3 5 rfl).trans h3.2.2.1)
              | false => exact z5 i a b c d e5 (beq20 i 33 hlt (Nat.le_add_left 20 13))

theorem iter_len (Q : PE) (I : List Ins) (n W : Nat) (hmW : pe Q n <= W) :
    forall (j : Nat) (x : List Bool), x.length <= W -> (iterL (stepI Q I n) j x).length <= W
  | 0, _, hx => hx
  | j + 1, _, _ => iter_len Q I n W hmW j _ (Nat.le_trans (Found.Owf186.olen I (pe Q n) _) hmW)

/-- j rounds. -/
theorem it_loop (Q : PE) (I : List Ins) (P : Parts Q I) (n W : Nat) (hmW : pe Q n <= W) :
    forall (j : Nat) (x : List Bool) (R : Nat -> List Bool), (forall i, R i = ist x n (pe Q n) j i) -> x.length <= W ->
      Exists fun N => Exists fun y => N <= j * itB n (pe Q n) W (maxR I + 17) /\
        Runs (IterO Q I) N (hH Q) R (hH Q) y /\ forall i, y i = ist (iterL (stepI Q I n) j x) n (pe Q n) 0 i
  | 0, _, R, hR, _ => Exists.intro 0 (Exists.intro R (And.intro (Nat.zero_le _) (And.intro (runs_zero _ _ R) hR)))
  | j + 1, x, R, hR, hx => by
    have ⟨N1, y1, h1⟩ := it_round Q I P n W hmW j x hx R hR
    have ⟨N2, y2, h2⟩ := it_loop Q I P n W hmW j (stepI Q I n x) y1 h1.2.2
      (Nat.le_trans (Found.Owf186.olen I (pe Q n) _) hmW)
    refine Exists.intro (N1 + N2) (Exists.intro y2 (And.intro ?_ (And.intro (runs_seq _ _ _ _ _ _ R y1 y2 h1.2.1 h2.2.1) h2.2.2)))
    refine Nat.le_trans (Nat.add_le_add h1.1 h2.1) (Nat.le_of_eq ?_)
    generalize itB n (pe Q n) W (maxR I + 17) = B
    lib_nat

/-- The cost of the whole stage. -/
def itT (n j X W E B : Nat) : Nat :=
  (4 * n + 2) + (4 * j + 2) + (3 * X + 1) + E + j * B + 1 + (3 * W + 1)

/-- The whole stage. -/
theorem it_res (Q : PE) (I : List Ins) (n j W : Nat) (x : List Bool) (hx : x.length <= W) (hmW : pe Q n <= W) (t : Nat)
    (ht : itT n j x.length W (Found.Pnp36.ecost Q n) (itB n (pe Q n) W (maxR I + 17)) <= t) :
    resRM (IterO Q I) t (enc (tr n) (enc (tr j) x)) = some (iterL (stepI Q I n) j x) := by
  have P := parts Q I
  let prog := IterO Q I
  let m := pe Q n
  let X0 := inpR (enc (tr n) (enc (tr j) x))
  have u0 := unR prog 0 2 P.p0 rfl (tr n) (enc (tr j) x) X0 (inpR_13 _)
  let U1 := Found.Pnp71.unOut 13 2 X0 (tr n) (enc (tr j) x)
  have u1 := unR prog 7 4 P.p7 rfl (tr j) x U1 (uo_S 13 2 rfl X0 _ _)
  let U2 := Found.Pnp71.unOut 13 4 U1 (tr j) x
  have z2 : forall i, Nat.beq i 2 = false -> Nat.beq i 4 = false -> Nat.beq i 13 = false -> U2 i = [] :=
    fun i a b c => (uo_o 13 4 i b c U1 _ _).trans ((uo_o 13 2 i a c X0 _ _).trans (inp_other _ i c))
  have ⟨M1, hM1⟩ := mvR prog 14 13 1 P.p14 rfl x U2 (uo_S 13 4 rfl U1 _ _) (z2 1 rfl rfl rfl)
  have m2 : M1 2 = tr n := (hM1.2.2.2 2 rfl rfl).trans ((uo_o 13 4 2 rfl rfl U1 _ _).trans ((uo_X 13 2 X0 _ _).trans
    ((congrArg (revApp (tr n)) (inp_other _ 2 rfl)).trans (revApp_tr n))))
  have m4 : M1 4 = tr j := (hM1.2.2.2 4 rfl rfl).trans ((uo_X 13 4 U1 _ _).trans
    ((congrArg (revApp (tr j)) ((uo_o 13 2 4 rfl rfl X0 _ _).trans (inp_other _ 4 rfl))).trans (revApp_tr j)))
  have zM : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 4 = false -> M1 i = [] := by
    intro i a b c
    cases e : Nat.beq i 13 with
    | true => rw [Found.Pnp2.beq_eq i 13 e]; exact hM1.2.2.1
    | false => exact (hM1.2.2.2 i e a).trans (z2 i b c e)
  have hpre : Found.Pnp36.Pre 6 2 n 20 M1 :=
    And.intro (zM 6 rfl rfl rfl) (And.intro m2 (fun i hi => zM i (beq_gt i 1 (Nat.lt_of_lt_of_le (Nat.le_add_left 2 18) hi))
      (beq_gt i 2 (Nat.lt_of_lt_of_le (Nat.le_add_left 3 17) hi)) (beq_gt i 4 (Nat.lt_of_lt_of_le (Nat.le_add_left 5 15) hi))))
  have c3 := Found.Pnp36.comp_run 6 2 prog n rfl Q 3 20 19 M1 P.p19 hpre
    (Nat.le_add_right 4 16) (Nat.le_add_right 7 13) (Nat.le_add_right 3 17) rfl rfl
  rw [zM 3 rfl rfl rfl, app_nil'] at c3
  let S0 := upd M1 3 (tr m)
  have hS0 : forall i, S0 i = ist x n m j i := by
    refine ist_of S0 x n m j ?_ ?_ (upd_same M1 3 _) ?_ ?_
    · exact (upd_other M1 3 1 _ rfl).trans hM1.2.1
    · exact (upd_other M1 3 2 _ rfl).trans m2
    · exact (upd_other M1 3 4 _ rfl).trans m4
    · intro i a b c d
      exact (upd_other M1 3 i _ c).trans (zM i a b d)
  have ⟨N, Y, hY⟩ := it_loop Q I P n W hmW j x S0 hS0 hx
  let xf := iterL (stepI Q I n) j x
  have y4 : Y 4 = [] := hY.2.2 4
  have e5 := run1_pop_nil prog (hH Q) 4 (oA Q I + 6) (hH Q + 1) (hH Q + 1) P.pH Y y4
  have ⟨Z, hZ⟩ := mvR prog (oA Q I + 6) 1 16 P.pX rfl (revApp xf []) Y (hY.2.2 1) (hY.2.2 16)
  have all := runs_seq prog _ _ _ _ _ X0 Y Z (runs_seq prog _ _ _ _ _ X0 Y Y (runs_seq prog _ _ _ _ _ X0 S0 Y
    (runs_seq prog _ _ _ _ _ X0 M1 S0 (runs_seq prog _ _ _ _ _ X0 U2 M1 (runs_seq prog _ _ _ _ _ X0 U1 U2 u0 u1)
      hM1.1) c3) hY.2.1) e5) hZ.1
  rw [← P.len] at all
  rw [res_of_runs prog _ t _ _ all ?_, hZ.2.1, rev_rev]
  refine Nat.le_trans ?_ ht
  rw [tr_len, tr_len, len_revApp_nil]
  have hxf : xf.length <= W := iter_len Q I n W hmW j x hx
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hY.1 _) 1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hxf) 1)

end Found.Owf215

#print axioms Found.Owf215.ist_of
#print axioms Found.Owf215.ist_at
#print axioms Found.Owf215.lenI_app
#print axioms Found.Owf215.callB_mono
#print axioms Found.Owf215.parts
#print axioms Found.Owf215.runs_zero
#print axioms Found.Owf215.beq20
#print axioms Found.Owf215.it_round
#print axioms Found.Owf215.iter_len
#print axioms Found.Owf215.it_loop
#print axioms Found.Owf215.it_res
