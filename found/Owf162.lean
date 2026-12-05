/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 162. found/Owf162 -- one clocked relocated stage with a timeout exit (T332L, the
  clock tool with a timeout exit, 2).

  blkF o C L F is Owf127.blk with the loop instruction replaced by a jump to F.
    * fwd_loopF2: Owf161.fwd_loopF which also gives the registers at the loop (they agree,
      off the counter, with those of I after some number of steps);
    * nth_blkF_ins, nth_blkF_end, blkF_len, ckF_of: the layout;
    * stageF_some: if I ends on y after m steps with output z, the block reaches its exit
      within 2m + 1 steps (as Owf129.stage_some);
    * stageF_none: if I has not ended on y after m steps, the block reaches F within 2m + 2
      steps, registers below s other than the counter unchanged.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf161

namespace Found.Owf162

open Found.Pnp20 (Ins Cfg upd selR nthI step exec popTo run run_eqv run_add upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp59 (inpR)
open Found.Pnp67 (relocI relocP Rel run_reloc)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons)
open Found.Owf4 (resRM selOL)
open Found.Owf126 (onesC tg ckI regOk Agree tg_le tg_gt nth_some)
open Found.Owf127 (two_succ regI maxR le_maxR)
open Found.Owf129 (Sub untouched res_none_pc)
open Found.Owf161 (CkF sim1F fwdF)

theorem fwd_loopF2 (prog : List Ins) (o C : Nat) (I : List Ins) (X : Nat) (hc : CkF prog o C I X) :
    forall m pc x y, pc <= I.length -> Agree C x y -> y C = onesC m ->
      (forall n, n <= m -> (run I n (Cfg.mk pc x)).pc = I.length -> False) ->
      Exists fun N => Exists fun y' => Exists fun k => N <= m + m + 1 /\
        Runs prog N (o + (pc + pc)) y (o + (I.length + I.length) + 1) y' /\ Agree C (run I k (Cfg.mk pc x)).regs y' := by
  intro m
  induction m with
  | zero =>
    intro pc x y hpc ha hy hn
    cases Nat.lt_or_ge pc I.length with
    | inr hge => exact absurd (Nat.le_antisymm hpc hge) (fun e => hn 0 (Nat.le_refl 0) e)
    | inl hlt =>
      cases nth_some I pc hlt with
      | intro ins h =>
        exact Exists.intro 1 (Exists.intro y (Exists.intro 0 (And.intro (Nat.le_refl 1) (And.intro
          (run1_pop_nil prog (o + (pc + pc)) C _ _ _ (hc.ins pc ins h).1 y hy) ha))))
  | succ m ih =>
    intro pc x y hpc ha hy hn
    cases Nat.lt_or_ge pc I.length with
    | inr hge => exact absurd (Nat.le_antisymm hpc hge) (fun e => hn 0 (Nat.zero_le _) e)
    | inl hlt =>
      cases nth_some I pc hlt with
      | intro ins h =>
        cases sim1F prog o C I X hc pc ins h hlt x y ha (onesC m) hy with
        | intro y1 hy1 =>
          cases Nat.lt_or_ge I.length (step I (Cfg.mk pc x)).pc with
          | inl hgt =>
            have r1 := hy1.1
            rw [tg_gt o I.length _ hgt] at r1
            refine Exists.intro 2 (Exists.intro y1 (Exists.intro 1 (And.intro ?_ (And.intro r1 hy1.2.1))))
            have e : m + 1 + (m + 1) + 1 = 2 + (m + m + 1) := by lib_nat
            rw [e]
            exact Nat.le_add_right 2 _
          | inr hle =>
            have r1 := hy1.1
            rw [tg_le o I.length _ hle] at r1
            cases ih (step I (Cfg.mk pc x)).pc (step I (Cfg.mk pc x)).regs y1 hle hy1.2.1 hy1.2.2
                (fun n hnm e => hn (n + 1) (Nat.succ_le_succ hnm) e) with
            | intro N hN =>
              cases hN with
              | intro y' hy' =>
                cases hy' with
                | intro k hk =>
                  refine Exists.intro (2 + N) (Exists.intro y' (Exists.intro (k + 1) (And.intro ?_
                    (And.intro (runs_seq prog 2 N _ _ _ y y1 y' r1 hk.2.1) hk.2.2))))
                  have e : m + 1 + (m + 1) + 1 = 2 + (m + m + 1) := by lib_nat
                  rw [e]
                  exact Nat.add_le_add_left hk.1 2

def blkF (o C L F : Nat) : Nat -> List Ins -> List Ins
  | _, [] => [.jmp (o + (L + L) + 2), .jmp F]
  | j, i :: p => .pop C (o + (L + L) + 1) (o + (j + j) + 1) (o + (j + j) + 1) :: ckI o L i :: blkF o C L F (j + 1) p

theorem nth_blkF_ins (o C L F : Nat) : forall (p : List Ins) (j i : Nat) (ins : Ins), nthI p i = some ins ->
    nthI (blkF o C L F j p) (i + i) = some (.pop C (o + (L + L) + 1) (o + ((j + i) + (j + i)) + 1) (o + ((j + i) + (j + i)) + 1)) /\
    nthI (blkF o C L F j p) (i + i + 1) = some (ckI o L ins)
  | [], _, _, _, h => by cases h
  | a :: p, j, 0, ins, h => by
    have h' : some a = some ins := h
    cases h'
    exact And.intro rfl rfl
  | a :: p, j, i + 1, ins, h => by
    have ih := nth_blkF_ins o C L F p (j + 1) i ins h
    have e : j + 1 + i = j + (i + 1) := by lib_nat
    rw [e] at ih
    rw [two_succ i]
    exact ih

theorem nth_blkF_end (o C L F : Nat) : forall (p : List Ins) (j : Nat),
    nthI (blkF o C L F j p) (p.length + p.length) = some (.jmp (o + (L + L) + 2)) /\
    nthI (blkF o C L F j p) (p.length + p.length + 1) = some (.jmp F)
  | [], _ => And.intro rfl rfl
  | _ :: p, j => by
    have ih := nth_blkF_end o C L F p (j + 1)
    show nthI (blkF o C L F j (_ :: p)) ((p.length + 1) + (p.length + 1)) = _ /\
      nthI (blkF o C L F j (_ :: p)) ((p.length + 1) + (p.length + 1) + 1) = _
    rw [two_succ p.length]
    exact ih

theorem blkF_len (o C L F : Nat) : forall (p : List Ins) (j : Nat), (blkF o C L F j p).length = p.length + p.length + 2
  | [], _ => rfl
  | _ :: p, j => by
    show (blkF o C L F (j + 1) p).length + 1 + 1 = (p.length + 1) + (p.length + 1) + 2
    rw [blkF_len o C L F p (j + 1), two_succ p.length]

theorem ckF_of (prog : List Ins) (o C s F : Nat) (I : List Ins) (hCs : C < s)
    (hsub : Sub prog o (blkF o C (relocP s I).length F 0 (relocP s I))) :
    CkF prog o C (relocP s I) (o + ((relocP s I).length + (relocP s I).length) + 2) /\
      nthI prog (o + ((relocP s I).length + (relocP s I).length) + 1) = some (.jmp F) := by
  have en := nth_blkF_end o C (relocP s I).length F (relocP s I) 0
  refine And.intro (CkF.mk ?_ (hsub _ _ en.1) ?_) (hsub _ _ en.2)
  · intro i ins h
    have a := nth_blkF_ins o C (relocP s I).length F (relocP s I) 0 i ins h
    rw [Nat.zero_add] at a
    exact And.intro (hsub _ _ a.1) (hsub _ _ a.2)
  · intro i ins h
    rw [Found.Pnp67.nthI_reloc] at h
    cases h0 : nthI I i with
    | none => rw [h0] at h; cases h
    | some ins0 =>
      rw [h0] at h
      have h' : some (relocI s ins0) = some ins := h
      cases h'
      have l : C < regI ins0 + s := Nat.lt_of_lt_of_le hCs (Nat.le_add_left s _)
      cases ins0 with
      | push r b => exact Found.Pnp56.beq_gt (r + s) C l
      | pop r e z w => exact Found.Pnp56.beq_gt (r + s) C l
      | jmp _ => exact True.intro

theorem stageF_some (prog : List Ins) (o C s F : Nat) (I : List Ins) (hCs : C < s)
    (hsub : Sub prog o (blkF o C (relocP s I).length F 0 (relocP s I)))
    (m : Nat) (y z : List Bool) (R : Nat -> List Bool) (hR : forall i, R (i + s) = inpR y i) (hC : R C = onesC m)
    (hz : resRM I m y = some z) :
    Exists fun N => Exists fun R' => N <= m + m + 1 /\
      Runs prog N o R (o + ((relocP s I).length + (relocP s I).length) + 2) R' /\
      R' (16 + s) = z /\ (forall i, i < s -> Nat.beq i C = false -> R' i = R i) /\
      (forall i, maxR I + 17 <= i -> R' (i + s) = []) := by
  have hc := Found.Owf124.res_cases I m y z hz
  have rel0 : Rel s (inpR y) R R := And.intro hR (fun _ _ => rfl)
  have rr := run_reloc s I m (Cfg.mk 0 (inpR y)) (Cfg.mk 0 R) R rfl rel0
  have hpc : (run (relocP s I) m (Cfg.mk 0 R)).pc = (relocP s I).length := by
    rw [rr.1, hc.1, Found.Pnp69.relocP_len]
  cases fwdF prog o C (relocP s I) _ (ckF_of prog o C s F I hCs hsub).1 m 0 R R 0 (Nat.zero_le _)
      (fun _ _ => rfl) hC hpc with
  | intro N hN =>
    cases hN with
    | intro R' hR' =>
      refine Exists.intro N (Exists.intro R' (And.intro hR'.1 (And.intro hR'.2.1 (And.intro ?_ (And.intro ?_ ?_)))))
      · have b : Nat.beq (16 + s) C = false :=
          Found.Pnp56.beq_gt _ C (Nat.lt_of_lt_of_le hCs (Nat.le_add_left s 16))
        rw [hR'.2.2 (16 + s) b, Nat.add_comm 16 s]
        have e := rr.2.1 16
        rw [Nat.add_comm 16 s] at e
        rw [e, hc.2]
      · intro i hi hb
        rw [hR'.2.2 i hb]
        exact rr.2.2 i hi
      · intro i hi
        have b : Nat.beq (i + s) C = false :=
          Found.Pnp56.beq_gt _ C (Nat.lt_of_lt_of_le hCs (Nat.le_add_left s i))
        rw [hR'.2.2 (i + s) b, rr.2.1 i]
        have l : maxR I < i := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 16)) hi
        rw [untouched I i l m]
        show selR (Nat.beq i 13) y [] = []
        rw [Found.Pnp56.beq_gt i 13 (Nat.lt_of_lt_of_le (Nat.le_add_right 14 3)
          (Nat.le_trans (Nat.le_add_left 17 (maxR I)) hi))]
        rfl

theorem stageF_none (prog : List Ins) (o C s F : Nat) (I : List Ins) (hCs : C < s)
    (hsub : Sub prog o (blkF o C (relocP s I).length F 0 (relocP s I)))
    (m : Nat) (y : List Bool) (R : Nat -> List Bool) (hR : forall i, R (i + s) = inpR y i) (hC : R C = onesC m)
    (hn : resRM I m y = none) :
    Exists fun N => Exists fun R' => N <= m + m + 2 /\ Runs prog N o R F R' /\
      (forall i, i < s -> Nat.beq i C = false -> R' i = R i) := by
  have rel0 : Rel s (inpR y) R R := And.intro hR (fun _ _ => rfl)
  have hn' : forall n, n <= m -> (run (relocP s I) n (Cfg.mk 0 R)).pc = (relocP s I).length -> False := by
    intro n hnm e
    have rr := run_reloc s I n (Cfg.mk 0 (inpR y)) (Cfg.mk 0 R) R rfl rel0
    rw [rr.1, Found.Pnp69.relocP_len] at e
    exact res_none_pc I m y hn n hnm e
  have ck := ckF_of prog o C s F I hCs hsub
  cases fwd_loopF2 prog o C (relocP s I) _ ck.1 m 0 R R (Nat.zero_le _) (fun _ _ => rfl) hC hn' with
  | intro N hN =>
    cases hN with
    | intro y' hy' =>
      cases hy' with
      | intro k hk =>
        have j := run1_jmp prog _ F ck.2 y'
        refine Exists.intro (N + 1) (Exists.intro y' (And.intro (Nat.add_le_add_right hk.1 1)
          (And.intro (runs_seq prog N 1 _ _ _ R y' y' hk.2.1 j) ?_)))
        intro i hi hb
        rw [hk.2.2 i hb]
        have rr := run_reloc s I k (Cfg.mk 0 (inpR y)) (Cfg.mk 0 R) R rfl rel0
        exact rr.2.2 i hi

end Found.Owf162

#print axioms Found.Owf162.fwd_loopF2
#print axioms Found.Owf162.nth_blkF_ins
#print axioms Found.Owf162.nth_blkF_end
#print axioms Found.Owf162.blkF_len
#print axioms Found.Owf162.ckF_of
#print axioms Found.Owf162.stageF_some
#print axioms Found.Owf162.stageF_none
