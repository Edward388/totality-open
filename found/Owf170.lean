/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 170. found/Owf170 -- a clocked call that hands back its output and cleans up
  (T332L, the Goldreich--Levin law, 3).

  At address o: the clocked block of I relocated to registers from s on, with a timeout exit
  (Owf162.blkF); on success the output (register 16 + s) is moved twice (through T) into U;
  both ways then reach the clearing of the counter C and of the registers s, ..., s + maxR I + 16
  (Owf169).  Afterwards U holds the output of I at m steps (or [] when I has not ended), every
  register from s on and the counter are empty, and the other registers below s are kept.
    * stageF_none2: Owf162.stageF_none, also giving the registers from s + maxR I + 17 on;
    * clear_tail: the clearing step;
    * call_out: the call, within callB |y| m (maxR I + 17) steps.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf169

namespace Found.Owf170

open Found.Pnp20 (Ins Cfg upd selR nthI run upd_same upd_other move revApp beq_refl')
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp38 (runs_len_le)
open Found.Pnp56 (beq_lt beq_gt beq_add_r)
open Found.Pnp59 (inpR)
open Found.Pnp67 (relocP Rel run_reloc)
open Found.Pnp70 (run1_jmp nsym)
open Found.Owf4 (resRM)
open Found.Owf125 (rev_rev)
open Found.Owf126 (onesC Agree)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub untouched res_none_pc)
open Found.Owf147 (len_revApp_nil)
open Found.Owf148 (mvR)
open Found.Owf162 (blkF ckF_of fwd_loopF2 stageF_some)
open Found.Owf163 (allNe memB allNe_mem)
open Found.Owf169 (clrA clrC clrC_eq clr_run rng rng_len rng_mem rng_lt rng_ge)

def optL : Option (List Bool) -> List Bool
  | none => []
  | some z => z

theorem stageF_none2 (prog : List Ins) (o C s F : Nat) (I : List Ins) (hCs : C < s)
    (hsub : Sub prog o (blkF o C (relocP s I).length F 0 (relocP s I)))
    (m : Nat) (y : List Bool) (R : Nat -> List Bool) (hR : forall i, R (i + s) = inpR y i) (hC : R C = onesC m)
    (hn : resRM I m y = none) :
    Exists fun N => Exists fun R' => N <= m + m + 2 /\ Runs prog N o R F R' /\
      (forall i, i < s -> Nat.beq i C = false -> R' i = R i) /\
      (forall i, maxR I + 17 <= i -> R' (i + s) = []) := by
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
        have rr := run_reloc s I k (Cfg.mk 0 (inpR y)) (Cfg.mk 0 R) R rfl rel0
        refine Exists.intro (N + 1) (Exists.intro y' (And.intro (Nat.add_le_add_right hk.1 1)
          (And.intro (runs_seq prog N 1 _ _ _ R y' y' hk.2.1 j) (And.intro ?_ ?_))))
        · intro i hi hb
          rw [hk.2.2 i hb]
          exact rr.2.2 i hi
        · intro i hi
          have b : Nat.beq (i + s) C = false :=
            beq_gt _ C (Nat.lt_of_lt_of_le hCs (Nat.le_add_left s i))
          rw [hk.2.2 (i + s) b, rr.2.1 i]
          have l : maxR I < i := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 16)) hi
          rw [untouched I i l k]
          show selR (Nat.beq i 13) y [] = []
          rw [beq_gt i 13 (Nat.lt_of_lt_of_le (Nat.le_add_right 14 3)
            (Nat.le_trans (Nat.le_add_left 17 (maxR I)) hi))]
          rfl

theorem inp_len (y : List Bool) (d : Nat) : (inpR y d).length <= y.length := by
  show (selR (Nat.beq d 13) y []).length <= y.length
  cases Nat.beq d 13 with
  | true => exact Nat.le_refl _
  | false => exact Nat.zero_le _

theorem move_le (x y : Nat -> List Bool) (r t : Nat) (hr : y r = [])
    (ho : forall i, Nat.beq i r = false -> Nat.beq i t = false -> y i = x i) :
    forall i, Nat.beq i t = false -> (y i).length <= (x i).length := by
  intro i ht
  cases e : Nat.beq i r with
  | true =>
    rw [Nat.eq_of_beq_eq_true e, hr]
    exact Nat.zero_le _
  | false => rw [ho i e ht]; exact Nat.le_refl _

theorem clear_tail (prog : List Ins) (J C s K M : Nat) (hCs : C < s)
    (hc : Sub prog J (clrA J (C :: rng s K))) (x : Nat -> List Bool)
    (hK : forall d, K <= d -> x (d + s) = [])
    (hM : forall d, (x (d + s)).length <= M) (hMC : (x C).length <= M) :
    Exists fun N => Exists fun y => N <= (M + 1) * (K + 1) /\ Runs prog N J x (J + (K + 1)) y /\
      (forall d, y (d + s) = []) /\ y C = [] /\ (forall i, i < s -> Nat.beq i C = false -> y i = x i) := by
  have hb : forall r, memB r (C :: rng s K) = true -> (x r).length <= M := by
    intro r hr
    cases e : Nat.beq r C with
    | true => rw [Nat.eq_of_beq_eq_true e]; exact hMC
    | false =>
      have hr' : cond (Nat.beq r C) true (memB r (rng s K)) = true := hr
      rw [e] at hr'
      cases Nat.lt_or_ge r s with
      | inl hlt =>
        have a := allNe_mem r r (rng s K) hr' (rng_lt r K s hlt)
        rw [beq_refl'] at a
        exact absurd a (fun e' => Bool.noConfusion e')
      | inr hge =>
        cases Found.Pnp85.le_dest hge with
        | intro d hd =>
          rw [<- hd, Nat.add_comm s d]
          exact hM d
  cases clr_run prog M (C :: rng s K) J x hc hb with
  | intro N hN =>
    cases hN with
    | intro y hy =>
      have hl : (C :: rng s K).length = K + 1 := congrArg Nat.succ (rng_len s K)
      have r := hy.2.1
      rw [hl] at r
      refine Exists.intro N (Exists.intro y (And.intro ?_ (And.intro r (And.intro ?_ (And.intro ?_ ?_)))))
      · have a := hy.1
        rw [clrC_eq, hl] at a
        exact a
      · intro d
        have bC : Nat.beq (d + s) C = false := beq_gt _ C (Nat.lt_of_lt_of_le hCs (Nat.le_add_left s d))
        cases Nat.lt_or_ge d K with
        | inl hlt =>
          apply hy.2.2.1
          show cond (Nat.beq (d + s) C) true (memB (d + s) (rng s K)) = true
          rw [bC, Nat.add_comm d s]
          exact rng_mem K s d hlt
        | inr hge =>
          have a : allNe (d + s) (C :: rng s K) = true := by
            show cond (Nat.beq (d + s) C) false (allNe (d + s) (rng s K)) = true
            rw [bC]
            apply rng_ge (d + s) K s
            rw [Nat.add_comm d s]
            exact Nat.add_le_add_left hge s
          rw [hy.2.2.2 _ a]
          exact hK d hge
      · apply hy.2.2.1
        show cond (Nat.beq C C) true (memB C (rng s K)) = true
        rw [beq_refl']
        rfl
      · intro i hi hiC
        apply hy.2.2.2
        show cond (Nat.beq i C) false (allNe i (rng s K)) = true
        rw [hiC]
        exact rng_lt i K s hi

def e1 (o s : Nat) (I : List Ins) : Nat := o + ((relocP s I).length + (relocP s I).length) + 2

def callB (Y m K : Nat) : Nat :=
  (m + m + 2) + ((3 * m + 1) + (3 * m + 1)) + (Y + m + (m + m + 2) + 1) * (K + 1)

theorem le_M (Y m N1 a : Nat) (h : N1 <= m + m + 2) (ha : a <= Y + N1) : a <= Y + m + (m + m + 2) :=
  Nat.le_trans ha (Nat.le_trans (Nat.add_le_add_left h Y) (Nat.add_le_add_right (Nat.le_add_right Y m) _))

theorem le_MC (Y m N1 a : Nat) (h : N1 <= m + m + 2) (ha : a <= m + N1) : a <= Y + m + (m + m + 2) :=
  Nat.le_trans ha (Nat.le_trans (Nat.add_le_add_left h m) (Nat.add_le_add_right (Nat.le_add_left m Y) _))

theorem call_out (prog : List Ins) (o C s T U : Nat) (I : List Ins)
    (hCs : C < s) (hTs : T < s) (hUs : U < s)
    (hCT : Nat.beq C T = false) (hCU : Nat.beq C U = false) (hTU : Nat.beq T U = false)
    (hb : Sub prog o (blkF o C (relocP s I).length (e1 o s I + 10) 0 (relocP s I)))
    (hm1 : Frag prog (e1 o s I) (move (16 + s) T))
    (hm2 : Frag prog (e1 o s I + 5) (move T U))
    (hc : Sub prog (e1 o s I + 10) (clrA (e1 o s I + 10) (C :: rng s (maxR I + 17))))
    (m : Nat) (y : List Bool) (R : Nat -> List Bool) (hR : forall i, R (i + s) = inpR y i) (hC : R C = onesC m)
    (hT : R T = []) (hU : R U = []) :
    Exists fun N => Exists fun R' => N <= callB y.length m (maxR I + 17) /\
      Runs prog N o R (e1 o s I + 10 + (maxR I + 17 + 1)) R' /\
      R' U = optL (resRM I m y) /\ (forall d, R' (d + s) = []) /\ R' C = [] /\
      (forall i, i < s -> Nat.beq i C = false -> Nat.beq i U = false -> R' i = R i) := by
  have hTC : Nat.beq T C = false := nsym C T hCT
  have hUC : Nat.beq U C = false := nsym C U hCU
  have hUT : Nat.beq U T = false := nsym T U hTU
  have hRlen : forall d, (R (d + s)).length <= y.length := fun d => by rw [hR d]; exact inp_len y d
  cases e : resRM I m y with
  | none =>
    cases stageF_none2 prog o C s (e1 o s I + 10) I hCs hb m y R hR hC e with
    | intro N1 hN1 =>
      cases hN1 with
      | intro R1 h1 =>
        have hK : forall d, maxR I + 17 <= d -> R1 (d + s) = [] := h1.2.2.2
        have hM : forall d, (R1 (d + s)).length <= y.length + m + (m + m + 2) := fun d =>
          le_M y.length m N1 _ h1.1 (Nat.le_trans (runs_len_le prog _ _ _ R R1 h1.2.1 (d + s))
            (Nat.add_le_add_right (hRlen d) N1))
        have hMC : (R1 C).length <= y.length + m + (m + m + 2) := by
          have a := runs_len_le prog _ _ _ R R1 h1.2.1 C
          rw [hC, Found.Owf127.ones_len] at a
          exact le_MC y.length m N1 _ h1.1 a
        cases clear_tail prog (e1 o s I + 10) C s (maxR I + 17) _ hCs hc R1 hK hM hMC with
        | intro N4 hN4 =>
          cases hN4 with
          | intro R4 h4 =>
            refine Exists.intro (N1 + N4) (Exists.intro R4 (And.intro ?_ (And.intro
              (runs_seq prog N1 N4 _ _ _ R R1 R4 h1.2.1 h4.2.1) (And.intro ?_ (And.intro h4.2.2.1
                (And.intro h4.2.2.2.1 ?_))))))
            · exact Nat.add_le_add (Nat.le_trans h1.1 (Nat.le_add_right _ _)) h4.1
            · rw [h4.2.2.2.2 U hUs hUC, h1.2.2.1 U hUs hUC, hU]
              rfl
            · intro i hi hiC _
              rw [h4.2.2.2.2 i hi hiC]
              exact h1.2.2.1 i hi hiC
  | some z =>
    have hzl : z.length <= m := Found.Owf124.res_len I m y z e
    cases stageF_some prog o C s (e1 o s I + 10) I hCs hb m y z R hR hC e with
    | intro N1 hN1 =>
      cases hN1 with
      | intro R1 h1 =>
        have hT1 : R1 T = [] := (h1.2.2.2.1 T hTs hTC).trans hT
        have b16T : Nat.beq (16 + s) T = false :=
          beq_gt _ T (Nat.lt_of_lt_of_le hTs (Nat.le_add_left s 16))
        cases mvR prog (e1 o s I) (16 + s) T hm1 b16T z R1 h1.2.2.1 hT1 with
        | intro R2 h2 =>
          have bU16 : Nat.beq U (16 + s) = false :=
            beq_lt U _ (Nat.lt_of_lt_of_le hUs (Nat.le_add_left s 16))
          have hU2 : R2 U = [] := by
            rw [h2.2.2.2 U bU16 hUT, h1.2.2.2.1 U hUs hUC, hU]
          cases mvR prog (e1 o s I + 5) T U hm2 hTU (revApp z []) R2 h2.2.1 hU2 with
          | intro R3 h3 =>
            have k23 : forall i, Nat.beq i T = false -> Nat.beq i U = false -> R3 i = R2 i := h3.2.2.2
            have hK : forall d, maxR I + 17 <= d -> R3 (d + s) = [] := by
              intro d hd
              have bT : Nat.beq (d + s) T = false := beq_gt _ T (Nat.lt_of_lt_of_le hTs (Nat.le_add_left s d))
              have bU : Nat.beq (d + s) U = false := beq_gt _ U (Nat.lt_of_lt_of_le hUs (Nat.le_add_left s d))
              have b16 : Nat.beq (d + s) (16 + s) = false := by
                rw [beq_add_r]
                exact beq_gt d 16 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 0))
                  (Nat.le_trans (Nat.le_add_left 17 (maxR I)) hd))
              rw [k23 _ bT bU, h2.2.2.2 _ b16 bT]
              exact h1.2.2.2.2 d hd
            have hM : forall d, (R3 (d + s)).length <= y.length + m + (m + m + 2) := by
              intro d
              have bT : Nat.beq (d + s) T = false := beq_gt _ T (Nat.lt_of_lt_of_le hTs (Nat.le_add_left s d))
              have bU : Nat.beq (d + s) U = false := beq_gt _ U (Nat.lt_of_lt_of_le hUs (Nat.le_add_left s d))
              rw [k23 _ bT bU]
              refine Nat.le_trans (move_le R1 R2 (16 + s) T h2.2.2.1 h2.2.2.2 (d + s) bT) ?_
              exact le_M y.length m N1 _ (Nat.le_trans h1.1 (Nat.le_succ _))
                (Nat.le_trans (runs_len_le prog _ _ _ R R1 h1.2.1 (d + s)) (Nat.add_le_add_right (hRlen d) N1))
            have bC16 : Nat.beq C (16 + s) = false := beq_lt C _ (Nat.lt_of_lt_of_le hCs (Nat.le_add_left s 16))
            have hC3 : R3 C = R1 C := (k23 C hCT hCU).trans (h2.2.2.2 C bC16 hCT)
            have hMC : (R3 C).length <= y.length + m + (m + m + 2) := by
              have a := runs_len_le prog _ _ _ R R1 h1.2.1 C
              rw [hC, Found.Owf127.ones_len] at a
              rw [hC3]
              exact le_MC y.length m N1 _ (Nat.le_trans h1.1 (Nat.le_succ _)) a
            have e10 : e1 o s I + 5 + 5 = e1 o s I + 10 := rfl
            have r3 := h3.1
            rw [e10] at r3
            cases clear_tail prog (e1 o s I + 10) C s (maxR I + 17) _ hCs hc R3 hK hM hMC with
            | intro N4 hN4 =>
              cases hN4 with
              | intro R4 h4 =>
                refine Exists.intro (N1 + (3 * z.length + 1) + (3 * (revApp z []).length + 1) + N4)
                  (Exists.intro R4 (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro h4.2.2.1
                    (And.intro h4.2.2.2.1 ?_))))))
                · rw [len_revApp_nil]
                  have m3 : 3 * z.length + 1 <= 3 * m + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hzl) 1
                  have a : N1 + (3 * z.length + 1) + (3 * z.length + 1) <= (m + m + 2) + ((3 * m + 1) + (3 * m + 1)) := by
                    rw [Nat.add_assoc]
                    exact Nat.add_le_add (Nat.le_trans h1.1 (Nat.le_succ _)) (Nat.add_le_add m3 m3)
                  exact Nat.add_le_add a h4.1
                · exact runs_seq prog _ N4 _ _ _ R R3 R4
                    (runs_seq prog _ _ _ _ _ R R2 R3 (runs_seq prog _ _ _ _ _ R R1 R2 h1.2.1 h2.1) r3) h4.2.1
                · rw [h4.2.2.2.2 U hUs hUC, h3.2.1, rev_rev]
                  rfl
                · intro i hi hiC hiU
                  rw [h4.2.2.2.2 i hi hiC]
                  cases eT : Nat.beq i T with
                  | true =>
                    rw [Nat.eq_of_beq_eq_true eT, h3.2.2.1, hT]
                  | false =>
                    have bi16 : Nat.beq i (16 + s) = false := beq_lt i _ (Nat.lt_of_lt_of_le hi (Nat.le_add_left s 16))
                    rw [k23 i eT hiU, h2.2.2.2 i bi16 eT]
                    exact h1.2.2.2.1 i hi hiC

end Found.Owf170

#print axioms Found.Owf170.stageF_none2
#print axioms Found.Owf170.inp_len
#print axioms Found.Owf170.move_le
#print axioms Found.Owf170.clear_tail
#print axioms Found.Owf170.le_M
#print axioms Found.Owf170.le_MC
#print axioms Found.Owf170.call_out
