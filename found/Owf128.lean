/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 128. found/Owf128 -- the clocked block with an arbitrary exit (T332L, the clock
  tool, 3).

  The instrumented copy of I (Owf126) inside a larger program whose block exit at o + 2|I|
  jumps to an arbitrary X (CkB: no end condition).  Proved:
    * sim1B, fwdB: as Owf126 sim1 and fwd, with exit X;
    * loop_stayB, fwd_loop: if I does not end within m steps and C holds m ticks, the block
      reaches its loop o + 2|I| + 1 within 2m + 1 steps and stays there;
    * never_end: a run that reaches a self-jump which is not the end of the program never ends
      (at no time is the counter at the end).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf127

namespace Found.Owf128

open Found.Pnp20 (Ins Cfg upd selR nthI step exec popTo run run_eqv run_add upd_same upd_other)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons bsel nsym)
open Found.Owf126 (onesC tg ckI regOk Agree tg_le tg_gt nth_some nth_none agree_upd agree_updC stuck)

structure CkB (prog : List Ins) (o C : Nat) (I : List Ins) (X : Nat) : Prop where
  ins : forall i ins, nthI I i = some ins ->
    nthI prog (o + (i + i)) = some (.pop C (o + (I.length + I.length) + 1) (o + (i + i) + 1) (o + (i + i) + 1)) /\
    nthI prog (o + (i + i) + 1) = some (ckI o I.length ins)
  fin : nthI prog (o + (I.length + I.length)) = some (.jmp X)
  lp : nthI prog (o + (I.length + I.length) + 1) = some (.jmp (o + (I.length + I.length) + 1))
  noC : forall i ins, nthI I i = some ins -> regOk C ins

theorem sim1B (prog : List Ins) (o C : Nat) (I : List Ins) (X : Nat) (hc : CkB prog o C I X) (pc : Nat) (ins : Ins)
    (h : nthI I pc = some ins) (hlt : pc < I.length) (x y : Nat -> List Bool) (ha : Agree C x y) (k : List Bool)
    (hy : y C = true :: k) :
    Exists fun y1 => Runs prog 2 (o + (pc + pc)) y (tg o I.length (step I (Cfg.mk pc x)).pc) y1 /\
      Agree C (step I (Cfg.mk pc x)).regs y1 /\ y1 C = k := by
  have a := hc.ins pc ins h
  have hok := hc.noC pc ins h
  have s1 := run1_pop_cons prog (o + (pc + pc)) C _ _ _ a.1 y true k hy
  have ha0 : Agree C x (upd y C k) := agree_updC C x y ha k
  have hC0 : upd y C k C = k := upd_same y C k
  have hs : step I (Cfg.mk pc x) = exec (Cfg.mk pc x) (some ins) := by
    show exec (Cfg.mk pc x) (nthI I pc) = _
    rw [h]
  rw [hs]
  cases ins with
  | push r b =>
    have hr : Nat.beq r C = false := hok
    have s2 := run1_push prog (o + (pc + pc) + 1) r b a.2 (upd y C k)
    refine Exists.intro (upd (upd y C k) r (b :: upd y C k r)) (And.intro ?_ (And.intro ?_ ?_))
    · have e : tg o I.length (pc + 1) = o + (pc + pc) + 1 + 1 := by
        rw [tg_le o I.length (pc + 1) hlt]
        lib_nat
      show Runs prog (1 + 1) (o + (pc + pc)) y (tg o I.length (pc + 1)) _
      rw [e]
      exact runs_seq prog 1 1 _ _ _ y _ _ s1 s2
    · show Agree C (upd x r (b :: x r)) (upd (upd y C k) r (b :: upd y C k r))
      rw [ha0 r hr]
      exact agree_upd C x _ ha0 r _
    · show upd (upd y C k) r (b :: upd y C k r) C = k
      rw [upd_other _ r C _ (nsym r C hr)]
      exact hC0
  | pop r e z w =>
    have hr : Nat.beq r C = false := hok
    show Exists fun y1 => Runs prog 2 (o + (pc + pc)) y (tg o I.length (popTo (Cfg.mk pc x) r e z w (x r)).pc) y1 /\
      Agree C (popTo (Cfg.mk pc x) r e z w (x r)).regs y1 /\ y1 C = k
    have exr : upd y C k r = x r := ha0 r hr
    cases hx : x r with
    | nil =>
      have s2 := run1_pop_nil prog (o + (pc + pc) + 1) r _ _ _ a.2 (upd y C k) (exr.trans hx)
      exact Exists.intro _ (And.intro (runs_seq prog 1 1 _ _ _ y _ _ s1 s2) (And.intro ha0 hC0))
    | cons b t =>
      have s2 := run1_pop_cons prog (o + (pc + pc) + 1) r _ _ _ a.2 (upd y C k) b t (exr.trans hx)
      have ag : Agree C (upd x r t) (upd (upd y C k) r t) := agree_upd C x _ ha0 r t
      have hc2 : upd (upd y C k) r t C = k := by rw [upd_other _ r C _ (nsym r C hr)]; exact hC0
      cases b with
      | false => exact Exists.intro _ (And.intro (runs_seq prog 1 1 _ _ _ y _ _ s1 s2) (And.intro ag hc2))
      | true => exact Exists.intro _ (And.intro (runs_seq prog 1 1 _ _ _ y _ _ s1 s2) (And.intro ag hc2))
  | jmp l =>
    have s2 := run1_jmp prog (o + (pc + pc) + 1) _ a.2 (upd y C k)
    exact Exists.intro _ (And.intro (runs_seq prog 1 1 _ _ _ y _ _ s1 s2) (And.intro ha0 hC0))

theorem fwdB (prog : List Ins) (o C : Nat) (I : List Ins) (X : Nat) (hc : CkB prog o C I X) :
    forall n pc x y m, pc <= I.length -> Agree C x y -> y C = onesC (n + m) ->
      (run I n (Cfg.mk pc x)).pc = I.length ->
      Exists fun N => Exists fun y' => N <= n + n + 1 /\
        Runs prog N (o + (pc + pc)) y X y' /\
        Agree C (run I n (Cfg.mk pc x)).regs y' := by
  intro n
  induction n with
  | zero =>
    intro pc x y m _ ha _ hr
    have e : pc = I.length := hr
    subst e
    exact Exists.intro 1 (Exists.intro y (And.intro (Nat.le_refl 1) (And.intro (run1_jmp prog _ _ hc.fin y) ha)))
  | succ n ih =>
    intro pc x y m hpc ha hy hr
    cases Nat.lt_or_ge pc I.length with
    | inr hge =>
      have e : pc = I.length := Nat.le_antisymm hpc hge
      subst e
      have st := Found.Pnp72.run_halt I (Cfg.mk I.length x) (Found.Pnp85.nthI_len I) (n + 1)
      rw [st]
      exact Exists.intro 1 (Exists.intro y (And.intro (Nat.succ_le_succ (Nat.zero_le _))
        (And.intro (run1_jmp prog _ _ hc.fin y) ha)))
    | inl hlt =>
      cases nth_some I pc hlt with
      | intro ins h =>
        have hy' : y C = true :: onesC (n + m) := by rw [hy, Found.Owf124.succ_add']; rfl
        cases sim1B prog o C I X hc pc ins h hlt x y ha _ hy' with
        | intro y1 hy1 =>
          cases Nat.lt_or_ge I.length (step I (Cfg.mk pc x)).pc with
          | inl hgt =>
            exfalso
            have a := stuck I (step I (Cfg.mk pc x)) hgt n
            have hr' : (run I n (step I (Cfg.mk pc x))).pc = I.length := hr
            rw [a] at hr'
            rw [hr'] at hgt
            exact Nat.lt_irrefl _ hgt
          | inr hle =>
            have r1 := hy1.1
            rw [tg_le o I.length _ hle] at r1
            cases ih (step I (Cfg.mk pc x)).pc (step I (Cfg.mk pc x)).regs y1 m hle hy1.2.1 hy1.2.2 hr with
            | intro N hN =>
              cases hN with
              | intro y' hy' =>
                refine Exists.intro (2 + N) (Exists.intro y' (And.intro ?_ (And.intro ?_ hy'.2.2)))
                · have e : n + 1 + (n + 1) + 1 = 2 + (n + n + 1) := by lib_nat
                  rw [e]
                  exact Nat.add_le_add_left hy'.1 2
                · exact runs_seq prog 2 N _ _ _ y y1 y' r1 hy'.2.1

theorem loop_stayB (prog : List Ins) (lp : Nat) (h : nthI prog lp = some (.jmp lp)) (y : Nat -> List Bool) :
    forall N, run prog N (Cfg.mk lp y) = Cfg.mk lp y := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
    have st : step prog (Cfg.mk lp y) = Cfg.mk lp y := by
      show exec _ (nthI prog lp) = _
      rw [h]
      rfl
    show run prog N (step prog _) = _
    rw [st]
    exact ih

theorem fwd_loop (prog : List Ins) (o C : Nat) (I : List Ins) (X : Nat) (hc : CkB prog o C I X) :
    forall m pc x y, pc <= I.length -> Agree C x y -> y C = onesC m ->
      (forall n, n <= m -> (run I n (Cfg.mk pc x)).pc = I.length -> False) ->
      Exists fun N => N <= m + m + 1 /\
        (run prog N (Cfg.mk (o + (pc + pc)) y)).pc = o + (I.length + I.length) + 1 := by
  intro m
  induction m with
  | zero =>
    intro pc x y hpc _ hy hn
    cases Nat.lt_or_ge pc I.length with
    | inr hge => exact absurd (Nat.le_antisymm hpc hge) (fun e => hn 0 (Nat.le_refl 0) e)
    | inl hlt =>
      cases nth_some I pc hlt with
      | intro ins h =>
        refine Exists.intro 1 (And.intro (Nat.le_refl 1) ?_)
        show (step prog (Cfg.mk (o + (pc + pc)) y)).pc = _
        show (exec _ (nthI prog (o + (pc + pc)))).pc = _
        rw [(hc.ins pc ins h).1]
        show (popTo _ C _ _ _ (y C)).pc = _
        rw [hy]
        rfl
  | succ m ih =>
    intro pc x y hpc ha hy hn
    cases Nat.lt_or_ge pc I.length with
    | inr hge => exact absurd (Nat.le_antisymm hpc hge) (fun e => hn 0 (Nat.zero_le _) e)
    | inl hlt =>
      cases nth_some I pc hlt with
      | intro ins h =>
        cases sim1B prog o C I X hc pc ins h hlt x y ha (onesC m) hy with
        | intro y1 hy1 =>
          have ev : Found.Pnp20.Eqv (run prog 2 (Cfg.mk (o + (pc + pc)) y))
              (Cfg.mk (tg o I.length (step I (Cfg.mk pc x)).pc) y1) := And.intro hy1.1.1 hy1.1.2
          cases Nat.lt_or_ge I.length (step I (Cfg.mk pc x)).pc with
          | inl hgt =>
            refine Exists.intro 2 (And.intro ?_ ?_)
            · have e : m + 1 + (m + 1) + 1 = 2 + (m + m + 1) := by lib_nat
              rw [e]
              exact Nat.le_add_right 2 _
            · rw [ev.1, tg_gt o I.length _ hgt]
          | inr hle =>
            cases ih (step I (Cfg.mk pc x)).pc (step I (Cfg.mk pc x)).regs y1 hle hy1.2.1 hy1.2.2
                (fun n hnm e => hn (n + 1) (Nat.succ_le_succ hnm) e) with
            | intro N hN =>
              refine Exists.intro (2 + N) (And.intro ?_ ?_)
              · have e : m + 1 + (m + 1) + 1 = 2 + (m + m + 1) := by lib_nat
                rw [e]
                exact Nat.add_le_add_left hN.1 2
              · rw [run_add]
                have ev2 := run_eqv prog N _ _ ev
                rw [ev2.1, tg_le o I.length _ hle]
                exact hN.2

theorem never_end (prog : List Ins) (c : Cfg) (lp N0 : Nat) (h : nthI prog lp = some (.jmp lp))
    (hne : lp = prog.length -> False) (h0 : (run prog N0 c).pc = lp) :
    forall T, (run prog T c).pc = prog.length -> False := by
  intro T hT
  cases Nat.lt_or_ge T N0 with
  | inl hlt =>
    cases Found.Pnp85.le_dest (Nat.le_of_lt hlt) with
    | intro d hd =>
      have st := Found.Pnp72.run_halt prog (run prog T c) (by rw [hT]; exact Found.Pnp85.nthI_len prog) d
      rw [hd.symm, run_add, st, hT] at h0
      exact hne h0.symm
  | inr hge =>
    cases Found.Pnp85.le_dest hge with
    | intro d hd =>
      have e : run prog T c = run prog d (Cfg.mk lp (run prog N0 c).regs) := by
        rw [hd.symm, run_add]
        have ce : run prog N0 c = Cfg.mk lp (run prog N0 c).regs := by
          cases hc : run prog N0 c with
          | mk p r =>
            rw [hc] at h0
            have e1 : p = lp := h0
            rw [e1]
        rw [ce]
      rw [e, loop_stayB prog lp h _ d] at hT
      exact hne hT

end Found.Owf128

#print axioms Found.Owf128.sim1B
#print axioms Found.Owf128.fwdB
#print axioms Found.Owf128.loop_stayB
#print axioms Found.Owf128.fwd_loop
#print axioms Found.Owf128.never_end
