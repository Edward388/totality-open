/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 161. found/Owf161 -- the clocked block without the self-jump (T332L, the clock
  tool with a timeout exit, 1).

  CkF is Owf128.CkB without its loop condition: the instruction at o + 2|I| + 1 (where the
  block goes when the counter is empty or I jumps past its end) is left free, so it can jump
  to a failure exit.  The proofs are those of Owf128, which never use the loop instruction:
    * sim1F, fwdF: one step of I is two steps of the block; if I ends within n steps and C
      holds at least n ticks, the block reaches its exit X within 2n + 1 steps;
    * fwd_loopF: if I does not end within m steps and C holds m ticks, the block reaches
      o + 2|I| + 1 within 2m + 1 steps.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf160

namespace Found.Owf161

open Found.Pnp20 (Ins Cfg upd selR nthI step exec popTo run run_eqv run_add upd_same upd_other)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons bsel nsym)
open Found.Owf126 (onesC tg ckI regOk Agree tg_le tg_gt nth_some nth_none agree_upd agree_updC stuck)

structure CkF (prog : List Ins) (o C : Nat) (I : List Ins) (X : Nat) : Prop where
  ins : forall i ins, nthI I i = some ins ->
    nthI prog (o + (i + i)) = some (.pop C (o + (I.length + I.length) + 1) (o + (i + i) + 1) (o + (i + i) + 1)) /\
    nthI prog (o + (i + i) + 1) = some (ckI o I.length ins)
  fin : nthI prog (o + (I.length + I.length)) = some (.jmp X)
  noC : forall i ins, nthI I i = some ins -> regOk C ins

theorem sim1F (prog : List Ins) (o C : Nat) (I : List Ins) (X : Nat) (hc : CkF prog o C I X) (pc : Nat) (ins : Ins)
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

theorem fwdF (prog : List Ins) (o C : Nat) (I : List Ins) (X : Nat) (hc : CkF prog o C I X) :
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
        cases sim1F prog o C I X hc pc ins h hlt x y ha _ hy' with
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

theorem fwd_loopF (prog : List Ins) (o C : Nat) (I : List Ins) (X : Nat) (hc : CkF prog o C I X) :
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
        cases sim1F prog o C I X hc pc ins h hlt x y ha (onesC m) hy with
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

end Found.Owf161

#print axioms Found.Owf161.sim1F
#print axioms Found.Owf161.fwdF
#print axioms Found.Owf161.fwd_loopF
