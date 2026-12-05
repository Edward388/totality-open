/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 57. found/Pnp57 -- a register program runs on its track machine in polynomially
  many steps (CL3c, 15).

  The track machine mach p R W of Pnp56 is related to the register machine of Pnp20 by S2:
  Pnp53's Sim (head at home h, state code pc, registers laid from h + 1) together with Inv
  (the home mark on h only, the first-cell mark on h + 1 only, no present bit at home).
  Proved, for any program p whose registers are below R (ProgOK) and W >= length p:
    * inv_run: Inv is kept along every run (Pnp55 run_bit, run_marked);
    * step_ex: from an S2-related pair the machine reaches a pair S2-related to Pnp20's step
      within pe stepE (regSz x R) steps (Pnp53 sim_push, sim_pop_empty, sim_pop_cons,
      sim_jmp with the hypotheses discharged by Pnp56; zero steps once halted);
    * rm_on_tm: n register machine steps take at most n * pe stepE (regSz x R + n) steps of
      the track machine (Pnp54 run_sim): a polynomial in n and the register size.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp56

namespace Found.Pnp57

open Found.Pnp7 (nthd)
open Found.Pnp20 (Ins Cfg nthI step exec run)
open Found.Pnp43
open Found.Pnp44
open Found.Pnp47 (nthd_sym lay_tail)
open Found.Pnp52 (rv)
open Found.Pnp53 (Sim RegsAt sim_push sim_pop_empty sim_pop_cons sim_jmp bsel)
open Found.Pnp54 (regSz stepE push_cost popc_cost short_cost run_sim step_sz)
open Found.Pnp55 (anyT anyT_false run_bit run_marked)
open Found.Pnp3 (pe)
open Found.Pnp47 (Lay)
open Found.Pnp56

/-- The marks and the empty home cell. -/
def Inv (t : Tape) (R h : Nat) : Prop :=
  t h 0 = true /\ (forall j, h + 1 <= j -> t j 0 = false) /\ t (h + 1) 1 = true /\
  (forall j, h + 1 + 1 <= j -> t j 1 = false) /\ (forall i, i < R -> t h (trA i) = false)

def S2 (p : List Ins) (R W h : Nat) (c : TCk) (d : Cfg) : Prop :=
  Sim (mach p R W) trA (trV R) R h (code W) c d /\ Inv c.tape R h

/-- All registers named by the program are below R. -/
def ProgOK (p : List Ins) (R : Nat) : Prop :=
  (forall pc rr b, nthI p pc = some (Ins.push rr b) -> rr < R) /\
  (forall pc rr e z o, nthI p pc = some (Ins.pop rr e z o) -> rr < R)

theorem lt0 (R : Nat) : 0 < R + R + 1 + 1 := Nat.succ_le_succ (Nat.zero_le _)
theorem lt1 (R : Nat) : 1 < R + R + 1 + 1 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem inv_run (p : List Ins) (R W h : Nat) :
    forall n c, Inv c.tape R h -> Inv (tmRun (mach p R W) n c).tape R h := by
  intro n c hi
  have b0 : forall j, (tmRun (mach p R W) n c).tape j 0 = c.tape j 0 :=
    run_bit (mach p R W) 0 (lt0 R) (fun q s => (marks_kept p R W q s).1) n c
  have b1 : forall j, (tmRun (mach p R W) n c).tape j 1 = c.tape j 1 :=
    run_bit (mach p R W) 1 (lt1 R) (fun q s => (marks_kept p R W q s).2) n c
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  · rw [b0]; exact hi.1
  · intro j hj; rw [b0]; exact hi.2.1 j hj
  · rw [b1]; exact hi.2.2.1
  · intro j hj; rw [b1]; exact hi.2.2.2.1 j hj
  · intro i hiR
    have r := run_marked (mach p R W) 0 (trA i) (lt0 R) (trA_lt R i hiR)
      (fun q s => (marks_kept p R W q s).1)
      (fun q s hs => by rw [home_fixed p R W q s hs]) n c h hi.1
    rw [r]
    exact hi.2.2.2.2 i hiR

theorem step_ex (p : List Ins) (R W h : Nat) (hp : p.length <= W) (hok : ProgOK p R)
    (c : TCk) (d : Cfg) (hS : S2 p R W h c d) :
    Exists (fun k => k <= pe stepE (regSz d.regs R) /\
      S2 p R W h (tmRun (mach p R W) k c) (step p d)) := by
  cases c with
  | mk t0 pos q =>
    cases d with
    | mk pc x =>
      have e1 : pos = h := hS.1.1
      have e2 : q = code W pc := hS.1.2.1
      have hl : RegsAt t0 trA (trV R) R h x := hS.1.2.2
      have hinv : Inv t0 R h := hS.2
      have hAV : forall i, i < R -> trA i < (mach p R W).k + 1 /\ trV R i < (mach p R W).k + 1 :=
        fun i hi => And.intro (trA_lt R i hi) (trV_lt R i hi)
      have hhome : anyT (symAt (mach p R W) t0 h) trA R = false :=
        anyT_false _ _ R (fun i hi => by
          rw [nthd_sym (mach p R W) t0 h (trA i) (trA_lt R i hi)]
          exact hinv.2.2.2.2 i hi)
      have hf := fwd_code p R W pc (symAt (mach p R W) t0 h) hhome
      have ec : TCk.mk t0 pos q = TCk.mk t0 h (code W pc) := by rw [e1, e2]
      cases hI : nthI p pc with
      | none =>
        refine Exists.intro 0 (And.intro (Nat.zero_le _) ?_)
        show S2 p R W h (TCk.mk t0 pos q) (exec (Cfg.mk pc x) (nthI p pc))
        rw [hI]
        exact hS
      | some ins =>
        rw [ec]
        cases ins with
        | push rr b =>
          have hR : rr < R := hok.1 pc rr b hI
          have hA0 : nthd (symAt (mach p R W) t0 (h + 1 + (rv (x rr)).length)) (trA rr) = false := by
            rw [nthd_sym (mach p R W) _ _ _ (trA_lt R rr hR)]
            exact lay_tail t0 (trA rr) (trV R rr) (rv (x rr)) (h + 1) (hl rr hR) _ (Nat.le_refl _)
          have h00 : nthd (symAt (mach p R W) t0 (h + 1 + (rv (x rr)).length)) 0 = false := by
            rw [nthd_sym (mach p R W) _ _ _ (lt0 R)]
            exact hinv.2.1 _ (Nat.le_add_right _ _)
          have pw := push_write p R W pc rr b hp hR hI _ hA0 h00
          have hs := sim_push (mach p R W) trA (trV R) R h (code W) p pc x t0 (ist W pc) rr b hI hR hAV hl hf
            (keep_push p R W pc rr b hp hI)
            (by rw [pw.1]; exact pw.2.2.2.1) (by rw [pw.1]; exact pw.2.2.2.2.1) pw.2.1 pw.2.2.1
            (keep_code p R W (pc + 1) rr hR)
            (fun i hi hne => by rw [pw.1]; exact pw.2.2.2.2.2 i hi hne)
          exact Exists.intro _ (And.intro (push_cost x R rr hR)
            (And.intro hs (inv_run p R W h _ (TCk.mk t0 h (code W pc)) hinv)))
        | pop rr e z o =>
          have hR : rr < R := hok.2 pc rr e z o hI
          cases hx : x rr with
          | nil =>
            have hlr : Lay t0 (trA rr) (trV R rr) (h + 1) [] := by
              have h' := hl rr hR
              rw [hx] at h'
              exact h'
            have hA : nthd (symAt (mach p R W) t0 (h + 1)) (trA rr) = false := by
              rw [nthd_sym (mach p R W) _ _ _ (trA_lt R rr hR)]
              exact hlr (h + 1) (Nat.le_refl _)
            have hF : nthd (symAt (mach p R W) t0 (h + 1)) 1 = true := by
              rw [nthd_sym (mach p R W) _ _ _ (lt1 R)]
              exact hinv.2.2.1
            have hs := sim_pop_empty (mach p R W) trA (trV R) R h (code W) p pc x t0 (ist W pc) rr e z o
              hI hR hAV hl hx hf (pop_turn_empty p R W pc rr e z o hp hI _ hA hF)
            exact Exists.intro _ (And.intro (short_cost _)
              (And.intro hs (inv_run p R W h _ (TCk.mk t0 h (code W pc)) hinv)))
          | cons b tl =>
            have hlr : Lay t0 (trA rr) (trV R rr) (h + 1) (rv tl ++ [b]) := by
              have h' := hl rr hR
              rw [hx] at h'
              exact h'
            have hA : nthd (symAt (mach p R W) t0 (h + 1 + (rv tl ++ [b]).length)) (trA rr) = false := by
              rw [nthd_sym (mach p R W) _ _ _ (trA_lt R rr hR)]
              exact lay_tail t0 (trA rr) (trV R rr) _ (h + 1) hlr _ (Nat.le_refl _)
            have hF : nthd (symAt (mach p R W) t0 (h + 1 + (rv tl ++ [b]).length)) 1 = false := by
              rw [nthd_sym (mach p R W) _ _ _ (lt1 R)]
              refine hinv.2.2.2.1 _ ?_
              rw [Found.Pnp48.len_snoc]
              exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) (h + 1)
            have hturn := pop_turn_cons p R W pc rr e z o hp hI _ hA hF
            have h02 : nthd (symAt (mach p R W) t0 (h + 1 + (rv tl).length)) 0 = false := by
              rw [nthd_sym (mach p R W) _ _ _ (lt0 R)]
              exact hinv.2.1 _ (Nat.le_add_right _ _)
            have pe2 := pop_erase p R W pc rr e z o hp hR hI _ h02
            have hvb : nthd (symAt (mach p R W) t0 (h + 1 + (rv tl).length)) (trV R rr) = b := by
              rw [nthd_sym (mach p R W) _ _ _ (trV_lt R rr hR)]
              exact (Found.Pnp48.lay_last t0 (trA rr) (trV R rr) b (rv tl) (h + 1) hlr).2
            have hnx : (mach p R W).next (qst W pc) (symAt (mach p R W) t0 (h + 1 + (rv tl).length)) =
                code W (bsel b o z) := by
              rw [pe2.2.2.1, hvb]
            have hs := sim_pop_cons (mach p R W) trA (trV R) R h (code W) p pc x t0 (ist W pc) (qst W pc)
              rr e z o b tl hI hR hAV hl hx hf (keep_pop p R W pc rr e z o hp hI) hturn
              (by rw [pe2.1]; exact pe2.2.2.2.1) pe2.2.1 hnx (keep_code p R W (bsel b o z) rr hR)
              (fun i hi hne => by rw [pe2.1]; exact pe2.2.2.2.2 i hi hne)
            exact Exists.intro _ (And.intro (popc_cost x R rr hR b tl hx)
              (And.intro hs (inv_run p R W h _ (TCk.mk t0 h (code W pc)) hinv)))
        | jmp l =>
          have hs := sim_jmp (mach p R W) trA (trV R) R h (code W) p pc x t0 (ist W pc) l hI hAV hl hf
            (jmp_turn p R W pc l hp hI _)
          exact Exists.intro _ (And.intro (short_cost _)
            (And.intro hs (inv_run p R W h _ (TCk.mk t0 h (code W pc)) hinv)))

theorem rm_on_tm (p : List Ins) (R W h : Nat) (hp : p.length <= W) (hok : ProgOK p R) :
    forall n c d, S2 p R W h c d ->
      Exists (fun K => K <= n * pe stepE (regSz d.regs R + n) /\
        S2 p R W h (tmRun (mach p R W) K c) (run p n d)) :=
  run_sim (mach p R W) (S2 p R W h) p (fun d => regSz d.regs R) stepE (fun d => step_sz p R d)
    (fun c d hS => step_ex p R W h hp hok c d hS)

end Found.Pnp57

#print axioms Found.Pnp57.lt0
#print axioms Found.Pnp57.lt1
#print axioms Found.Pnp57.inv_run
#print axioms Found.Pnp57.step_ex
#print axioms Found.Pnp57.rm_on_tm
