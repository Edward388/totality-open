/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 54. found/Pnp54 -- whole register machine runs on the track machine, with a
  polynomial step count (CL3c, 12).

  Pnp53 simulates one register machine step from a related configuration. Here the steps are
  chained. The size of a register configuration is the total length of the registers below
  R (regSz); one step of Pnp20 adds at most one to it. Proved, for any track machine M, any
  relation S between track configurations and register configurations, any program p, any
  size measure f and any step bound given as a polynomial expression e (Pnp3.PE):
    * regSz_upd_le, len_le_regSz, step_sz, run_sz: one register step grows the size by at
      most one, so n steps by at most n; each register below R is at most the size;
    * run_sim: if every related pair (c, d) reaches a pair related to (., step p d) within
      pe e (f d) machine steps, and f grows by at most one per step, then n register steps
      are simulated within n * pe e (f d + n) machine steps -- a polynomial in n and f d;
    * halt_ex: a halted register configuration is simulated in zero steps;
    * push_cost, popc_cost, short_cost: the step counts of Pnp53 (sim_push, sim_pop_cons,
      sim_pop_empty, sim_jmp) are at most pe stepE (regSz x R), stepE = 1 + (s + 1 + 1 + s).
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp53
import found.Pnp3

namespace Found.Pnp54

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp20 (Ins Cfg upd upd_same upd_other nthI step exec popTo run)
open Found.Pnp43
open Found.Pnp44
open Found.Pnp52 (rv rv_len)

/-! ## Size of the registers below R -/

def regSz (x : Nat -> List Bool) : Nat -> Nat
  | 0 => 0
  | R + 1 => regSz x R + (x R).length

theorem regSz_upd_far (x : Nat -> List Bool) (r : Nat) (v : List Bool) :
    forall R, R <= r -> regSz (upd x r v) R = regSz x R := by
  intro R
  induction R with
  | zero => intro _; rfl
  | succ R ih =>
    intro hR
    have hne : Nat.beq R r = false :=
      Found.Pnp2.beq_false_of_ne R r (fun e => Nat.not_succ_le_self r (e ▸ hR))
    show regSz (upd x r v) R + (upd x r v R).length = regSz x R + (x R).length
    rw [ih (Nat.le_of_succ_le hR), upd_other x r R v hne]

theorem regSz_upd_le (x : Nat -> List Bool) (r : Nat) (v : List Bool)
    (hv : v.length <= (x r).length + 1) :
    forall R, regSz (upd x r v) R <= regSz x R + 1 := by
  intro R
  induction R with
  | zero => exact Nat.zero_le _
  | succ R ih =>
    show regSz (upd x r v) R + (upd x r v R).length <= regSz x R + (x R).length + 1
    cases e : Nat.beq R r with
    | true =>
      have eR : R = r := Found.Pnp2.beq_eq R r e
      subst eR
      rw [regSz_upd_far x R v R (Nat.le_refl R), upd_same, Nat.add_assoc]
      exact Nat.add_le_add_left hv _
    | false =>
      rw [upd_other x r R v e, Nat.add_right_comm (regSz x R) (x R).length 1]
      exact Nat.add_le_add_right ih _

theorem len_le_regSz (x : Nat -> List Bool) (r : Nat) :
    forall R, r < R -> (x r).length <= regSz x R := by
  intro R
  induction R with
  | zero => intro h; exact absurd h (Nat.not_succ_le_zero r)
  | succ R ih =>
    intro h
    show (x r).length <= regSz x R + (x R).length
    have hle : r <= R := Nat.le_of_lt_succ h
    cases hle with
    | refl => exact Nat.le_add_left _ _
    | step hm => exact Nat.le_trans (ih (Nat.succ_le_succ hm)) (Nat.le_add_right _ _)

theorem step_sz (p : List Ins) (R : Nat) (d : Cfg) :
    regSz (step p d).regs R <= regSz d.regs R + 1 := by
  cases d with
  | mk pc x =>
    show regSz (exec (Cfg.mk pc x) (nthI p pc)).regs R <= regSz x R + 1
    cases nthI p pc with
    | none => exact Nat.le_succ _
    | some ins =>
      cases ins with
      | push r b =>
        exact regSz_upd_le x r (b :: x r) (Nat.le_refl _) R
      | pop r e z o =>
        show regSz (popTo (Cfg.mk pc x) r e z o (x r)).regs R <= regSz x R + 1
        cases hx : x r with
        | nil => exact Nat.le_succ _
        | cons b t =>
          have ht : t.length <= (x r).length + 1 := by
            rw [hx]
            exact Nat.le_trans (Nat.le_succ t.length) (Nat.le_succ (t.length + 1))
          cases b with
          | false => exact regSz_upd_le x r t ht R
          | true => exact regSz_upd_le x r t ht R
      | jmp l => exact Nat.le_succ _

theorem run_sz (p : List Ins) (R : Nat) :
    forall n d, regSz (run p n d).regs R <= regSz d.regs R + n := by
  intro n
  induction n with
  | zero => intro d; exact Nat.le_refl _
  | succ n ih =>
    intro d
    show regSz (run p n (step p d)).regs R <= regSz d.regs R + (n + 1)
    refine Nat.le_trans (ih (step p d)) ?_
    refine Nat.le_trans (Nat.add_le_add_right (step_sz p R d) n) (Nat.le_of_eq ?_)
    rw [Nat.add_assoc, Nat.add_comm 1 n]

/-! ## Chaining simulated steps -/

theorem run_sim (M : TMk) (S : TCk -> Cfg -> Prop) (p : List Ins) (f : Cfg -> Nat) (e : PE)
    (hsz : forall d, f (step p d) <= f d + 1)
    (hst : forall c d, S c d -> Exists (fun k => k <= pe e (f d) /\ S (tmRun M k c) (step p d))) :
    forall n c d, S c d ->
      Exists (fun K => K <= n * pe e (f d + n) /\ S (tmRun M K c) (run p n d)) := by
  intro n
  induction n with
  | zero => intro c d h; exact Exists.intro 0 (And.intro (Nat.zero_le _) h)
  | succ n ih =>
    intro c d h
    cases hst c d h with
    | intro k hk =>
      cases ih (tmRun M k c) (step p d) hk.2 with
      | intro K hK =>
        refine Exists.intro (k + K) (And.intro ?_ ?_)
        · have hX : f (step p d) + n <= f d + (n + 1) := by
            refine Nat.le_trans (Nat.add_le_add_right (hsz d) n) (Nat.le_of_eq ?_)
            rw [Nat.add_assoc, Nat.add_comm 1 n]
          have h1 : k <= pe e (f d + (n + 1)) :=
            Nat.le_trans hk.1 (pe_mono _ _ (Nat.le_add_right _ _) e)
          have h2 : K <= n * pe e (f d + (n + 1)) :=
            Nat.le_trans hK.1 (Nat.mul_le_mul (Nat.le_refl n) (pe_mono _ _ hX e))
          refine Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_)
          rw [Nat.succ_mul, Nat.add_comm]
        · rw [(Found.Pnp46.run_add M k c K).symm]
          exact hK.2

theorem halt_ex (M : TMk) (S : TCk -> Cfg -> Prop) (p : List Ins) (B : Nat) (d : Cfg)
    (tc : TCk) (h : S tc d) (hn : nthI p d.pc = none) :
    Exists (fun k => k <= B /\ S (tmRun M k tc) (step p d)) := by
  refine Exists.intro 0 (And.intro (Nat.zero_le B) ?_)
  have e : step p d = d := by
    cases d with
    | mk pc x =>
      show exec (Cfg.mk pc x) (nthI p pc) = Cfg.mk pc x
      have hn' : nthI p pc = none := hn
      rw [hn']
      rfl
  rw [e]
  exact h

/-! ## The step counts of Pnp53 -/

/-- The bound for one register step: 1 + (s + 1 + 1 + s). -/
def stepE : PE := .add (.c 1) (.add (.add (.add .x (.c 1)) (.c 1)) .x)

theorem push_cost (x : Nat -> List Bool) (R rr : Nat) (hR : rr < R) :
    1 + ((rv (x rr)).length + 1 + (rv (x rr)).length) <= pe stepE (regSz x R) := by
  have hL : (rv (x rr)).length <= regSz x R := by
    rw [rv_len]; exact len_le_regSz x rr R hR
  show 1 + ((rv (x rr)).length + 1 + (rv (x rr)).length) <= 1 + (regSz x R + 1 + 1 + regSz x R)
  refine Nat.add_le_add_left (Nat.add_le_add ?_ hL) 1
  exact Nat.le_trans (Nat.add_le_add_right hL 1) (Nat.le_succ _)

theorem popc_cost (x : Nat -> List Bool) (R rr : Nat) (hR : rr < R) (b : Bool) (tl : List Bool)
    (hx : x rr = b :: tl) :
    1 + ((rv tl ++ [b]).length + 1 + 1 + (rv tl).length) <= pe stepE (regSz x R) := by
  have hL : tl.length + 1 <= regSz x R := by
    have h := len_le_regSz x rr R hR
    rw [hx] at h
    exact h
  have h1 : (rv tl ++ [b]).length <= regSz x R := by
    show (rv (b :: tl)).length <= regSz x R
    rw [rv_len]; exact hL
  have h2 : (rv tl).length <= regSz x R := by
    rw [rv_len]; exact Nat.le_trans (Nat.le_succ _) hL
  show 1 + ((rv tl ++ [b]).length + 1 + 1 + (rv tl).length) <= 1 + (regSz x R + 1 + 1 + regSz x R)
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right h1 1) 1) h2) 1

theorem short_cost (s : Nat) : 1 + 1 <= pe stepE s := by
  show 1 + 1 <= 1 + (s + 1 + 1 + s)
  refine Nat.add_le_add_left ?_ 1
  exact Nat.le_trans (Nat.le_add_left 1 s) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ s))

end Found.Pnp54

#print axioms Found.Pnp54.regSz_upd_far
#print axioms Found.Pnp54.regSz_upd_le
#print axioms Found.Pnp54.len_le_regSz
#print axioms Found.Pnp54.step_sz
#print axioms Found.Pnp54.run_sz
#print axioms Found.Pnp54.run_sim
#print axioms Found.Pnp54.halt_ex
#print axioms Found.Pnp54.push_cost
#print axioms Found.Pnp54.popc_cost
#print axioms Found.Pnp54.short_cost
