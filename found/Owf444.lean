/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 444. found/Owf444 -- first exit times of register machine runs (toward the bridge
  from the RMN chain to P differs from NP on the register machine).

  Every run of n steps agrees with a run of N <= n steps that stays on the program's
  instructions (Pnp68.Inside): N is the first step at which the counter leaves the program, or
  n.  Hence a single program whose result resRM is defined has a run in the form Owf4.CompRM
  asks for.
    * exit_inside: Exists N <= n, Inside P N c and run P N c = run P n c;
    * res_runs: resRM I t x = some z gives N <= t, a run to the end of I from inpR x that
      stays inside, with z in register 16;
    * res_mono: resRM I t x = some z and t <= t' give resRM I t' x = some z;
    * comp_rm_of_res: a program whose result at fuel pe e |x| is f x computes f (CompRM).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf125
import found.Pnp68

namespace Found.Owf444

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg nthI run step exec)
open Found.Pnp21 (Runs)
open Found.Pnp59 (inpR)
open Found.Pnp68 (Inside)
open Found.Owf4 (resRM selOL CompRM)

theorem exit_inside (P : List Ins) : forall (n : Nat) (c : Cfg),
    Exists fun N => N <= n /\ Inside P N c /\ run P N c = run P n c := by
  intro n
  induction n with
  | zero => intro c; exact Exists.intro 0 (And.intro (Nat.le_refl 0) (And.intro (fun m hm => absurd hm (Nat.not_lt_zero m)) rfl))
  | succ n ih =>
    intro c
    cases hc : nthI P c.pc with
    | none =>
      have hs : step P c = c := by
        show exec c (nthI P c.pc) = c
        rw [hc]; rfl
      have ⟨N, hN, hin, he⟩ := ih c
      refine Exists.intro N (And.intro (Nat.le_trans hN (Nat.le_succ n)) (And.intro hin ?_))
      show run P N c = run P n (step P c)
      rw [hs]; exact he
    | some ins =>
      have ⟨N, hN, hin, he⟩ := ih (step P c)
      refine Exists.intro (N + 1) (And.intro (Nat.succ_le_succ hN) (And.intro ?_ he))
      intro m hm
      cases m with
      | zero => exact Exists.intro ins hc
      | succ m => exact hin m (Nat.lt_of_succ_lt_succ hm)

theorem res_runs (I : List Ins) (t : Nat) (x z : List Bool) (h : resRM I t x = some z) :
    Exists fun N => Exists fun y : Nat -> List Bool => N <= t /\ Runs I N 0 (inpR x) I.length y /\
      Inside I N (Cfg.mk 0 (inpR x)) /\ y 16 = z := by
  have ⟨N, hN, hin, he⟩ := exit_inside I t (Cfg.mk 0 (inpR x))
  have h' : selOL (Nat.beq (run I t (Cfg.mk 0 (inpR x))).pc I.length)
      (some ((run I t (Cfg.mk 0 (inpR x))).regs 16)) none = some z := h
  cases hb : Nat.beq (run I t (Cfg.mk 0 (inpR x))).pc I.length with
  | false => rw [hb] at h'; cases h'
  | true =>
    rw [hb] at h'
    have hz : (run I t (Cfg.mk 0 (inpR x))).regs 16 = z := Option.some.inj h'
    refine Exists.intro N (Exists.intro (run I N (Cfg.mk 0 (inpR x))).regs (And.intro hN (And.intro ?_ (And.intro hin ?_))))
    · refine And.intro ?_ (fun _ => rfl)
      rw [he]; exact Found.Pnp2.beq_eq _ _ hb
    · rw [he]; exact hz

theorem res_mono (I : List Ins) (t t' : Nat) (x z : List Bool) (h : resRM I t x = some z) (ht : t <= t') :
    resRM I t' x = some z := by
  have ⟨N, y, hN, hr, _, hy⟩ := res_runs I t x z h
  rw [Found.Owf125.res_of_runs I N t' x y hr (Nat.le_trans hN ht), hy]

theorem comp_rm_of_res (F : List Ins) (e : PE) (f : List Bool -> List Bool)
    (h : forall x, resRM F (pe e x.length) x = some (f x)) : CompRM F e f := by
  intro x
  have ⟨N, y, hN, hr, hin, hy⟩ := res_runs F (pe e x.length) x (f x) (h x)
  exact Exists.intro N (Exists.intro y (And.intro hN (And.intro hr (And.intro hin hy))))

end Found.Owf444

#print axioms Found.Owf444.exit_inside
#print axioms Found.Owf444.res_runs
#print axioms Found.Owf444.res_mono
#print axioms Found.Owf444.comp_rm_of_res
