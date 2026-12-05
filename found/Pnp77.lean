/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 77. found/Pnp77 -- registers a program does not name, register growth, and
  the CLEAR fragments (toward search-to-decision on the register machine, open lemma O5rm).

  To call a decider again and again in one block of registers, the block must be emptied
  after every call. Proved:
    * run_hi: a run of p keeps every register i >= sumR p (Pnp59: all named registers are
      below sumR p);
    * len_run: in n steps a register grows by at most n bits;
    * clr_run: CLEAR r = [pop r (-> 1, else -> 0)] empties r in |r| + 1 steps;
    * clrAll_run: clrAll b n empties registers b .. b + n - 1 within n (M + 1) steps when
      each holds at most M bits, ending at o + n and keeping every register outside.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp74

namespace Found.Pnp77

open Found.Pnp20 (Ins Cfg upd upd_same upd_other nthI step exec popTo run selR)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp59 (insReg sumR insReg_lt)
open Found.Pnp70 (run1_pop_nil run1_pop_cons bsel)
open Found.Pnp74 (seqI fragHT)

/-! ## registers not named -/

theorem step_hi (p : List Ins) (c : Cfg) (i : Nat) (hi : sumR p <= i) : (step p c).regs i = c.regs i := by
  show (exec c (nthI p c.pc)).regs i = c.regs i
  cases h : nthI p c.pc with
  | none => rfl
  | some ins =>
    have hr := insReg_lt p c.pc ins h
    cases ins with
    | push r b =>
      exact upd_other c.regs r i _ (Found.Pnp56.beq_gt i r (Nat.lt_of_lt_of_le hr hi))
    | pop r e z o =>
      have hne := Found.Pnp56.beq_gt i r (Nat.lt_of_lt_of_le hr hi)
      show (popTo c r e z o (c.regs r)).regs i = c.regs i
      cases c.regs r with
      | nil => rfl
      | cons b t =>
        cases b with
        | false => exact upd_other c.regs r i t hne
        | true => exact upd_other c.regs r i t hne
    | jmp l => rfl

theorem run_hi (p : List Ins) (i : Nat) (hi : sumR p <= i) : forall n (c : Cfg), (run p n c).regs i = c.regs i := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih => intro c; exact (ih (step p c)).trans (step_hi p c i hi)

/-! ## growth -/

theorem len_upd_le (x : Nat -> List Bool) (r i : Nat) (v : List Bool) (h : v.length <= (x r).length + 1) :
    (upd x r v i).length <= (x i).length + 1 := by
  cases e : Nat.beq i r with
  | true =>
    have e' := Found.Pnp2.beq_eq i r e
    rw [e', upd_same]
    exact h
  | false => rw [upd_other x r i v e]; exact Nat.le_succ _

theorem len_step (p : List Ins) (c : Cfg) (i : Nat) : ((step p c).regs i).length <= (c.regs i).length + 1 := by
  show ((exec c (nthI p c.pc)).regs i).length <= _
  cases nthI p c.pc with
  | none => exact Nat.le_succ _
  | some ins =>
    cases ins with
    | push r b => exact len_upd_le c.regs r i _ (Nat.le_refl _)
    | pop r e z o =>
      show ((popTo c r e z o (c.regs r)).regs i).length <= _
      have hr : forall t : List Bool, c.regs r = t -> forall b : Bool, forall t', t = b :: t' ->
          t'.length <= (c.regs r).length + 1 := fun t ht b t' e => by
        rw [ht, e]; exact Nat.le_succ_of_le (Nat.le_succ _)
      cases h : c.regs r with
      | nil => exact Nat.le_succ _
      | cons b t =>
        cases b with
        | false => exact len_upd_le c.regs r i t (hr _ h false t rfl)
        | true => exact len_upd_le c.regs r i t (hr _ h true t rfl)
    | jmp l => exact Nat.le_succ _

theorem len_run (p : List Ins) (i : Nat) : forall n (c : Cfg), ((run p n c).regs i).length <= (c.regs i).length + n := by
  intro n
  induction n with
  | zero => intro c; exact Nat.le_refl _
  | succ n ih =>
    intro c
    refine Nat.le_trans (ih (step p c)) ?_
    rw [Nat.add_comm n 1, ← Nat.add_assoc]
    exact Nat.add_le_add_right (len_step p c i) n

/-! ## CLEAR -/

def clr (r : Nat) : List Ins := [.pop r 1 0 0]

theorem clr_run (prog : List Ins) (o r : Nat) (hf : Frag prog o (clr r)) :
    forall (l : List Bool) (x : Nat -> List Bool), x r = l -> Runs prog (l.length + 1) o x (o + 1) (upd x r [])
  | [], x, h => by
    have s := run1_pop_nil prog o r (o + 1) o o (hf 0 _ rfl) x h
    refine And.intro s.1 (fun i => (s.2 i).trans ?_)
    exact (Found.Pnp72.upd_id x r [] h i).symm
  | b :: t, x, h => by
    have s0 := run1_pop_cons prog o r (o + 1) o o (hf 0 _ rfl) x b t h
    have e : bsel b o o = o := by cases b with | false => rfl | true => rfl
    rw [e] at s0
    have s1 := clr_run prog o r hf t (upd x r t) (upd_same x r t)
    have s := runs_seq prog 1 (t.length + 1) o o (o + 1) x _ _ s0 s1
    rw [Nat.add_comm 1 (t.length + 1)] at s
    refine And.intro s.1 (fun i => (s.2 i).trans ?_)
    exact Found.Pnp72.upd_over x r t [] i

def clrAll (b : Nat) : Nat -> List Ins
  | 0 => []
  | n + 1 => seqI (clr b) (clrAll (b + 1) n)

theorem idx (b j : Nat) : b + 1 + j = b + (j + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 1 j]

theorem clrAll_run (prog : List Ins) (M : Nat) : forall (n b o : Nat) (x : Nat -> List Bool),
    Frag prog o (clrAll b n) -> (forall j, j < n -> (x (b + j)).length <= M) ->
    Exists fun N => Exists fun y => N <= n * (M + 1) /\ Runs prog N o x (o + n) y /\
      (forall j, j < n -> y (b + j) = []) /\ (forall i, (i < b \/ b + n <= i) -> y i = x i) := by
  intro n
  induction n with
  | zero =>
    intro b o x _ _
    refine Exists.intro 0 (Exists.intro x (And.intro (Nat.zero_le _) (And.intro (And.intro rfl (fun _ => rfl))
      (And.intro (fun j hj => absurd hj (Nat.not_lt_zero j)) (fun _ _ => rfl)))))
  | succ n ih =>
    intro b o x hf hM
    have g := fragHT prog o (clr b) (clrAll (b + 1) n) hf
    have s0 := clr_run prog o b g.1 (x b) x rfl
    have hM' : forall j, j < n -> (upd x b [] (b + 1 + j)).length <= M := by
      intro j hj
      have hne : Nat.beq (b + 1 + j) b = false :=
        Found.Pnp56.beq_gt _ b (Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_add_right _ j))
      rw [upd_other x b _ [] hne, idx]
      exact hM (j + 1) (Nat.succ_lt_succ hj)
    cases ih (b + 1) (o + 1) (upd x b []) g.2 hM' with
    | intro N hN =>
      cases hN with
      | intro y hy =>
        have s := runs_seq prog _ N o (o + 1) (o + 1 + n) x _ y s0 hy.2.1
        have eo : o + 1 + n = o + (n + 1) := idx o n
        rw [eo] at s
        refine Exists.intro _ (Exists.intro y (And.intro ?_ (And.intro s (And.intro ?_ ?_))))
        · rw [Nat.succ_mul, Nat.add_comm (n * (M + 1)) (M + 1)]
          exact Nat.add_le_add (Nat.succ_le_succ (hM 0 (Nat.zero_lt_succ n))) hy.1
        · intro j hj
          cases j with
          | zero =>
            refine (hy.2.2.2 b (Or.inl (Nat.lt_succ_self b))).trans ?_
            exact upd_same x b []
          | succ j =>
            rw [(idx b j).symm]
            exact hy.2.2.1 j (Nat.lt_of_succ_lt_succ hj)
        · intro i hi
          have hne : Nat.beq i b = false := by
            cases hi with
            | inl h => exact Found.Pnp56.beq_lt i b h
            | inr h => exact Found.Pnp56.beq_gt i b (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self b)
                (Nat.le_add_right (b + 1) n)) (Nat.le_trans (Nat.le_of_eq (idx b n)) h))
          have hi' : i < b + 1 \/ b + 1 + n <= i := by
            cases hi with
            | inl h => exact Or.inl (Nat.lt_succ_of_lt h)
            | inr h => exact Or.inr (Nat.le_trans (Nat.le_of_eq (idx b n)) h)
          rw [hy.2.2.2 i hi']
          exact upd_other x b i [] hne

end Found.Pnp77

#print axioms Found.Pnp77.step_hi
#print axioms Found.Pnp77.run_hi
#print axioms Found.Pnp77.len_upd_le
#print axioms Found.Pnp77.len_step
#print axioms Found.Pnp77.len_run
#print axioms Found.Pnp77.clr_run
#print axioms Found.Pnp77.idx
#print axioms Found.Pnp77.clrAll_run
