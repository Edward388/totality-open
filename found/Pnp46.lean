/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 46. found/Pnp46 -- a sweep followed by one writing step (CL3c, 4).

  A push or pop on a register track is a sweep to the end of the register (Pnp45) and one
  step that writes the end cell. This piece proves, for any machine M:
    * tapeN_ext / step_ext / run_ext: runs from configurations agreeing on the tracks
      0..k, with the same head and state, agree on the tracks 0..k, head and state;
    * run_add: running a steps and then b steps is running a + b steps;
    * sweep_step: after a sweep right over n cells (n steps), one more step does at
      cell pos + n exactly what the machine does on the start tape there: the tape agrees
      with tapeN of the start tape, the head and the state are posN and qN of it.
  So a push or pop of one cell at the end of a register of length n costs n + 1 steps.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp45

namespace Found.Pnp46

open Found.Pnp12 (sel)
open Found.Pnp43
open Found.Pnp44
open Found.Pnp45

variable (M : TMk)

theorem tapeN_ext (t u : Tape) (h : TEq M t u) (p : Nat) (q : List Bool) :
    TEq M (tapeN M t p q) (tapeN M u p q) := by
  intro j i hi
  have es : symAt M t p = symAt M u p := symAt_ext M t u h p
  show sel (Nat.beq j p) (Found.Pnp7.nthd (M.write q (symAt M t p)) i) (t j i) =
    sel (Nat.beq j p) (Found.Pnp7.nthd (M.write q (symAt M u p)) i) (u j i)
  rw [es]
  cases Nat.beq j p with
  | true => rfl
  | false => exact h j i hi

/-- Agreement of configurations: tracks 0..k, head, state. -/
def CEq (c d : TCk) : Prop := TEq M c.tape d.tape /\ c.pos = d.pos /\ c.q = d.q

theorem step_ext (c d : TCk) (h : CEq M c d) : CEq M (tmStep M c) (tmStep M d) := by
  cases c with
  | mk t p q =>
    cases d with
    | mk u p' q' =>
      have hp : p = p' := h.2.1
      have hq : q = q' := h.2.2
      subst hp; subst hq
      have es : symAt M t p = symAt M u p := symAt_ext M t u h.1 p
      refine And.intro (tapeN_ext M t u h.1 p q) (And.intro ?_ ?_)
      · show Found.Pnp12.selN (M.right q (symAt M t p)) (p + 1) (p - 1) =
          Found.Pnp12.selN (M.right q (symAt M u p)) (p + 1) (p - 1)
        rw [es]
      · show M.next q (symAt M t p) = M.next q (symAt M u p)
        rw [es]

theorem run_ext (c d : TCk) (h : CEq M c d) : forall n, CEq M (tmRun M n c) (tmRun M n d) := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact step_ext M _ _ ih

theorem run_add (a : Nat) (c : TCk) : forall b, tmRun M b (tmRun M a c) = tmRun M (a + b) c := by
  intro b
  induction b with
  | zero => rfl
  | succ b ih =>
    show tmStep M (tmRun M b (tmRun M a c)) = tmStep M (tmRun M (a + b) c)
    rw [ih]

/-- A sweep right over n cells, then one step at cell pos + n: n + 1 steps. -/
theorem sweep_step (t0 : Tape) (pos n : Nat) (q : List Bool)
    (hk : forall d, d < n -> Keep M q (symAt M t0 (pos + d)) true) :
    CEq M (tmRun M (n + 1) (TCk.mk t0 pos q)) (tmStep M (TCk.mk t0 (pos + n) q)) := by
  have h := sweepR M t0 pos q n hk
  have hc : CEq M (tmRun M n (TCk.mk t0 pos q)) (TCk.mk t0 (pos + n) q) := h
  exact step_ext M _ _ hc

end Found.Pnp46

#print axioms Found.Pnp46.tapeN_ext
#print axioms Found.Pnp46.step_ext
#print axioms Found.Pnp46.run_ext
#print axioms Found.Pnp46.run_add
#print axioms Found.Pnp46.sweep_step
