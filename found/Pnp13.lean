/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 13. found/Pnp13 -- a Turing machine run as a local machine run (many steps).

  Configurations (tape, pos, q) and the Turing run. Proved: if the start has a false
  boundary cell W and an m-bit state, next keeps states m bits long, and the head stays
  at some cell p + 1 with p + 2 < W at every time before T, then for every t <= T the
  width-W local machine (Pnp10, rule of Pnp12) run from the layout of the start is the
  layout of the Turing configuration at time t, at every cell j <= W.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only.
  CIC dependence: none.
-/
import found.Pnp12

namespace Found.Pnp13

open Found.Pnp9 (lt_succ_cases)
open Found.Pnp10 (Conf nbC stepW runW gate beq_refl nbC_ext)
open Found.Pnp12

structure TC where
  tape : Nat -> Bool
  pos : Nat
  q : List Bool

variable (M : TM)

def tmStep (c : TC) : TC := TC.mk (tapeN M c.tape c.pos c.q) (posN M c.tape c.pos c.q) (qN M c.tape c.pos c.q)

def tmRun : Nat -> TC -> TC
  | 0, c => c
  | t + 1, c => tmStep M (tmRun t c)

def lay (c : TC) : Conf := encC c.tape c.pos c.q

/-- The head stays inside before time T. -/
def Inside (W T : Nat) (c : TC) : Prop :=
  forall t, t < T -> Exists fun p => (tmRun M t c).pos = p + 1 /\ p + 2 < W

theorem preserve (W T : Nat) (c : TC) (hin : Inside M W T c) (htW : c.tape W = false)
    (hq : c.q.length = M.m) (hnext : forall a s, (M.next a s).length = M.m) :
    forall t, t < T + 1 -> (tmRun M t c).tape W = false /\ (tmRun M t c).q.length = M.m := by
  intro t
  induction t with
  | zero => intro _; exact And.intro htW hq
  | succ t ih =>
    intro ht
    have ht' : t < T := Nat.lt_of_succ_lt_succ ht
    have ih' := ih (Nat.lt_succ_of_lt ht')
    exact Exists.elim (hin t ht') fun p hp => by
      apply And.intro
      · show sel (Nat.beq W (tmRun M t c).pos) _ ((tmRun M t c).tape W) = false
        rw [hp.1, beqW W p (Nat.lt_of_succ_lt hp.2)]
        exact ih'.1
      · exact hnext _ _

theorem stepW_ext (W : Nat) (x y : Conf) (h : forall c, c < W + 1 -> forall b, b < M.m + 2 -> x c b = y c b) :
    forall j, j < W + 1 -> forall b, stepW (rule M) (M.m + 2) W x j b = stepW (rule M) (M.m + 2) W y j b := by
  intro j hj b
  exact Or.elim (lt_succ_cases j W hj)
    (fun hjW => by
      show gate (Nat.beq j W) (rule M (nbC x (M.m + 2) W j) b) = gate (Nat.beq j W) (rule M (nbC y (M.m + 2) W j) b)
      rw [nbC_ext x y (M.m + 2) W j hjW h])
    (fun e => by
      rw [e]
      show gate (Nat.beq W W) _ = gate (Nat.beq W W) _
      rw [beq_refl W]
      rfl)

/-- The local machine follows the Turing machine. -/
theorem simulate (W T : Nat) (c : TC) (hin : Inside M W T c) (htW : c.tape W = false)
    (hq : c.q.length = M.m) (hnext : forall a s, (M.next a s).length = M.m) :
    forall t, t < T + 1 -> forall j, j < W + 1 -> forall b,
      runW (rule M) (M.m + 2) W t (lay c) j b = lay (tmRun M t c) j b := by
  intro t
  induction t with
  | zero => intro _ j _ b; rfl
  | succ t ih =>
    intro ht j hj b
    have ht' : t < T := Nat.lt_of_succ_lt_succ ht
    have pr := preserve M W T c hin htW hq hnext t (Nat.lt_succ_of_lt ht')
    show stepW (rule M) (M.m + 2) W (runW (rule M) (M.m + 2) W t (lay c)) j b = lay (tmStep M (tmRun M t c)) j b
    rw [stepW_ext M W _ (lay (tmRun M t c)) (fun c' hc b' _ => ih (Nat.lt_succ_of_lt ht') c' hc b') j hj b]
    exact Exists.elim (hin t ht') fun p hp => by
      have e : lay (tmRun M t c) = encC (tmRun M t c).tape (p + 1) (tmRun M t c).q := by
        show encC (tmRun M t c).tape (tmRun M t c).pos (tmRun M t c).q = _
        rw [hp.1]
      show _ = encC (tapeN M (tmRun M t c).tape (tmRun M t c).pos (tmRun M t c).q)
        (posN M (tmRun M t c).tape (tmRun M t c).pos (tmRun M t c).q)
        (qN M (tmRun M t c).tape (tmRun M t c).pos (tmRun M t c).q) j b
      rw [e, hp.1]
      exact Or.elim (lt_succ_cases j W hj)
        (fun hjW => step_inside M _ p _ pr.2 W hp.2 j hjW b)
        (fun ej => by rw [ej]; exact step_boundary M _ p _ W hp.2 pr.1 b)

end Found.Pnp13

#print axioms Found.Pnp13.preserve
#print axioms Found.Pnp13.stepW_ext
#print axioms Found.Pnp13.simulate
