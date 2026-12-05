/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 44. found/Pnp44 -- Cook-Levin for multi-track Turing machines (CL3c, 2).

  Runs of the multi-track machine of Pnp43 (configurations: tape, head position, state)
  and the Cook-Levin CNF of their tableau. Proved:
    * simulate: if the boundary cell W is false, the state has m bits, next keeps m bits,
      and the head stays at some cell p + 1 with p + 2 < W before time T, then the width-W
      local machine run from the layout is the layout of the Turing configuration at every
      time t <= T, cell j <= W and bit b < K;
    * cook_levin_tmk: with the pins of Pnp14 (head at p0 + 1 in state q0 on the layout
      bits 1, 2.., input bits on track 0), the CNF full (rule M) K W T pins is satisfiable
      iff some tape agreeing with the input on track 0 and false at W makes the machine
      hold true at track 0 of cell 0 after T steps -- for a machine whose head stays
      inside on every such tape. The pins are those the reduction program of
      Pnp37-Pnp42 writes, so that program serves multi-track machines unchanged.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only.
  CIC dependence: none.
-/
import found.Pnp43
import found.Pnp14

namespace Found.Pnp44

open Found.Pnp7 (nthd)
open Found.Pnp9 (lt_succ_cases leftIdx)
open Found.Pnp10 (Conf nbC stepW runW gate beq_refl nbC_ext)
open Found.Pnp11 (PinsOK full cook_levin_local)
open Found.Pnp12 (sel beqW)
open Found.Pnp14 (pins_app allPins cellPins_iff allPins_iff inPins inPins_iff InputOK)
open Found.Pnp43

structure TCk where
  tape : Tape
  pos : Nat
  q : List Bool

variable (M : TMk)

def tmStep (c : TCk) : TCk := TCk.mk (tapeN M c.tape c.pos c.q) (posN M c.tape c.pos c.q) (qN M c.tape c.pos c.q)

def tmRun : Nat -> TCk -> TCk
  | 0, c => c
  | t + 1, c => tmStep M (tmRun t c)

def lay (c : TCk) : Conf := encK M c.tape c.pos c.q

/-- The head stays inside before time T. -/
def Inside (W T : Nat) (c : TCk) : Prop :=
  forall t, t < T -> Exists fun p => (tmRun M t c).pos = p + 1 /\ p + 2 < W

theorem preserve (W T : Nat) (c : TCk) (hin : Inside M W T c) (htW : forall i, i < M.k + 1 -> c.tape W i = false)
    (hq : c.q.length = M.m) (hnext : forall a s, (M.next a s).length = M.m) :
    forall t, t < T + 1 -> (forall i, i < M.k + 1 -> (tmRun M t c).tape W i = false) /\ (tmRun M t c).q.length = M.m := by
  intro t
  induction t with
  | zero => intro _; exact And.intro htW hq
  | succ t ih =>
    intro ht
    have ht' : t < T := Nat.lt_of_succ_lt_succ ht
    have ih' := ih (Nat.lt_succ_of_lt ht')
    exact Exists.elim (hin t ht') fun p hp => by
      apply And.intro
      · intro i hi
        show sel (Nat.beq W (tmRun M t c).pos) _ ((tmRun M t c).tape W i) = false
        rw [hp.1, beqW W p (Nat.lt_of_succ_lt hp.2)]
        exact ih'.1 i hi
      · exact hnext _ _

theorem stepW_ext (W : Nat) (x y : Conf) (h : forall c, c < W + 1 -> forall b, b < K M -> x c b = y c b) :
    forall j, j < W + 1 -> forall b, stepW (rule M) (K M) W x j b = stepW (rule M) (K M) W y j b := by
  intro j hj b
  exact Or.elim (lt_succ_cases j W hj)
    (fun hjW => by
      show gate (Nat.beq j W) (rule M (nbC x (K M) W j) b) = gate (Nat.beq j W) (rule M (nbC y (K M) W j) b)
      rw [nbC_ext x y (K M) W j hjW h])
    (fun e => by
      rw [e]
      show gate (Nat.beq W W) _ = gate (Nat.beq W W) _
      rw [beq_refl W]
      rfl)

theorem runW_ext (W : Nat) (x y : Conf)
    (h : forall c, c < W + 1 -> forall b, b < K M -> x c b = y c b) :
    forall t, forall c, c < W + 1 -> forall b, b < K M ->
      runW (rule M) (K M) W t x c b = runW (rule M) (K M) W t y c b := by
  intro t
  induction t with
  | zero => exact h
  | succ t ih => intro c hc b _; exact stepW_ext M W _ _ ih c hc b

/-- The local machine follows the Turing machine. -/
theorem simulate (W T : Nat) (c : TCk) (hin : Inside M W T c) (htW : forall i, i < M.k + 1 -> c.tape W i = false)
    (hq : c.q.length = M.m) (hnext : forall a s, (M.next a s).length = M.m) :
    forall t, t < T + 1 -> forall j, j < W + 1 -> forall b, b < K M ->
      runW (rule M) (K M) W t (lay M c) j b = lay M (tmRun M t c) j b := by
  intro t
  induction t with
  | zero => intro _ j _ b _; rfl
  | succ t ih =>
    intro ht j hj b hb
    have ht' : t < T := Nat.lt_of_succ_lt_succ ht
    have pr := preserve M W T c hin htW hq hnext t (Nat.lt_succ_of_lt ht')
    show stepW (rule M) (K M) W (runW (rule M) (K M) W t (lay M c)) j b = lay M (tmStep M (tmRun M t c)) j b
    rw [stepW_ext M W _ (lay M (tmRun M t c)) (fun c' hc b' hb' => ih (Nat.lt_succ_of_lt ht') c' hc b' hb') j hj b]
    exact Exists.elim (hin t ht') fun p hp => by
      have e : lay M (tmRun M t c) = encK M (tmRun M t c).tape (p + 1) (tmRun M t c).q := by
        show encK M (tmRun M t c).tape (tmRun M t c).pos (tmRun M t c).q = _
        rw [hp.1]
      show _ = encK M (tapeN M (tmRun M t c).tape (tmRun M t c).pos (tmRun M t c).q)
        (posN M (tmRun M t c).tape (tmRun M t c).pos (tmRun M t c).q)
        (qN M (tmRun M t c).tape (tmRun M t c).pos (tmRun M t c).q) j b
      rw [e, hp.1]
      exact Or.elim (lt_succ_cases j W hj)
        (fun hjW => step_inside M _ p _ pr.2 W hp.2 j hjW b hb)
        (fun ej => by rw [ej]; exact step_boundary M _ p _ W hp.2 pr.1 b hb)

/-! ## Cook-Levin -/

/-- A function agrees with a pick of itself and g when g lists its values from m on. -/
theorem pick_self (n : Nat) : forall m b (f g : Nat -> Bool), b < m + n ->
    (forall r, r < n -> f (m + r) = g r) -> f b = pick m b f g := by
  intro m
  induction m with
  | zero =>
    intro b f g hb hg
    show f b = g b
    exact (congrArg f (Nat.zero_add b).symm).trans (hg b ((congrArg (fun t => b < t) (Nat.zero_add n)).mp hb))
  | succ m ih =>
    intro b f g hb hg
    cases b with
    | zero => rfl
    | succ b =>
      have hb' : b + 1 < m + n + 1 := (congrArg (fun t => b + 1 < t) (Nat.add_right_comm m 1 n)).mp hb
      exact ih b (fun j => f (j + 1)) g (Nat.lt_of_succ_lt_succ hb')
        (fun r hr => (congrArg f (Nat.add_right_comm m r 1)).trans (hg r hr))

theorem hi2 (i : Nat) (hb : i + 2 < K M) : i < M.m + M.k :=
  Nat.lt_of_add_lt_add_right ((congrArg (fun t => i + 2 < t) (Nat.add_right_comm M.m 2 M.k)).mp hb)

/-- A conf that agrees with a layout's shape is that layout of its own tracks. -/
theorem agree_lay (c0 : Conf) (j : Nat) (h : Bool) (q0 : List Bool)
    (h1 : c0 j 1 = h) (hs : forall i, i < M.m -> c0 j (i + 2) = (h && nthd q0 i)) :
    forall b, b < K M -> c0 j b = cellK M h q0 (trk M (c0 j)) b
  | 0, _ => rfl
  | 1, _ => h1
  | i + 2, hb => by
    show c0 j (i + 2) = pick M.m i (fun i => h && nthd q0 i) (fun i => c0 j (M.m + 2 + i))
    rw [pick_self M.k M.m i (fun i => c0 j (i + 2)) (fun i => c0 j (M.m + 2 + i)) (hi2 M i hb)
      (fun r _ => congrArg (c0 j) (Nat.add_right_comm M.m r 2))]
    exact pick_congr M.m M.k i _ _ _ _ hs (fun _ _ => rfl) (hi2 M i hb)

def pinsTMk (W p0 : Nat) (q0 : List Bool) (inp : List (Nat × Bool)) : List (Nat × (Nat × Bool)) :=
  allPins (p0 + 1) q0 M.m W ++ inPins inp

/-- Cook-Levin for multi-track Turing machines (pins as for Pnp14: the reduction program
of Pnp37-Pnp42 writes this CNF). -/
theorem cook_levin_tmk (W T p0 : Nat) (q0 : List Bool) (hq0 : q0.length = M.m)
    (hnext : forall a s, (M.next a s).length = M.m) (hp : p0 + 2 < W) (inp : List (Nat × Bool))
    (hin : forall tape : Tape, InputOK (fun j => tape j 0) inp -> (forall i, i < M.k + 1 -> tape W i = false) ->
      Inside M W T (TCk.mk tape (p0 + 1) q0)) :
    ((Exists fun s => Found.Pnp8.cnfv s (full (rule M) (K M) W T (pinsTMk M W p0 q0 inp)) = true) ->
      Exists fun tape : Tape => InputOK (fun j => tape j 0) inp /\ (forall i, i < M.k + 1 -> tape W i = false) /\
        (tmRun M T (TCk.mk tape (p0 + 1) q0)).tape 0 0 = true) /\
    ((Exists fun tape : Tape => InputOK (fun j => tape j 0) inp /\ (forall i, i < M.k + 1 -> tape W i = false) /\
        (tmRun M T (TCk.mk tape (p0 + 1) q0)).tape 0 0 = true) ->
      Exists fun s => Found.Pnp8.cnfv s (full (rule M) (K M) W T (pinsTMk M W p0 q0 inp)) = true) := by
  have hK : 0 < K M := Nat.lt_of_succ_lt (lt1 M)
  have hW1 : p0 + 1 < W := Nat.lt_of_succ_lt hp
  have hbW : Nat.beq W (p0 + 1) = false := beqW W p0 hW1
  apply And.intro
  · intro h
    exact Exists.elim ((cook_levin_local (rule M) (K M) W T hK _).1 h) fun c0 hc => by
      have hpins := (pins_app c0 _ _).1 hc.2.1
      let tape : Tape := fun j => trk M (c0 j)
      let c : TCk := TCk.mk tape (p0 + 1) q0
      have htW : forall i, i < M.k + 1 -> tape W i = false := fun i hi =>
        hc.1 (trkIdx M i) (ltT M i hi) ▸ (by cases i <;> rfl)
      have agree : forall j, j < W + 1 -> forall b, b < K M -> c0 j b = lay M c j b := by
        intro j hj b hb
        exact Or.elim (lt_succ_cases j W hj)
          (fun hjW => by
            have hcell := (cellPins_iff c0 (p0 + 1) q0 j M.m).1 ((allPins_iff c0 (p0 + 1) q0 M.m W).1 hpins.1 j hjW)
            exact agree_lay M c0 j _ q0 hcell.1 hcell.2 b hb)
          (fun e => by
            rw [e]
            show c0 W b = cellK M (Nat.beq W (p0 + 1)) q0 (trk M (c0 W)) b
            exact agree_lay M c0 W _ q0 ((hc.1 1 (lt1 M)).trans hbW.symm)
              (fun i hi => by rw [hbW]; exact hc.1 (i + 2) (ltS M i hi)) b hb)
      have hrun := runW_ext M W c0 (lay M c) agree T 0 (Nat.zero_lt_succ W) 0 hK
      have hsim := simulate M W T c (hin tape ((inPins_iff c0 inp).1 hpins.2) htW) htW hq0 hnext T
        (Nat.lt_succ_self T) 0 (Nat.zero_lt_succ W) 0 hK
      exact Exists.intro tape (And.intro ((inPins_iff c0 inp).1 hpins.2) (And.intro htW
        ((hsim.symm.trans hrun.symm).trans hc.2.2)))
  · intro h
    exact Exists.elim h fun tape ht => by
      let c : TCk := TCk.mk tape (p0 + 1) q0
      apply (cook_levin_local (rule M) (K M) W T hK _).2
      apply Exists.intro (lay M c)
      apply And.intro
      · intro b hb
        show cellK M (Nat.beq W (p0 + 1)) q0 (tape W) b = false
        rw [hbW]
        match b, hb with
        | 0, _ => exact ht.2.1 0 (Nat.zero_lt_succ _)
        | 1, _ => rfl
        | i + 2, hb' =>
          show pick M.m i (fun i => false && nthd q0 i) (fun i => tape W (i + 1)) = false
          exact (pick_congr M.m M.k i (fun i => false && nthd q0 i) (fun i => tape W (i + 1))
            (fun _ => false) (fun _ => false) (fun _ _ => rfl)
            (fun i hik => ht.2.1 (i + 1) (Nat.succ_lt_succ hik)) (hi2 M i hb')).trans (pick_ff M.m i)
      apply And.intro
      · exact (pins_app (lay M c) _ _).2 (And.intro
          ((allPins_iff (lay M c) (p0 + 1) q0 M.m W).2 (fun j _ =>
            (cellPins_iff (lay M c) (p0 + 1) q0 j M.m).2 (And.intro rfl
              (fun i hi => pick_lo M.m i _ _ hi))))
          ((inPins_iff (lay M c) inp).2 ht.1))
      · exact (simulate M W T c (hin tape ht.1 ht.2.1) ht.2.1 hq0 hnext T (Nat.lt_succ_self T) 0
          (Nat.zero_lt_succ W) 0 hK).trans ht.2.2

end Found.Pnp44

#print axioms Found.Pnp44.preserve
#print axioms Found.Pnp44.stepW_ext
#print axioms Found.Pnp44.runW_ext
#print axioms Found.Pnp44.simulate
#print axioms Found.Pnp44.pick_self
#print axioms Found.Pnp44.hi2
#print axioms Found.Pnp44.agree_lay
#print axioms Found.Pnp44.cook_levin_tmk
