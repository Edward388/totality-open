/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 58. found/Pnp58 -- the start tape and whole program runs on the track machine
  (CL3c, 16).

  The start tape of the track machine for registers x has the home mark on cell 0, the
  first-cell mark on cell 1, and register r laid (reversed) from cell 1 on its present and
  value tracks. Proved, for any program p with registers below R and W >= length p:
    * le_ex: m <= n gives n = m + d (by induction on <=; no subtraction);
    * layOf: a tape whose cells off + 1 + d carry (has L d, nthd L d) lays L from off + 1;
    * start_inv, start_regs, start_S2: the start tape with head at 0 in state code o is
      S2-related to the register configuration (o, x);
    * tm_runs: if the program, started at o on x, reaches pc o' with registers y in N steps
      (Pnp21 Runs), the track machine reaches, within N * pe stepE (regSz x R + N) steps,
      head 0, state code o', and every register y i (i < R) laid from cell 1.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp57
import found.Pnp21

namespace Found.Pnp58

open Found.Pnp7 (nthd)
open Found.Pnp12 (sel)
open Found.Pnp20 (Ins Cfg nthI step run)
open Found.Pnp43
open Found.Pnp44
open Found.Pnp47 (Lay shift)
open Found.Pnp52 (rv)
open Found.Pnp53 (Sim RegsAt)
open Found.Pnp54 (regSz stepE)
open Found.Pnp3 (pe)
open Found.Pnp56
open Found.Pnp57

/-! ## Laying a list -/

def has : List Bool -> Nat -> Bool
  | [], _ => false
  | _ :: _, 0 => true
  | _ :: l, d + 1 => has l d

theorem le_ex (m : Nat) : forall n, m <= n -> Exists (fun d => n = m + d) := by
  intro n h
  induction h with
  | refl => exact Exists.intro 0 rfl
  | step _ ih =>
    cases ih with
    | intro d hd => exact Exists.intro (d + 1) (congrArg Nat.succ hd)

theorem layOf (t : Tape) (a v : Nat) : forall (L : List Bool) (off : Nat),
    (forall d, t (off + 1 + d) a = has L d) -> (forall d, t (off + 1 + d) v = nthd L d) ->
    Lay t a v (off + 1) L := by
  intro L
  induction L with
  | nil =>
    intro off ha _ j hj
    cases le_ex (off + 1) j hj with
    | intro d hd => rw [hd]; exact ha d
  | cons y L ih =>
    intro off ha hv
    refine And.intro (ha 0) (And.intro (hv 0) ?_)
    refine ih (off + 1) (fun d => ?_) (fun d => ?_)
    · rw [shift (off + 1) d]; exact ha (d + 1)
    · rw [shift (off + 1) d]; exact hv (d + 1)

/-! ## The start tape -/

/-- m minus R, by structural recursion (no core subtraction lemmas). -/
def dropR : Nat -> Nat -> Nat
  | m, 0 => m
  | 0, _ + 1 => 0
  | m + 1, R + 1 => dropR m R

theorem dropR_add (r : Nat) : forall R, dropR (r + R) R = r := by
  intro R
  induction R with
  | zero => cases r with
    | zero => rfl
    | succ r => rfl
  | succ R ih => exact ih

theorem blt_add (r : Nat) : forall R, Nat.blt (r + R) R = false := by
  intro R
  induction R with
  | zero => cases r with
    | zero => rfl
    | succ r => rfl
  | succ R ih => exact ih

theorem blt_lt : forall (r R : Nat), r < R -> Nat.blt r R = true := by
  intro r
  induction r with
  | zero =>
    intro R h
    cases R with
    | zero => exact absurd h (Nat.not_succ_le_zero 0)
    | succ R => rfl
  | succ r ih =>
    intro R h
    cases R with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ R => exact ih R (Nat.le_of_succ_le_succ h)

def stB (R : Nat) (x : Nat -> List Bool) : Nat -> Nat -> Bool
  | j, 0 => Nat.beq j 0
  | j, 1 => Nat.beq j 1
  | 0, _ + 2 => false
  | d + 1, m + 2 => sel (Nat.blt m R) (has (rv (x m)) d) (nthd (rv (x (dropR m R))) d)

def startT (R : Nat) (x : Nat -> List Bool) : Tape := fun j i => stB R x j i

theorem one_add (d : Nat) : 0 + 1 + d = d + 1 := by
  rw [Nat.zero_add, Nat.add_comm]

theorem start_inv (R : Nat) (x : Nat -> List Bool) : Inv (startT R x) R 0 := by
  refine And.intro rfl (And.intro ?_ (And.intro rfl (And.intro ?_ (fun _ _ => rfl))))
  · intro j hj
    cases j with
    | zero => exact absurd hj (Nat.not_succ_le_zero 0)
    | succ j => rfl
  · intro j hj
    cases j with
    | zero => exact absurd hj (Nat.not_succ_le_zero _)
    | succ j =>
      cases j with
      | zero => exact absurd hj (Nat.not_succ_le_self 1)
      | succ j => rfl

theorem start_regs (R : Nat) (x : Nat -> List Bool) : RegsAt (startT R x) trA (trV R) R 0 x := by
  intro i hi
  refine layOf (startT R x) (trA i) (trV R i) (rv (x i)) 0 (fun d => ?_) (fun d => ?_)
  · rw [one_add]
    show sel (Nat.blt i R) (has (rv (x i)) d) _ = has (rv (x i)) d
    rw [blt_lt i R hi]
    rfl
  · rw [one_add]
    show sel (Nat.blt (i + R) R) _ (nthd (rv (x (dropR (i + R) R))) d) = nthd (rv (x i)) d
    rw [blt_add, dropR_add]
    rfl

theorem start_S2 (p : List Ins) (R W o : Nat) (x : Nat -> List Bool) :
    S2 p R W 0 (TCk.mk (startT R x) 0 (code W o)) (Cfg.mk o x) :=
  And.intro (And.intro rfl (And.intro rfl (start_regs R x))) (start_inv R x)

/-! ## Whole runs -/

theorem regs_ext (t : Tape) (R h : Nat) (x y : Nat -> List Bool) (hxy : forall i, x i = y i)
    (hx : RegsAt t trA (trV R) R h x) : RegsAt t trA (trV R) R h y := by
  intro i hi
  rw [(hxy i).symm]
  exact hx i hi

theorem tm_runs (p : List Ins) (R W : Nat) (hp : p.length <= W) (hok : ProgOK p R)
    (N o o' : Nat) (x y : Nat -> List Bool) (hr : Found.Pnp21.Runs p N o x o' y) :
    Exists (fun K => K <= N * pe stepE (regSz x R + N) /\
      (tmRun (mach p R W) K (TCk.mk (startT R x) 0 (code W o))).pos = 0 /\
      (tmRun (mach p R W) K (TCk.mk (startT R x) 0 (code W o))).q = code W o' /\
      RegsAt (tmRun (mach p R W) K (TCk.mk (startT R x) 0 (code W o))).tape trA (trV R) R 0 y) := by
  cases rm_on_tm p R W 0 hp hok N _ (Cfg.mk o x) (start_S2 p R W o x) with
  | intro K hK =>
    refine Exists.intro K (And.intro hK.1 (And.intro hK.2.1.1 (And.intro ?_ ?_)))
    · rw [hK.2.1.2.1, hr.1]
    · exact regs_ext _ R 0 _ y hr.2 hK.2.1.2.2

end Found.Pnp58

#print axioms Found.Pnp58.le_ex
#print axioms Found.Pnp58.layOf
#print axioms Found.Pnp58.dropR_add
#print axioms Found.Pnp58.blt_add
#print axioms Found.Pnp58.blt_lt
#print axioms Found.Pnp58.one_add
#print axioms Found.Pnp58.start_inv
#print axioms Found.Pnp58.start_regs
#print axioms Found.Pnp58.start_S2
#print axioms Found.Pnp58.regs_ext
#print axioms Found.Pnp58.tm_runs
