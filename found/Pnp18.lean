/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 18. found/Pnp18 -- the Cook-Levin reduction map and its size (CL1, CL2).

  A language decided by a one-tape Turing machine verifier (Pnp12-14): x is in L iff some
  certificate tape, agreeing with the input written at fixed cells and false at the
  boundary W(|x|), makes the machine (head at p0 + 1, state q0) hold true at cell 0 after
  T(|x|) steps. The reduction map sends x to the tableau CNF with the layout and input
  pins (Pnp14). Proved:
    * CL1: x is in L iff the CNF of x is satisfiable (from Pnp14.cook_levin_tm);
    * CL2: the CNF of x has exactly
        T (W (k 2^(3k))) + (T + 1) k + (W (m + 1) + |input| + 1)   clauses, k = m + 2,
      and when T, W are polynomials of |x| (Pnp3.PE) and the input pins are |x| many, this
      is a polynomial of |x| (an explicit PE).
  Open (CL3): the map is computed in polynomial time by a Turing machine.
  It relativizes (a tool). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp14
import found.Pnp3

namespace Found.Pnp18

open Found.Pnp3 (PE pe)
open Found.Pnp9 (tab tab_count pow2 length_app)
open Found.Pnp11 (full accCl pinCl)
open Found.Pnp12 (TM rule)
open Found.Pnp13 (TC tmRun Inside)
open Found.Pnp14 (allPins cellPins inPins InputOK pinsTM cook_levin_tm)

/-- The reduction map: x to the tableau CNF with layout and input pins. -/
def red (M : TM) (W T p0 : Nat) (q0 : List Bool) (inp : List (Nat × Bool)) :=
  full (rule M) (M.m + 2) W T (pinsTM M W p0 q0 inp)

/-- CL1: membership iff satisfiability. -/
theorem cl1 (M : TM) (W T p0 : Nat) (q0 : List Bool) (hq0 : q0.length = M.m)
    (hnext : forall a s, (M.next a s).length = M.m) (hp : p0 + 2 < W) (inp : List (Nat × Bool))
    (hin : forall tape : Nat -> Bool, Inside M W T (TC.mk tape (p0 + 1) q0))
    (Lx : Prop)
    (hL : Lx <-> Exists fun tape : Nat -> Bool => InputOK tape inp /\ tape W = false /\
        (tmRun M T (TC.mk tape (p0 + 1) q0)).tape 0 = true) :
    (Lx -> Exists fun s => Found.Pnp8.cnfv s (red M W T p0 q0 inp) = true) /\
    ((Exists fun s => Found.Pnp8.cnfv s (red M W T p0 q0 inp) = true) -> Lx) :=
  And.intro (fun h => (cook_levin_tm M W T p0 q0 hq0 hnext hp inp hin).2 (hL.mp h))
    (fun h => hL.mpr ((cook_levin_tm M W T p0 q0 hq0 hnext hp inp hin).1 h))

/-! ## CL2: size -/

theorem length_cellPins (pos0 : Nat) (q0 : List Bool) (j : Nat) : forall i, (cellPins pos0 q0 j i).length = i + 1 := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    show (cellPins pos0 q0 j i ++ _).length = i + 1 + 1
    rw [length_app, ih]; rfl

theorem length_allPins (pos0 : Nat) (q0 : List Bool) (m : Nat) : forall n, (allPins pos0 q0 m n).length = n * (m + 1) := by
  intro n
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih =>
    show (allPins pos0 q0 m n ++ cellPins pos0 q0 n m).length = (n + 1) * (m + 1)
    rw [length_app, ih, length_cellPins, Nat.succ_mul]

theorem length_inPins : forall inp : List (Nat × Bool), (inPins inp).length = inp.length := by
  intro inp
  induction inp with
  | nil => rfl
  | cons e r ih =>
    cases e with
    | mk j v => exact congrArg (fun t => t + 1) ih

theorem length_pinCl : forall ps : List (Nat × (Nat × Bool)), (pinCl ps).length = ps.length := by
  intro ps
  induction ps with
  | nil => rfl
  | cons e r ih =>
    cases e with
    | mk j bv => cases bv with
      | mk b v => exact congrArg (fun t => t + 1) ih

/-- CL2: the exact clause count of the reduction's CNF. -/
theorem cl2 (M : TM) (W T p0 : Nat) (q0 : List Bool) (inp : List (Nat × Bool)) :
    (red M W T p0 q0 inp).length =
      T * (W * ((M.m + 2) * pow2 ((M.m + 2) + ((M.m + 2) + (M.m + 2))))) + (T + 1) * (M.m + 2) +
        (W * (M.m + 1) + inp.length + 1) := by
  show (tab (rule M) (M.m + 2) W T ++ (accCl T :: pinCl (pinsTM M W p0 q0 inp))).length = _
  rw [length_app, tab_count]
  show _ + ((pinCl (allPins (p0 + 1) q0 M.m W ++ inPins inp)).length + 1) = _
  rw [length_pinCl, length_app, length_allPins, length_inPins]

/-- The count as a polynomial of the input length n, when T = eT(n), W = eW(n) and there
are n input pins. -/
def sizePE (M : TM) (eT eW : PE) : PE :=
  .add (.add (.mul eT (.mul eW (.c ((M.m + 2) * pow2 ((M.m + 2) + ((M.m + 2) + (M.m + 2)))))))
             (.mul (.add eT (.c 1)) (.c (M.m + 2))))
       (.add (.add (.mul eW (.c (M.m + 1))) .x) (.c 1))

theorem cl2_poly (M : TM) (eT eW : PE) (p0 : Nat) (q0 : List Bool) (inp : List (Nat × Bool)) (n : Nat)
    (hn : inp.length = n) :
    (red M (pe eW n) (pe eT n) p0 q0 inp).length = pe (sizePE M eT eW) n := by
  rw [cl2, hn]
  rfl

end Found.Pnp18

#print axioms Found.Pnp18.cl1
#print axioms Found.Pnp18.length_cellPins
#print axioms Found.Pnp18.length_allPins
#print axioms Found.Pnp18.length_inPins
#print axioms Found.Pnp18.length_pinCl
#print axioms Found.Pnp18.cl2
#print axioms Found.Pnp18.cl2_poly
