/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 113. found/Pnp113 -- monotone real circuits as straight-line programs (proof
  complexity ladder, step 2: cutting planes).

  Values are integers as pairs (Pnp105) under the order zle. A gate is an input x_i (value
  (x_i, 0)), a constant, or op f j k: a binary function f, nondecreasing in both arguments,
  applied to the values of the gates j and k positions back (gates are listed newest first,
  so every reference is to an earlier gate). The size of a circuit is its number of gates; its
  output is the value of its last gate, read as a Boolean by out (value >= 0). Proved:
    * nthV_le: pointwise order of value lists passes to their entries;
    * evalR_mono: if the input grows, every gate value does not decrease;
    * out_circ_mono: the output of a monotone real circuit is a monotone Boolean function.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp112

namespace Found.Pnp113

open Found.Pnp65 (bv)
open Found.Pnp105 (zle zle_refl)
open Found.Pnp109 (LeA bv_mono out out_mono)

/-- f is nondecreasing in both arguments. -/
def Mono2 (f : Nat × Nat -> Nat × Nat -> Nat × Nat) : Prop :=
  forall u u' v v', zle u u' -> zle v v' -> zle (f u v) (f u' v')

inductive Gate where
  | inp (i : Nat) : Gate
  | cst (v : Nat × Nat) : Gate
  | op (f : Nat × Nat -> Nat × Nat -> Nat × Nat) (hf : Mono2 f) (j k : Nat) : Gate

/-- Entry j of a value list (newest first), (0, 0) past the end. -/
def nthV : List (Nat × Nat) -> Nat -> Nat × Nat
  | [], _ => (0, 0)
  | v :: _, 0 => v
  | _ :: l, j + 1 => nthV l j

def gval (x : Nat -> Bool) (vs : List (Nat × Nat)) : Gate -> Nat × Nat
  | .inp i => (bv (x i), 0)
  | .cst v => v
  | .op f _ j k => f (nthV vs j) (nthV vs k)

/-- The values of all gates, newest first. -/
def evalR (x : Nat -> Bool) : List Gate -> List (Nat × Nat)
  | [] => []
  | g :: gs => gval x (evalR x gs) g :: evalR x gs

/-- The output gate value. -/
def outV (x : Nat -> Bool) (C : List Gate) : Nat × Nat := nthV (evalR x C) 0

/-- Pointwise order of two value lists of the same shape. -/
def LeL : List (Nat × Nat) -> List (Nat × Nat) -> Prop
  | [], [] => True
  | v :: l, w :: l' => zle v w /\ LeL l l'
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem nthV_le : forall (l l' : List (Nat × Nat)) (j : Nat), LeL l l' -> zle (nthV l j) (nthV l' j)
  | [], [], _, _ => zle_refl _
  | _ :: _, _ :: _, 0, h => h.1
  | _ :: l, _ :: l', j + 1, h => nthV_le l l' j h.2
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem evalR_mono (x x' : Nat -> Bool) (hx : LeA x x') : forall C : List Gate, LeL (evalR x C) (evalR x' C)
  | [] => True.intro
  | g :: gs => by
    have ih := evalR_mono x x' hx gs
    refine And.intro ?_ ih
    cases g with
    | inp i =>
      show bv (x i) + 0 <= bv (x' i) + 0
      exact Nat.add_le_add_right (bv_mono _ _ (hx i)) 0
    | cst v => exact zle_refl v
    | op f hf j k => exact hf _ _ _ _ (nthV_le _ _ j ih) (nthV_le _ _ k ih)

theorem outV_mono (x x' : Nat -> Bool) (hx : LeA x x') (C : List Gate) : zle (outV x C) (outV x' C) :=
  nthV_le _ _ 0 (evalR_mono x x' hx C)

/-- The output of a monotone real circuit is a monotone Boolean function. -/
theorem out_circ_mono (x x' : Nat -> Bool) (hx : LeA x x') (C : List Gate) (h : out (outV x C) = true) :
    out (outV x' C) = true :=
  out_mono _ _ (outV_mono x x' hx C) h

end Found.Pnp113

#print axioms Found.Pnp113.nthV_le
#print axioms Found.Pnp113.evalR_mono
#print axioms Found.Pnp113.outV_mono
#print axioms Found.Pnp113.out_circ_mono
