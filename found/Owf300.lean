/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 300. found/Owf300 -- splitting every input length into a binary-length part and a
  description part (T332L, Liu--Pass backward, 9).

    * spl m = (B, N): spl 0 = (0, 0); from m to m + 1 the description part grows while
      N + 2 <= 2^B, otherwise the length part grows;
    * spl_sum: B + N = m;  spl_cap: N + 1 <= 2^B;
    * BFs, NFs and shape_all: the hypothesis hshape of Owf299.lp_weak holds for every m.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf299

namespace Found.Owf300

open Found.Pnp9 (pow2)
open Found.Owf292 (ltB)
open Found.Owf296 (le_of_ltB)

def spl : Nat -> Nat × Nat
  | 0 => (0, 0)
  | m + 1 =>
    match ltB ((spl m).2 + 1) (pow2 (spl m).1) with
    | true => ((spl m).1, (spl m).2 + 1)
    | false => ((spl m).1 + 1, (spl m).2)

theorem spl_inv : forall m, (spl m).1 + (spl m).2 = m /\ (spl m).2 + 1 <= pow2 (spl m).1
  | 0 => And.intro rfl (Nat.le_refl 1)
  | m + 1 => by
    have ih := spl_inv m
    cases hc : ltB ((spl m).2 + 1) (pow2 (spl m).1) with
    | true =>
      have e : spl (m + 1) = ((spl m).1, (spl m).2 + 1) := by
        show (match ltB ((spl m).2 + 1) (pow2 (spl m).1) with
          | true => ((spl m).1, (spl m).2 + 1) | false => ((spl m).1 + 1, (spl m).2)) = _
        rw [hc]
      rw [e]
      exact And.intro (congrArg Nat.succ ih.1) (le_of_ltB _ _ hc)
    | false =>
      have e : spl (m + 1) = ((spl m).1 + 1, (spl m).2) := by
        show (match ltB ((spl m).2 + 1) (pow2 (spl m).1) with
          | true => ((spl m).1, (spl m).2 + 1) | false => ((spl m).1 + 1, (spl m).2)) = _
        rw [hc]
      rw [e]
      refine And.intro ?_ (Nat.le_trans ih.2 (Nat.le_add_right _ _))
      show (spl m).1 + 1 + (spl m).2 = m + 1
      rw [Found.Owf255.add_succ_r]
      exact congrArg Nat.succ ih.1

def BFs (m : Nat) : Nat := (spl m).1
def NFs (m : Nat) : Nat := (spl m).2

theorem shape_all (m : Nat) : BFs m + NFs m = m /\ NFs m + 1 <= pow2 (BFs m) := spl_inv m

end Found.Owf300

#print axioms Found.Owf300.spl
#print axioms Found.Owf300.spl_inv
#print axioms Found.Owf300.shape_all
