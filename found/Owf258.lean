/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 258. found/Owf258 -- the fooling bound with output length S + 1 in PRGa form
  (T332L, P5e).

  With output length l = S + 1 and slack F, the bound of Owf256.fool_all,
      X 2^(S+1) F <= Y 2^S F + 2^(S + (S+1)),
  cancels the common factor 2^S to X 2 F <= Y F + 2^(S+1), the PRGa inequality (with F = e + 2).
    * conv_prg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf257

namespace Found.Owf258

open Found.Pnp9 (pow2)
open Found.Owf5 (pow2_add)

theorem conv_prg (X Y S F : Nat)
    (h : X * pow2 (S + 1) * F <= Y * pow2 S * F + pow2 (S + (S + 1))) :
    X * 2 * F <= Y * F + pow2 (S + 1) := by
  refine Found.Owf10.mul_cancel_le (pow2 S) _ _ (Found.Owf1.pow2_pos S) ?_
  rw [pow2_add S (S + 1), pow2_add S 1] at h
  rw [pow2_add S 1]
  have e1 : pow2 1 = 2 := rfl
  rw [e1] at h
  rw [e1]
  generalize pow2 S = P at h ⊢
  have e2 : P * (X * 2 * F) = X * (P * 2) * F := by lib_nat
  have e3 : P * (Y * F + P * 2) = Y * P * F + P * (P * 2) := by lib_nat
  rw [e2, e3]
  exact h

end Found.Owf258

#print axioms Found.Owf258.conv_prg
