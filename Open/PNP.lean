/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  Open statements of the P vs NP part of the chain (main text: section "P versus NP").
  Machine model: the register machines of found/Pnp20 with the polynomial step bounds of found/Owf4
  (P_RM = InPrm, NP_RM = InNPrm). Each open statement is a definition of a proposition; a
  contribution proves it as a theorem in Contrib/ (see CONTRIBUTING.md).
-/
import found.Owf447

namespace Open.PNP

/-- O0: some language in NP_RM is not in P_RM. -/
def O0 : Prop :=
  Exists fun L : List Bool -> Bool => Found.Owf4.InNPrm L /\ (Found.Owf4.InPrm L -> False)

/-- O0eq (the other answer to O0): every language in NP_RM is in P_RM. -/
def O0eq : Prop :=
  forall L : List Bool -> Bool, Found.Owf4.InNPrm L -> Found.Owf4.InPrm L

/-- O7: average-case hardness of the time-bounded description threshold with bounded advice
  (found/Owf343.KtAvgHardB) holds for some decoder. In the chain it is equivalent to the existence
  of a one-way function and of a pseudorandom generator (found/Owf443.owf_iff_kt), and it implies
  O0 (found/Owf447.kt_p_ne_np). -/
def O7 : Prop :=
  exists I : List Found.Pnp20.Ins, exists Q : Found.Pnp3.PE, exists q : Found.Pnp3.PE,
    Found.Owf343.KtAvgHardB I Q q

/-- Example (already proved in the chain as found/Pnp86.s2drm; it shows the submission format):
  search reduces to decision on the register machine. -/
def Example : Prop := Found.Owf4.S2DRM

end Open.PNP

-- Test of a statement-correction pull request (comment only).
