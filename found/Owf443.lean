/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 443. found/Owf443 -- the Liu--Pass equivalence in RMN (T332).

  Owf442.owf_kt (forward: a computed, length-regular, strongly one-way function makes the time-bounded
  description threshold hard on average with bounded advice) and Owf344.kt_owfB (backward) give
      (Exists f, OWFr f) <-> (Exists I Q q, KtAvgHardB I Q q),
  and with Owf290.owf_iff_prg the three statements one-way function / generator / average-case
  hardness are equivalent.
    * owf_iff_kt, prg_iff_kt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf442
import found.Owf344

namespace Found.Owf443

open Found.Pnp3 (PE)
open Found.Pnp20 (Ins)
open Found.Owf155 (RMN)
open Found.Owf212 (encN)
open Found.Owf290 (OWFr owf_iff_prg)
open Found.Owf343 (KtAvgHardB)

theorem owf_iff_kt :
    (Exists fun f => OWFr f) <->
      (Exists fun I : List Ins => Exists fun Q : PE => Exists fun q : PE => KtAvgHardB I Q q) := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · have ⟨f, hc, ⟨Lf, cf, hlf, hLf⟩, hw⟩ := h
    exact Found.Owf442.owf_kt f Lf hlf cf hLf hc hw
  · have ⟨I, Q, q, hK⟩ := h
    exact Exists.intro _ (Found.Owf344.kt_owfB I Q q hK)

theorem prg_iff_kt :
    (Exists fun G => Found.Owf9.PRGa RMN encN G) <->
      (Exists fun I : List Ins => Exists fun Q : PE => Exists fun q : PE => KtAvgHardB I Q q) :=
  owf_iff_prg.symm.trans owf_iff_kt

end Found.Owf443

#print axioms Found.Owf443.owf_iff_kt
#print axioms Found.Owf443.prg_iff_kt
