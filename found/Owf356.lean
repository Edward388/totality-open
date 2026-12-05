/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 356. found/Owf356 -- Liu--Pass in average form for one-way permutations (T332, 16).

  Both directions with the corrected hypothesis (polynomial advice, Owf343.KtAvgHardB):
    * kt_any_owf: if the description threshold of some clocked decoder is hard on average, a
      one-way function exists (Owf344.kt_owfB);
    * owp_kt_owf: a one-way permutation makes it hard on average (Owf355.owp_kt), and then a
      one-way function with regular output length and a generator exist.
  The forward direction for an arbitrary one-way function (Liu--Pass use a conditionally
  entropy-preserving generator there) is not proved here.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf355

namespace Found.Owf356

open Found.Pnp3 (PE)
open Found.Pnp20 (Ins)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)
open Found.Owf28 (PermF)
open Found.Owf36 (InjOn)
open Found.Owf343 (KtAvgHardB)

theorem kt_any_owf (h : Exists fun I : List Ins => Exists fun Q : PE => Exists fun q : PE => KtAvgHardB I Q q) :
    Exists fun g => Found.Owf290.OWFr g := by
  have ⟨I, Q, q, hK⟩ := h
  exact Exists.intro _ (Found.Owf344.kt_owfB I Q q hK)

theorem owp_kt_owf (f : List Bool -> List Bool) (hf : forall u, (f u).length = u.length) (hp : PermF f)
    (hi : forall n, InjOn f n) (hw : Found.Owf27.StrongOWa RMN encN f) (hc : Comp f) :
    (Exists fun I : List Ins => Exists fun Q : PE => Exists fun q : PE => KtAvgHardB I Q q) /\
      (Exists fun g => Found.Owf290.OWFr g) /\ (Exists fun G => Found.Owf9.PRGa RMN encN G) := by
  have ⟨I, Q, hK⟩ := Found.Owf355.owp_kt f hf hp hi hw hc
  have hk : Exists fun I : List Ins => Exists fun Q : PE => Exists fun q : PE => KtAvgHardB I Q q :=
    Exists.intro I (Exists.intro Q (Exists.intro _ hK))
  have ho := kt_any_owf hk
  exact And.intro hk (And.intro ho (Found.Owf290.owf_iff_prg.mp ho))

end Found.Owf356

#print axioms Found.Owf356.kt_any_owf
#print axioms Found.Owf356.owp_kt_owf
