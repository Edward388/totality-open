/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 30. found/Owf30 -- a one-way permutation makes the time-bounded description
  threshold hard (Owf29.owp_prg followed by Owf11.prga_kt_hard).

    * owp_kt_hard: with a length-preserving one-way permutation f (advice version), the
      Goldreich--Levin, predictor, padding, hybrid and advice-dropping laws, and a decoder U
      that prints the stretched outputs Gk (Gp f) (L n) s from descriptions of length n + c,
      where n + c + 2 <= L n for large n, no program decides "KtD U (t n) (n + c) u" on all
      strings u of length L n with a polynomial budget for all large n.
  This is the forward direction of the Liu--Pass equivalence for one-way permutations, in the
  advice model of the chain. ASCII forms only. CIC dependence: none.
-/
import found.Owf29

namespace Found.Owf30

open Found.Pnp3 (OM PE pe)
open Found.Owf5 (KtD)
open Found.Owf9 (HybLaw)
open Found.Owf11 (IgnoreLaw UnivLawL prga_kt_hard)
open Found.Owf28 (PermF PredLaw)
open Found.Owf29 (Gp AppLaw owp_prg)

/-- One-way permutations make the time-bounded description threshold hard. -/
theorem owp_kt_hard (M : OM) (encA encW encR : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (hf : forall u, (f u).length = u.length) (hp : PermF f) (hw : Found.Owf27.StrongOWa M encA f)
    (hgl : Found.Owf27.GLLaw M encA f) (hpl : PredLaw M encA) (hap : AppLaw M encA encW)
    (heasy : Exists fun pf : M.Prog => Exists fun e : PE => forall x, M.run pf (pe e x.length) x = some (Gp f x))
    (hh : HybLaw M encA (Gp f) encR) (hi : IgnoreLaw M encA)
    (L : PE) (U : M.Prog) (t : Nat -> Nat) (c : Nat) (hu : UnivLawL M U t c (Gp f) L)
    (n1 : Nat) (hL : forall n, n1 <= n -> n + c + 2 <= pe L n)
    (A : M.Prog) (b : PE) (n0 : Nat)
    (hA : forall n, n0 <= n -> forall u, u.length = pe L n ->
      (Found.Owf3.acc M A (pe b n) u = true <-> KtD M U (t n) (n + c) u)) : False :=
  prga_kt_hard M encA encR (Gp f) (owp_prg M encA encW f hf hp hw hgl hpl hap heasy) hh hi L U t c hu n1 hL A b n0 hA

end Found.Owf30

#print axioms Found.Owf30.owp_kt_hard
