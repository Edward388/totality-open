/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 51. found/Owf51 -- one-to-one one-way functions give generators of any polynomial
  stretch.

    * inj_prga_owf: StrongOWa and GLLaw (Goldreich--Levin, piece 27) in place of HardCore;
    * inj_stretch: with the hybrid law of piece 10, the stretched generator Gk (Gall f Lf) (L n)
      fools every advice distinguisher, for every polynomial output length L.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf50

namespace Found.Owf51

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf9 (PRGa Gk HybLaw)
open Found.Owf27 (StrongOWa GLLaw gl)
open Found.Owf28 (PredLaw)
open Found.Owf36 (InjOn)
open Found.Owf40 (CopyLaw)
open Found.Owf43 (HashLaw)
open Found.Owf46 (lenP)
open Found.Owf49 (Gall)
open Found.Owf50 (PadLaw inj_prga)

/-- One-to-one strong one-way functions (advice version) give a one-bit-stretch generator. -/
theorem inj_prga_owf (M : OM) (encA encW : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (eL : PE) (hLf : forall n, Lf n <= pe eL n)
    (hi : forall n, InjOn f n) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hw : StrongOWa M encA f) (hgl : GLLaw M encA f) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ)
    (hhl : HashLaw M encA encS) (hpad : PadLaw M encA encW (lenP Lf))
    (heasy : Exists fun pf : M.Prog => Exists fun e : PE => forall x, M.run pf (pe e x.length) x = some (Gall f Lf x)) :
    PRGa M encA (Gall f Lf) :=
  inj_prga M encA encW f Lf eL hLf hi hlf encPQ encS (gl M encA f hw hgl) hl hcl hhl hpad heasy

/-- Any polynomial stretch from a one-to-one strong one-way function. -/
theorem inj_stretch (M : OM) (encA encW encR : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (eL : PE) (hLf : forall n, Lf n <= pe eL n)
    (hi : forall n, InjOn f n) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hw : StrongOWa M encA f) (hgl : GLLaw M encA f) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ)
    (hhl : HashLaw M encA encS) (hpad : PadLaw M encA encW (lenP Lf))
    (heasy : Exists fun pf : M.Prog => Exists fun e : PE => forall x, M.run pf (pe e x.length) x = some (Gall f Lf x))
    (hyb : HybLaw M encA (Gall f Lf) encR)
    (L : PE) (n1 : Nat) (hL : forall n, n1 <= n -> 1 <= pe L n) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a,
      count (fun s => acc M D (pe b n) (encA a (Gk (Gall f Lf) (pe L n) s))) (allBits n) * pow2 (pe L n) * (pe e n + 2) <=
        count (fun u => acc M D (pe b n) (encA a u)) (allBits (pe L n)) * pow2 n * (pe e n + 2) +
          pow2 (n + pe L n) :=
  Found.Owf10.stretch_prg M encA (Gall f Lf) encR
    (inj_prga_owf M encA encW f Lf eL hLf hi hlf encPQ encS hw hgl hl hcl hhl hpad heasy) hyb L n1 hL D b e

end Found.Owf51

#print axioms Found.Owf51.inj_prga_owf
#print axioms Found.Owf51.inj_stretch
