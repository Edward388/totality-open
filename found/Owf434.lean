/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 434. found/Owf434 -- the hybrid bound with the advice word chosen after n0
  (T332, Liu--Pass forward for general one-way functions, B6-f 17).

  Owf394.step_hyb fixed the advice word WF n before n0.  The threshold n0 comes from the
  hard-core inequality for the step distinguisher Dst, which depends only on the test Tb,
  not on WF; so the same proof gives the bound for every 3-tuple WF chosen after n and r1:
    * step_hybW.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf433

namespace Found.Owf434

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf27 (StrongOWa)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf)
open Found.Owf58 (Nl)
open Found.Owf81 (kI)
open Found.Owf89 (gB uB)
open Found.Owf91 (FG)
open Found.Owf99 (valB cl)
open Found.Owf110 (kfG)
open Found.Owf123 (lgC)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)
open Found.Owf219 (CompF)
open Found.Owf305 (bitv)
open Found.Owf364 (ql)
open Found.Owf376 (sgB)
open Found.Owf384 (win sgW)
open Found.Owf387 (hh hyb_bound)
open Found.Owf388 (glue1 glue0)
open Found.Owf391 (q6)
open Found.Owf393 (IsQ6 dist_run spec_D adv)

open Found.Owf394

theorem step_hybW (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (jf : Nat -> Nat) (dP : PE) (mF GF : Nat -> Nat)
    (Tb : List Bool -> Bool) (hT : CompF IsQ6 (fun q => tr (bitv (Tb q)))) :
    Exists fun b0 : PE => forall b e : PE, Exists fun n0 => forall n r1 : Nat, forall WF : List Bool, Found.Owf226.IsTupF 3 WF ->
      n0 <= n + ((n + 1) * n + (lgC n + r1)) -> nOf (Nl kI) (n + ((n + 1) * n + (lgC n + r1))) = n ->
      mF n + GF n <= n + 1 -> pow2 (mF n + GF n) <= pe dP n * pow2 (jf n) -> mF n + GF n <= pow2 (lgC n) ->
      (forall U u : List Bool, U.length = GF n ->
        u.length = n + (((n + 1) * n + (lgC n + r1)) + (Lf n + ((n + 1) + ((n + ((n + 1) * n + (lgC n + r1))) + 1))) + 1) ->
        pe b0 (encN (adv n ((n + 1) * n + (lgC n + r1)) (Lf n) ((n + 1) * n) (lgC n) (mF n + GF n)
          (pow2 (lgC n)) U WF) u).length <= pe b (n + ((n + 1) * n + (lgC n + r1)))) ->
      hh (fun x s2 z p v => Tb (q6 (f x) s2 z p v WF)) (layF f jf n) n r1 ((n + 1 - (mF n + GF n)) * n) (mF n) (GF n)
          (pow2 n * pow2 ((n + 1) * n + (lgC n + r1))) (GF n) * pow2 (GF n) *
          ((pe e (n + ((n + 1) * n + (lgC n + r1))) + 2) + (pe e (n + ((n + 1) * n + (lgC n + r1))) + 2)) <=
        hh (fun x s2 z p v => Tb (q6 (f x) s2 z p v WF)) (layF f jf n) n r1 ((n + 1 - (mF n + GF n)) * n) (mF n) (GF n)
          (pow2 n * pow2 ((n + 1) * n + (lgC n + r1))) 0 *
          ((pe e (n + ((n + 1) * n + (lgC n + r1))) + 2) + (pe e (n + ((n + 1) * n + (lgC n + r1))) + 2)) +
        pow2 (GF n) * (pow2 (n + ((n + 1) * n + (lgC n + r1))) * pow2 (n + ((n + 1) * n + (lgC n + r1))) * 2) := by
  have ⟨Dst, b0, hD⟩ := dist_run Tb hT
  refine Exists.intro b0 (fun b e => ?_)
  have hc := Found.Owf377.fg_hcBN f hf Lf hlf cf hLf hw jf dP (sgS f jf dP mF GF) (sgS_sgB f jf dP mF GF)
  have ⟨n0, h0⟩ := hc Dst b e
  refine Exists.intro n0 (fun n r1 WF hWF hn hnN hmn hpw hmL hfuel => ?_)
  apply hyb_bound
  intro U hU
  have hUl := allBits_len _ _ hU
  have hsp := spec_D Tb Dst b0 hD f (layF f jf n) n (Lf n) (lgC n) r1 (mF n) (GF n)
    (pe b (n + ((n + 1) * n + (lgC n + r1)))) U WF hWF (hlf n) hnN rfl hmn (fun u hu => hfuel U u hUl hu)
  have g1 := glue1 _ (FG (kfG lgC) f) _ (layF f jf n) n (lgC n) r1 (mF n) (GF n) U hmn hmL hsp
  have g0 := glue0 _ (FG (kfG lgC) f) _ (layF f jf n) n (lgC n) r1 (mF n) (GF n) U hmn hmL hsp
  have hh0 := h0 (n + ((n + 1) * n + (lgC n + r1))) hn
    (adv n ((n + 1) * n + (lgC n + r1)) (Lf n) ((n + 1) * n) (lgC n) (mF n + GF n) (pow2 (lgC n)) U WF)
  have hs := sgS_at f jf dP mF GF _ n hnN hmn hpw
  rw [sumL_congr_mem _ _ _ (fun w _ => congrArg (fun q => bv q * _) (hs w)),
    sumL_congr_mem _ _ _ (fun w _ => congrArg (fun q => bv q * _) (hs w)), g1, g0] at hh0
  exact hh0

end Found.Owf434

#print axioms Found.Owf434.step_hybW
