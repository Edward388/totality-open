/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 394. found/Owf394 -- the hybrid bound for any computed test, from the hard-core
  part of FG (T332, Liu--Pass forward for general one-way functions, C2e (b4) 6).

  For a one-way f and a computed test Tb on 6-tuples (the last entry WF n is fixed advice), take the step distinguisher Dst of
  Owf393.  The part sg N w = [m+G <= n+1] [2^(m+G) <= dP(n) 2^(jf n)] sgW .. w (n = nOf N, the
  layer lay x = ql f n (jf n) (f x), the guesses m <= k < m + G) lies inside the union part sgB
  of Owf376, so Owf377.fg_hcBN gives its hard-core inequality for Dst.  By Owf388.glue1/glue0
  its two sides are G1 U and G0 U for every advice tail U, and Owf387.hyb_bound sums them:
    * layF, sgS, sgS_sgB, sgS_at;
    * step_hyb: there is b0 (the budget of Dst) such that for all b e there is n0 with, for every n, r1 with
      N = n + ((n+1) n + (lgC n + r1)) >= n0 and nOf N = n, the window conditions and the fuel
      bound pe b0 |input| <= pe b N,
        hh G 2^G (E + E) <= hh 0 (E + E) + 2^G (2^N 2^N 2),  E = pe e N + 2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf393
import found.Owf377

namespace Found.Owf394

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

def layF (f : List Bool -> List Bool) (jf : Nat -> Nat) (n : Nat) (x : List Bool) : Bool := ql f n (jf n) (f x)

def sgS (f : List Bool -> List Bool) (jf : Nat -> Nat) (dP : PE) (mF GF : Nat -> Nat) (N : Nat) (w : List Bool) : Bool :=
  (Nat.ble (mF (nOf (Nl kI) N) + GF (nOf (Nl kI) N)) (nOf (Nl kI) N + 1) &&
    Nat.ble (pow2 (mF (nOf (Nl kI) N) + GF (nOf (Nl kI) N))) (pe dP (nOf (Nl kI) N) * pow2 (jf (nOf (Nl kI) N)))) &&
  sgW (layF f jf (nOf (Nl kI) N)) (nOf (Nl kI) N) (lgC (nOf (Nl kI) N)) (mF (nOf (Nl kI) N))
    (mF (nOf (Nl kI) N) + GF (nOf (Nl kI) N)) w

theorem and_l (a b : Bool) (h : (a && b) = true) : a = true := by
  cases a
  · exact h
  · rfl

theorem and_r (a b : Bool) (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

theorem sgS_sgB (f : List Bool -> List Bool) (jf : Nat -> Nat) (dP : PE) (mF GF : Nat -> Nat) (N : Nat)
    (w : List Bool) (h : sgS f jf dP mF GF N w = true) : sgB f jf dP N w = true := by
  generalize hn : nOf (Nl kI) N = n
  have hg := and_l _ _ h
  have hW := and_r _ _ h
  have h1 := Found.Owf48.ble_t _ _ (and_l _ _ hg)
  have h2 := Found.Owf48.ble_t _ _ (and_r _ _ hg)
  unfold sgW at hW
  rw [hn] at h1 h2 hW
  have hl := and_l _ _ hW
  have hwn := and_r _ _ hW
  have ⟨_, hk1⟩ := Found.Owf388.win_k (mF n) (GF n) _ hwn
  unfold sgB
  rw [hn]
  have hq : ql f n (jf n) (f (tk n w)) = true := hl
  rw [hq]
  show Nat.ble (pow2 (kfG lgC n (dp n w))) (pe dP n * pow2 (jf n)) = true
  refine Found.Owf126.ble_of_le _ _ (Nat.le_trans (Found.Owf95.pow2_le _ _ ?_) h2)
  unfold kfG
  rw [Found.Owf99.cl_eq _ _ (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hk1 h1))]
  exact Nat.le_trans (Nat.le_succ _) hk1

theorem sgS_at (f : List Bool -> List Bool) (jf : Nat -> Nat) (dP : PE) (mF GF : Nat -> Nat) (N n : Nat)
    (hn : nOf (Nl kI) N = n) (h1 : mF n + GF n <= n + 1) (h2 : pow2 (mF n + GF n) <= pe dP n * pow2 (jf n))
    (w : List Bool) :
    sgS f jf dP mF GF N w = sgW (layF f jf n) n (lgC n) (mF n) (mF n + GF n) w := by
  unfold sgS
  rw [hn, Found.Owf126.ble_of_le _ _ h1, Found.Owf126.ble_of_le _ _ h2]
  rfl

theorem step_hyb (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (jf : Nat -> Nat) (dP : PE) (mF GF : Nat -> Nat) (WF : Nat -> List Bool)
    (hWF : forall n, Found.Owf226.IsTupF 3 (WF n))
    (Tb : List Bool -> Bool) (hT : CompF IsQ6 (fun q => tr (bitv (Tb q)))) :
    Exists fun b0 : PE => forall b e : PE, Exists fun n0 => forall n r1 : Nat,
      n0 <= n + ((n + 1) * n + (lgC n + r1)) -> nOf (Nl kI) (n + ((n + 1) * n + (lgC n + r1))) = n ->
      mF n + GF n <= n + 1 -> pow2 (mF n + GF n) <= pe dP n * pow2 (jf n) -> mF n + GF n <= pow2 (lgC n) ->
      (forall U u : List Bool, U.length = GF n ->
        u.length = n + (((n + 1) * n + (lgC n + r1)) + (Lf n + ((n + 1) + ((n + ((n + 1) * n + (lgC n + r1))) + 1))) + 1) ->
        pe b0 (encN (adv n ((n + 1) * n + (lgC n + r1)) (Lf n) ((n + 1) * n) (lgC n) (mF n + GF n)
          (pow2 (lgC n)) U (WF n)) u).length <= pe b (n + ((n + 1) * n + (lgC n + r1)))) ->
      hh (fun x s2 z p v => Tb (q6 (f x) s2 z p v (WF n))) (layF f jf n) n r1 ((n + 1 - (mF n + GF n)) * n) (mF n) (GF n)
          (pow2 n * pow2 ((n + 1) * n + (lgC n + r1))) (GF n) * pow2 (GF n) *
          ((pe e (n + ((n + 1) * n + (lgC n + r1))) + 2) + (pe e (n + ((n + 1) * n + (lgC n + r1))) + 2)) <=
        hh (fun x s2 z p v => Tb (q6 (f x) s2 z p v (WF n))) (layF f jf n) n r1 ((n + 1 - (mF n + GF n)) * n) (mF n) (GF n)
          (pow2 n * pow2 ((n + 1) * n + (lgC n + r1))) 0 *
          ((pe e (n + ((n + 1) * n + (lgC n + r1))) + 2) + (pe e (n + ((n + 1) * n + (lgC n + r1))) + 2)) +
        pow2 (GF n) * (pow2 (n + ((n + 1) * n + (lgC n + r1))) * pow2 (n + ((n + 1) * n + (lgC n + r1))) * 2) := by
  have ⟨Dst, b0, hD⟩ := dist_run Tb hT
  refine Exists.intro b0 (fun b e => ?_)
  have hc := Found.Owf377.fg_hcBN f hf Lf hlf cf hLf hw jf dP (sgS f jf dP mF GF) (sgS_sgB f jf dP mF GF)
  have ⟨n0, h0⟩ := hc Dst b e
  refine Exists.intro n0 (fun n r1 hn hnN hmn hpw hmL hfuel => ?_)
  apply hyb_bound
  intro U hU
  have hUl := allBits_len _ _ hU
  have hsp := spec_D Tb Dst b0 hD f (layF f jf n) n (Lf n) (lgC n) r1 (mF n) (GF n)
    (pe b (n + ((n + 1) * n + (lgC n + r1)))) U (WF n) (hWF n) (hlf n) hnN rfl hmn (fun u hu => hfuel U u hUl hu)
  have g1 := glue1 _ (FG (kfG lgC) f) _ (layF f jf n) n (lgC n) r1 (mF n) (GF n) U hmn hmL hsp
  have g0 := glue0 _ (FG (kfG lgC) f) _ (layF f jf n) n (lgC n) r1 (mF n) (GF n) U hmn hmL hsp
  have hh0 := h0 (n + ((n + 1) * n + (lgC n + r1))) hn
    (adv n ((n + 1) * n + (lgC n + r1)) (Lf n) ((n + 1) * n) (lgC n) (mF n + GF n) (pow2 (lgC n)) U (WF n))
  have hs := sgS_at f jf dP mF GF _ n hnN hmn hpw
  rw [sumL_congr_mem _ _ _ (fun w _ => congrArg (fun q => bv q * _) (hs w)),
    sumL_congr_mem _ _ _ (fun w _ => congrArg (fun q => bv q * _) (hs w)), g1, g0] at hh0
  exact hh0

end Found.Owf394

#print axioms Found.Owf394.and_l
#print axioms Found.Owf394.and_r
#print axioms Found.Owf394.sgS_sgB
#print axioms Found.Owf394.sgS_at
#print axioms Found.Owf394.step_hyb
