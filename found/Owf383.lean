/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 383. found/Owf383 -- one block of the hard-core sums as one hybrid step
  (T332, Liu--Pass forward for general one-way functions, C2e (b3) 4).

  For a fixed x, guess field g and rest s2, chaining Owf380 (the vector r of the whole input
  reduced to its x part) and Owf382 (the seed split): if the distinguisher answers
  Phi hc rx (b' xor <s, r'>) on Y hc ++ ((rx ++ r') ++ [b']), s = hc ++ (g ++ s2), and Phi is the
  hybrid test with tail u, then
    * blk1: sum_hc sum_r gB = (sum_z H1u (Tz z) x k i u) 2^n 2^|s|;
    * blk0: sum_hc sum_r uB = (sum_z H0u (Tz z) x k i u) 2^n 2^|s|.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf382

namespace Found.Owf383

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Owf7 (xb)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (ip)
open Found.Owf20 (rT)
open Found.Owf37 (len_app)
open Found.Owf89 (gB uB)
open Found.Owf374 (JA)
open Found.Owf382 (H1u H0u hc_sum1 hc_sum0)

theorem blk1 (d : List Bool -> Bool) (Y : List Bool -> List Bool) (x gs : List Bool) (k i zl : Nat)
    (u : List Bool) (Tz : List Bool -> List Bool -> List Bool -> Bool) (Phi : List Bool -> List Bool -> Bool -> Bool)
    (heq : (x.length + 1) * x.length = k * x.length + (x.length + (i * x.length + zl)))
    (hd : forall hc, hc.length = (x.length + 1) * x.length -> forall rx r', rx.length = x.length ->
      r'.length = (hc ++ gs).length -> forall b' : Bool,
      d (Y hc ++ ((rx ++ r') ++ [b'])) = Phi hc rx (xb b' (ip (hc ++ gs) r')))
    (hPhi : forall a r0 R' z, a.length = k * x.length -> r0.length = x.length -> R'.length = i * x.length ->
      z.length = zl -> forall rx b,
      Phi (a ++ (r0 ++ (R' ++ z))) rx b = Tz z (JA k (i + 1) x a (rx ++ R')) (rT k x a ++ (b :: u))) :
    sumL (fun hc => sumL (gB d (Y hc) (x ++ (hc ++ gs))) (allBits (x.length + ((x.length + 1) * x.length + gs.length))))
        (allBits ((x.length + 1) * x.length)) =
      sumL (fun z => H1u (Tz z) x k i u) (allBits zl) * pow2 x.length * pow2 ((x.length + 1) * x.length + gs.length) := by
  have step : forall hc, InL hc (allBits ((x.length + 1) * x.length)) ->
      sumL (gB d (Y hc) (x ++ (hc ++ gs))) (allBits (x.length + ((x.length + 1) * x.length + gs.length))) =
        sumL (fun rx => bv (Phi hc rx (ip x rx))) (allBits x.length) * pow2 ((x.length + 1) * x.length + gs.length) := by
    intro hc hm
    have hl := allBits_len _ hc hm
    have hs : (hc ++ gs).length = (x.length + 1) * x.length + gs.length := by rw [len_app, hl]
    have := Found.Owf380.gB_sum d (Y hc) x (hc ++ gs) (Phi hc) (fun rx r' hrx hr' b' => hd hc hl rx r' hrx hr' b')
    rw [hs] at this
    exact this
  rw [sumL_congr_mem _ _ _ step, sumL_mulR, heq, hc_sum1 x k i zl u Tz Phi hPhi]

theorem blk0 (d : List Bool -> Bool) (Y : List Bool -> List Bool) (x gs : List Bool) (k i zl : Nat)
    (u : List Bool) (Tz : List Bool -> List Bool -> List Bool -> Bool) (Phi : List Bool -> List Bool -> Bool -> Bool)
    (heq : (x.length + 1) * x.length = k * x.length + (x.length + (i * x.length + zl)))
    (hd : forall hc, hc.length = (x.length + 1) * x.length -> forall rx r', rx.length = x.length ->
      r'.length = (hc ++ gs).length -> forall b' : Bool,
      d (Y hc ++ ((rx ++ r') ++ [b'])) = Phi hc rx (xb b' (ip (hc ++ gs) r')))
    (hPhi : forall a r0 R' z, a.length = k * x.length -> r0.length = x.length -> R'.length = i * x.length ->
      z.length = zl -> forall rx b,
      Phi (a ++ (r0 ++ (R' ++ z))) rx b = Tz z (JA k (i + 1) x a (rx ++ R')) (rT k x a ++ (b :: u))) :
    sumL (fun hc => sumL (uB d (Y hc)) (allBits (x.length + ((x.length + 1) * x.length + gs.length))))
        (allBits ((x.length + 1) * x.length)) =
      sumL (fun z => H0u (Tz z) x k i u) (allBits zl) * pow2 x.length * pow2 ((x.length + 1) * x.length + gs.length) := by
  have step : forall hc, InL hc (allBits ((x.length + 1) * x.length)) ->
      sumL (uB d (Y hc)) (allBits (x.length + ((x.length + 1) * x.length + gs.length))) =
        sumL (fun rx => bv (Phi hc rx false) + bv (Phi hc rx true)) (allBits x.length) *
          pow2 ((x.length + 1) * x.length + gs.length) := by
    intro hc hm
    have hl := allBits_len _ hc hm
    have hs : (hc ++ gs).length = (x.length + 1) * x.length + gs.length := by rw [len_app, hl]
    have := Found.Owf380.uB_sum d (Y hc) x (hc ++ gs) (Phi hc) (fun rx r' hrx hr' b' => hd hc hl rx r' hrx hr' b')
    rw [hs] at this
    exact this
  rw [sumL_congr_mem _ _ _ step, sumL_mulR, heq, hc_sum0 x k i zl u Tz Phi hPhi]

end Found.Owf383

#print axioms Found.Owf383.blk1
#print axioms Found.Owf383.blk0
