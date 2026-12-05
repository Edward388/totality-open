/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 429. found/Owf429 -- one layer and one guess: the decider errs on a constant share
  of the layer event (T332, Liu--Pass forward for general one-way functions, B6-f 12).

  Under the hypotheses of Owf428.fwd_layerZ, the light event is most of the layer event
  (Owf426.ev_leZ, heavy_EZ: 64 #heavy <= 7 #Ev) and #Ev = #layer R (Owf416.f4), so
      57 #layer R <= 64 254 #err.
    * low_arith, fwd_errs.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf428

namespace Found.Owf429


open Found.Pnp4 (enc)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf20 (rT)
open Found.Owf123 (lgC)
open Found.Owf292 (hit kOf)
open Found.Owf342 (okB errB)
open Found.Owf364 (ql)
open Found.Owf420 (Gz)
open Found.Owf387 (hh)
open Found.Owf390 (JAT)
open Found.Owf391 (q6 t3)
open Found.Owf421 (TbZ)
open Found.Owf404 (pre)
open Found.Owf408 (Ev)
open Found.Owf409 (Sd Oc)
open Found.Owf415 (cnt)
open Found.Owf416 (Rv Xv)

theorem low_arith (cE cQ hv e : Nat) (hc : cE <= cQ + hv) (hh : hv * 64 <= 7 * cE) (hq : 64 * cQ <= e) :
    57 * cE <= e := by
  have h1 : 7 * cE + 57 * cE <= 7 * cE + 64 * cQ := by
    have h2 : 64 * cE <= 64 * cQ + hv * 64 := by
      refine Nat.le_trans (Nat.mul_le_mul_left 64 hc) (Nat.le_of_eq ?_)
      generalize cQ = a
      generalize hv = b
      lib_nat
    have h3 := Nat.le_trans h2 (Nat.add_le_add_left hh (64 * cQ))
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h3 (Nat.le_of_eq ?_))
    · generalize cE = a
      lib_nat
    · generalize cE = a
      generalize cQ = b
      lib_nat
  exact Nat.le_trans (Found.Owf3.add_cancel_le _ _ _ h1) hq

theorem fwd_errs (f : List Bool -> List Bool) (n m G d L q r1 jn E : Nat) (Tg : List Bool -> Bool) (Wt g0 : List Bool)
    (Rd : List Bool -> Option (List Bool)) (out : List Bool -> Option (List Bool))
    (hd : d = n + 1 - (m + G)) (hKd : (m + G) + d = n + 1) (hsplit : (n + 1) * n = (m + G) * n + d * n)
    (hpow : pow2 n * 2 = pow2 (m + G) * pow2 d)
    (hlf : forall x, x.length = n -> (f x).length = L)
    (hL : L <= n) (hq : d * L + q = d * n)
    (hn : Found.Owf48.nOf (Found.Owf58.Nl Found.Owf81.kI) (Found.Owf58.Nl Found.Owf81.kI n + (lgC n + r1)) = n)
    (hg0 : g0.length = lgC n) (hK : Found.Owf99.valB g0 = m + G) (hKn : m + G <= n + 1)
    (hjm : m + 2 * 6 <= jn) (hjK : jn + 1 <= m + G)
    (hKl : pow2 d * pow2 (jn + 1) * pow2 (2 * 6) <= count (fun x => ql f n jn (f x)) (allBits n))
    (hE : 1 <= E)
    (hP : 16 * (pow2 n * pow2 ((n + 1) * n + (lgC n + r1))) <=
      E * (count (fun x => ql f n jn (f x)) (allBits n) * Rv n m G d r1))
    (hSH : hh (fun x s2 z p v => TbZ Tg (q6 (f x) s2 z p v (t3 g0 (tr d) Wt))) (fun x => ql f n jn (f x)) n r1
        (d * n) m G (pow2 n * pow2 ((n + 1) * n + (lgC n + r1))) G * pow2 G * (E + E) <=
      hh (fun x s2 z p v => TbZ Tg (q6 (f x) s2 z p v (t3 g0 (tr d) Wt))) (fun x => ql f n jn (f x)) n r1
        (d * n) m G (pow2 n * pow2 ((n + 1) * n + (lgC n + r1))) 0 * (E + E) +
        pow2 G * (pow2 (n + ((n + 1) * n + (lgC n + r1))) * pow2 (n + ((n + 1) * n + (lgC n + r1))) * 2))
    (hT : forall x, okB (kOf Rd (n + ((n + 1) * n + (lgC n + r1)))) out x = true ->
      Tg (enc x (enc Wt [])) = Nat.ble (kOf Rd (n + ((n + 1) * n + (lgC n + r1))) x)
        (n + ((n + 1) * n + (lgC n + r1))))
    (hR : forall x dd, x.length = n + ((n + 1) * n + (lgC n + r1)) + 1 ->
      dd.length <= n + ((n + 1) * n + (lgC n + r1)) ->
      hit Rd x dd = true -> dd.length = n + ((n + 1) * n + (lgC n + r1)) /\ Gz f dd = x)
    (hG : forall s, s.length = n + ((n + 1) * n + (lgC n + r1)) -> hit Rd (Gz f s) s = true) :
    57 * (count (fun x => ql f n jn (f x)) (allBits n) * Rv n m G d r1) <=
      64 * (2 * (1 + 2 * 63) * count (errB (kOf Rd (n + ((n + 1) * n + (lgC n + r1)))) out)
        (allBits (n + ((n + 1) * n + (lgC n + r1)) + 1))) := by
  have hQ := Found.Owf428.fwd_layerZ f n m G d L q r1 jn E Tg Wt g0 Rd out hd hKd hsplit hpow hlf hL hq hn hg0 hK hKn hjm hjK hKl hE hP hSH hT hR hG
  have hsplit' : (n + 1) * n = (m + G) * n + (n + 1 - (m + G)) * n := by rw [<- hd]; exact hsplit
  have hcE := Found.Owf416.f4 (fun x => ql f n jn (f x)) n m G d r1 g0 hg0 hsplit
  have hc := Found.Owf426.ev_leZ f n g0 (fun x => ql f n jn (f x)) (n + ((n + 1) * n + (lgC n + r1))) 63
  have hhv := Found.Owf428.f7Z n m G d L q r1 _ _ hq
    (Found.Owf426.heavy_EZ f n L (m + G) d q r1 63 (fun x => ql f n jn (f x)) g0 hlf hd hsplit hq hL hKn
      hpow hn hg0 hK (fun x _ hx => Found.Owf417.fib_K f n jn (m + G) hjK x hx))
  rw [<- hcE] at hhv
  rw [hcE] at hc hhv
  exact low_arith _ _ _ _ hc hhv (Nat.mul_le_mul_left 64 hQ)

end Found.Owf429

#print axioms Found.Owf429.low_arith
#print axioms Found.Owf429.fwd_errs
