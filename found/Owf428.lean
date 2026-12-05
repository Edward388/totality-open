/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 428. found/Owf428 -- one layer, one guess: the generator Gz errs the decider on
  many strings (T332, Liu--Pass forward for general one-way functions, B6-f 11).

  Owf417 for Gz (Owf420): the second hash is seeded by the tail z of the first hash seed
  (d n = d L + q bits, L = |f x| <= n), so the tail s2 of length r1 is free and the hypothesis
  n = nOf (Nl kI) N holds for every seed length.  With the hybrid inequality of
  Owf394.step_hyb for the test TbZ, the layer size and the polynomial E:
      #QvZ <= 2 (1 + 2 63) #err.
  Pieces: Owf427.hh_countZ, Owf398.hh0_stat, Owf415.lin_hs, Owf422.uni_I0Z, Owf415.pull6/const5,
  Owf412.out_count, Owf414.chain_arith, Owf416 counts, Owf426 event, Owf413.hf_arith,
  Owf407.fwd_coreS.
    * f2Z, f7Z: the bookkeeping with the hash seed z;
    * fwd_layerZ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf427

namespace Found.Owf428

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

theorem f2Z (n m G d L q r1 Kl : Nat) (hq : d * L + q = d * n) :
    Found.Owf415.cnt (allBits r1) * (Found.Owf415.cnt (allBits (G * n)) * (Found.Owf415.cnt (allBits G) *
      (Found.Owf415.cnt (allBits (m * n)) * (Found.Owf415.cnt (allBits m) *
        (pow2 q * (pow2 (d * L) * pow2 d * Kl)))))) = Kl * Rv n m G d r1 * Xv m G d := by
  rw [Found.Owf416.cntA, Found.Owf416.cntA, Found.Owf416.cntA, Found.Owf416.cntA, Found.Owf416.cntA]
  unfold Rv Xv
  rw [<- hq, Found.Owf5.pow2_add]
  lib_nat

theorem f7Z (n m G d L q r1 Kl hv : Nat) (hq : d * L + q = d * n)
    (h : hv * (63 + 1) <= Kl * (7 * pow2 r1 * pow2 q * (pow2 ((m + G) * n) * pow2 (d * L)))) :
    hv * 64 <= 7 * (Kl * Rv n m G d r1) := by
  refine Nat.le_trans h (Nat.le_of_eq ?_)
  unfold Rv
  rw [<- hq, Found.Owf5.pow2_add, Found.Owf3.add_mul', Found.Owf5.pow2_add]
  lib_nat

theorem fwd_layerZ (f : List Bool -> List Bool) (n m G d L q r1 jn E : Nat) (Tg : List Bool -> Bool) (Wt g0 : List Bool)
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
    count (Found.Owf426.QvZ f (fun x => ql f n jn (f x)) n (lgC n) (n + ((n + 1) * n + (lgC n + r1))) 63 g0)
        (allBits (n + ((n + 1) * n + (lgC n + r1)))) <=
      2 * (1 + 2 * 63) * count (errB (kOf Rd (n + ((n + 1) * n + (lgC n + r1)))) out)
        (allBits (n + ((n + 1) * n + (lgC n + r1)) + 1)) := by
  -- names
  have hsplit' : (n + 1) * n = (m + G) * n + (n + 1 - (m + G)) * n := by rw [<- hd]; exact hsplit
  have hHC := Found.Owf427.hh_countZ f n r1 Tg Wt g0 (fun x => ql f n jn (f x)) m G
    (pow2 n * pow2 ((n + 1) * n + (lgC n + r1))) L hlf hL hg0 hK hKn hsplit' hn
  rw [<- hd] at hHC
  rw [hHC] at hSH
  -- first statistical step
  have hHS0 := Found.Owf398.hh0_stat f n m G (fun y s2 z p v => TbZ Tg (q6 y s2 z p v (t3 g0 (tr d) Wt)))
    (fun _ => jn) r1 (d * n) (pow2 n * pow2 ((n + 1) * n + (lgC n + r1))) 6 hjm
  have hHS := Nat.le_trans hHS0 (Nat.le_of_eq (Found.Owf415.lin_hs (fun x => ql f n jn (f x))
    (fun x s2 z R u => Found.Owf398.I0 f n m G (fun y s2 z p v => TbZ Tg (q6 y s2 z p v (t3 g0 (tr d) Wt))) x s2 z R u)
    (pow2 6) (pow2 (m * n) * pow2 m) (pow2 n * pow2 ((n + 1) * n + (lgC n + r1)))
    (allBits n) (allBits r1) (allBits (d * n)) (allBits (G * n)) (allBits G)))
  -- second statistical step
  have hUI0 := Found.Owf422.uni_I0Z f n m G L jn d 6 q
    (fun y s2 z p v => TbZ Tg (q6 y s2 z p v (t3 g0 (tr d) Wt)))
    (fun s2 z h v y => Tg (enc (((h ++ z) ++ (g0 ++ s2)) ++ (v ++ y)) (enc Wt []))) r1 hlf
    (fun y s2 z h v => Found.Owf421.TbZ_val Tg y s2 z h v g0 Wt d) hKl
  rw [hq] at hUI0
  rw [Found.Owf415.pull6, Found.Owf415.const5,
    <- Found.Owf412.out_count n r1 m G d Tg Wt g0 hg0 hKd hsplit,
    f2Z n m G d L q r1 _ hq] at hUI0
  -- the chain
  have hch := Found.Owf414.chain_arith _ _ _ E _ _ _ (pow2 6) _ _ _ _ _ _ _ (Xv m G d) (Rv n m G d r1)
    (Nat.mul_le_mul (Found.Owf1.pow2_pos n) (Found.Owf1.pow2_pos _)) (Found.Owf1.pow2_pos 6) hSH hHS hUI0 rfl
    (Found.Owf416.f1 n m G d r1) rfl (Found.Owf416.f3 n _)
  -- counts
  have hcE := Found.Owf416.f4 (fun x => ql f n jn (f x)) n m G d r1 g0 hg0 hsplit
  have hc := Found.Owf426.ev_leZ f n g0 (fun x => ql f n jn (f x)) (n + ((n + 1) * n + (lgC n + r1))) 63
  have hhv := f7Z n m G d L q r1 _ _ hq
    (Found.Owf426.heavy_EZ f n L (m + G) d q r1 63 (fun x => ql f n jn (f x)) g0 hlf hd hsplit hq hL hKn
      hpow hn hg0 hK (fun x _ hx => Found.Owf417.fib_K f n jn (m + G) hjK x hx))
  rw [<- hcE] at hhv
  have hu := Found.Owf416.f6 n r1 m G d Tg Wt g0 hg0 hKd hsplit
  have hS := Found.Owf416.f5 n m G d r1 g0 hg0 hsplit (Found.Owf417.pw_X n m G d hpow)
  rw [<- hcE] at hP
  have hb : count (fun s => Found.Owf426.QvZ f (fun x => ql f n jn (f x)) n (lgC n) (n + ((n + 1) * n + (lgC n + r1))) 63 g0 s &&
        Tg (enc (Gz f s) (enc Wt []))) (allBits (n + ((n + 1) * n + (lgC n + r1)))) <=
      count (fun w => Ev (fun x => ql f n jn (f x)) n (lgC n) g0 w && Tg (enc (Gz f w) (enc Wt [])))
        (allBits (n + ((n + 1) * n + (lgC n + r1)))) :=
    Found.Owf2.count_mono _ _ (fun s hs => Found.Owf417.q_ev _ _ _ hs) _
  have hf := Found.Owf413.hf_arith _ _ _ _ _ _ _ _ _ _ _ E (Found.Owf417.X_pos m G d) hE hch hb hcE hc hhv hu hS hP
  refine Found.Owf407.fwd_coreS Rd (n + ((n + 1) * n + (lgC n + r1))) (Gz f) out 63 _
    (Oc n (lgC n) g0) (Sd n (lgC n) g0) (fun o => Tg (enc o (enc Wt []))) hT hR hG
    (fun s hs => by rw [Found.Owf420.len_Gz f, hs])
    (Found.Owf426.qKZ f n g0 (fun x => ql f n jn (f x)) _ 63)
    (fun s hs h => by rw [Found.Owf426.O_Gz f n r1 g0 s hs hn] at h; exact h)
    (Found.Owf426.q_sdZ f n g0 (fun x => ql f n jn (f x)) _ 63)
    (Found.Owf417.sd_pos _ _ _ hS (Found.Owf417.R_pos n m G d r1) (Found.Owf417.X_pos m G d)) hf

end Found.Owf428

#print axioms Found.Owf428.f2Z
#print axioms Found.Owf428.f7Z
#print axioms Found.Owf428.fwd_layerZ
