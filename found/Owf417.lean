/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 417. found/Owf417 -- one layer, one guess: the generator errs the decider on many
  strings (T332, Liu--Pass forward for general one-way functions, B6 11).

  For an input length n, a layer jn (fibres in (2^jn, 2^(jn+1)]), a guess K = m + G with
  m + 12 <= jn < K, d = n + 1 - K, seeds of length N = n + ((n+1) n + (lgC n + dL + q)),
  the test T o = Tg <o, Wt> and the hybrid inequality of Owf394.step_hyb at this length, the
  light-output event Q (layer, guess word g0, at most 63 seeds per output) satisfies
      #Q <= 2 (1 + 2 63) #err
  for any decider out whose correct answers agree with T (Owf407.fwd_coreS).  The pieces:
  Owf411.hh_count, Owf398.hh0_stat with Owf415.lin_hs, Owf402.uni_I0 with Owf415.pull6/const5
  and Owf412.out_count, Owf414.chain_arith, Owf409/410/416 for the counts, Owf413.hf_arith.
    * fib_K: on the layer, fib x <= 2^K;
    * sd_pos: the seed slice is non-empty;
    * fwd_layer.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf416

namespace Found.Owf417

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
open Found.Owf379 (Gf)
open Found.Owf387 (hh)
open Found.Owf390 (JAT)
open Found.Owf391 (q6 t3)
open Found.Owf395 (Tb)
open Found.Owf404 (pre)
open Found.Owf408 (Ev)
open Found.Owf409 (Sd Oc Qv)
open Found.Owf415 (cnt)
open Found.Owf416 (Rv Xv)

theorem fib_K (f : List Bool -> List Bool) (n jn K : Nat) (hjK : jn + 1 <= K) (x : List Bool)
    (hx : ql f n jn (f x) = true) : Found.Owf360.fib f n x <= pow2 K := by
  have h := Found.Owf360.fib_up f n x
  rw [Found.Owf364.lay_of f n jn x hx] at h
  exact Nat.le_trans h (Found.Owf5.pow2_mono _ _ hjK)

theorem sd_pos (c R X : Nat) (h : c * 2 = R * X) (hR : 1 <= R) (hX : 1 <= X) : 1 <= c := by
  cases c with
  | zero =>
    have h1 : 1 * 1 <= R * X := Nat.mul_le_mul hR hX
    rw [<- h] at h1
    exact Nat.noConfusion (Nat.le_zero.mp h1)
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

theorem pw_X (n m G d : Nat) (hpow : pow2 n * 2 = pow2 (m + G) * pow2 d) : pow2 n * 2 = Xv m G d := by
  rw [hpow, Found.Owf5.pow2_add]
  unfold Xv
  lib_nat

theorem X_pos (m G d : Nat) : 1 <= Xv m G d :=
  Nat.mul_le_mul (Nat.mul_le_mul (Found.Owf1.pow2_pos G) (Found.Owf1.pow2_pos m)) (Found.Owf1.pow2_pos d)

theorem R_pos (n m G d r1 : Nat) : 1 <= Rv n m G d r1 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Found.Owf1.pow2_pos _) (Found.Owf1.pow2_pos _))
    (Found.Owf1.pow2_pos _)) (Found.Owf1.pow2_pos _)

theorem q_ev (Q E T : Bool) (h : ((E && Q) && T) = true) : (E && T) = true := by
  cases E <;> cases Q <;> cases T <;> first | rfl | exact h

theorem fwd_layer (f : List Bool -> List Bool) (n m G d L q jn E : Nat) (Tg : List Bool -> Bool) (Wt g0 : List Bool)
    (Rd : List Bool -> Option (List Bool)) (out : List Bool -> Option (List Bool))
    (hd : d = n + 1 - (m + G)) (hKd : (m + G) + d = n + 1) (hsplit : (n + 1) * n = (m + G) * n + d * n)
    (hpow : pow2 n * 2 = pow2 (m + G) * pow2 d)
    (hlf : forall x, x.length = n -> (f x).length = L) (hr1 : (n + 1) * L <= d * L + q)
    (hn : Found.Owf48.nOf (Found.Owf58.Nl Found.Owf81.kI) (Found.Owf58.Nl Found.Owf81.kI n + (lgC n + (d * L + q))) = n)
    (hg0 : g0.length = lgC n) (hK : Found.Owf99.valB g0 = m + G) (hKn : m + G <= n + 1)
    (hjm : m + 2 * 6 <= jn) (hjK : jn + 1 <= m + G)
    (hKl : pow2 d * pow2 (jn + 1) * pow2 (2 * 6) <= count (fun x => ql f n jn (f x)) (allBits n))
    (hE : 1 <= E)
    (hP : 16 * (pow2 n * pow2 ((n + 1) * n + (lgC n + (d * L + q)))) <=
      E * (count (fun x => ql f n jn (f x)) (allBits n) * Rv n m G d (d * L + q)))
    (hSH : hh (fun x s2 z p v => Tb Tg (q6 (f x) s2 z p v (t3 g0 (tr d) Wt))) (fun x => ql f n jn (f x)) n (d * L + q)
        (d * n) m G (pow2 n * pow2 ((n + 1) * n + (lgC n + (d * L + q)))) G * pow2 G * (E + E) <=
      hh (fun x s2 z p v => Tb Tg (q6 (f x) s2 z p v (t3 g0 (tr d) Wt))) (fun x => ql f n jn (f x)) n (d * L + q)
        (d * n) m G (pow2 n * pow2 ((n + 1) * n + (lgC n + (d * L + q)))) 0 * (E + E) +
        pow2 G * (pow2 (n + ((n + 1) * n + (lgC n + (d * L + q)))) * pow2 (n + ((n + 1) * n + (lgC n + (d * L + q)))) * 2))
    (hT : forall x, okB (kOf Rd (n + ((n + 1) * n + (lgC n + (d * L + q))))) out x = true ->
      Tg (enc x (enc Wt [])) = Nat.ble (kOf Rd (n + ((n + 1) * n + (lgC n + (d * L + q)))) x)
        (n + ((n + 1) * n + (lgC n + (d * L + q)))))
    (hR : forall x dd, x.length = n + ((n + 1) * n + (lgC n + (d * L + q))) + 1 ->
      dd.length <= n + ((n + 1) * n + (lgC n + (d * L + q))) ->
      hit Rd x dd = true -> dd.length = n + ((n + 1) * n + (lgC n + (d * L + q))) /\ Gf f dd = x)
    (hG : forall s, s.length = n + ((n + 1) * n + (lgC n + (d * L + q))) -> hit Rd (Gf f s) s = true) :
    count (Qv f (fun x => ql f n jn (f x)) n (lgC n) (n + ((n + 1) * n + (lgC n + (d * L + q)))) 63 g0)
        (allBits (n + ((n + 1) * n + (lgC n + (d * L + q))))) <=
      2 * (1 + 2 * 63) * count (errB (kOf Rd (n + ((n + 1) * n + (lgC n + (d * L + q))))) out)
        (allBits (n + ((n + 1) * n + (lgC n + (d * L + q))) + 1)) := by
  -- names
  have hsplit' : (n + 1) * n = (m + G) * n + (n + 1 - (m + G)) * n := by rw [<- hd]; exact hsplit
  have hHC := Found.Owf411.hh_count f n (d * L + q) Tg Wt g0 (fun x => ql f n jn (f x)) m G
    (pow2 n * pow2 ((n + 1) * n + (lgC n + (d * L + q)))) L hlf hr1 hg0 hK hKn hsplit' hn
  rw [<- hd] at hHC
  rw [hHC] at hSH
  -- first statistical step
  have hHS0 := Found.Owf398.hh0_stat f n m G (fun y s2 z p v => Tb Tg (q6 y s2 z p v (t3 g0 (tr d) Wt)))
    (fun _ => jn) (d * L + q) (d * n) (pow2 n * pow2 ((n + 1) * n + (lgC n + (d * L + q)))) 6 hjm
  have hHS := Nat.le_trans hHS0 (Nat.le_of_eq (Found.Owf415.lin_hs (fun x => ql f n jn (f x))
    (fun x s2 z R u => Found.Owf398.I0 f n m G (fun y s2 z p v => Tb Tg (q6 y s2 z p v (t3 g0 (tr d) Wt))) x s2 z R u)
    (pow2 6) (pow2 (m * n) * pow2 m) (pow2 n * pow2 ((n + 1) * n + (lgC n + (d * L + q))))
    (allBits n) (allBits (d * L + q)) (allBits (d * n)) (allBits (G * n)) (allBits G)))
  -- second statistical step
  have hUI0 := Found.Owf402.uni_I0 f n m G L jn d 6 q (d * n)
    (fun y s2 z p v => Tb Tg (q6 y s2 z p v (t3 g0 (tr d) Wt)))
    (fun s2 z h v y => Tg (enc (((h ++ z) ++ (g0 ++ s2)) ++ (v ++ y)) (enc Wt []))) hlf
    (fun y s2 z h v => Found.Owf395.Tb_val Tg y s2 z h v g0 Wt d) hKl
  rw [Found.Owf415.pull6, Found.Owf415.const5,
    <- Found.Owf412.out_count n (d * L + q) m G d Tg Wt g0 hg0 hKd hsplit,
    Found.Owf416.f2 n m G d L q (d * L + q) _ rfl] at hUI0
  -- the chain
  have hch := Found.Owf414.chain_arith _ _ _ E _ _ _ (pow2 6) _ _ _ _ _ _ _ (Xv m G d) (Rv n m G d (d * L + q))
    (Nat.mul_le_mul (Found.Owf1.pow2_pos n) (Found.Owf1.pow2_pos _)) (Found.Owf1.pow2_pos 6) hSH hHS hUI0 rfl
    (Found.Owf416.f1 n m G d (d * L + q)) rfl (Found.Owf416.f3 n _)
  -- counts
  have hcE := Found.Owf416.f4 (fun x => ql f n jn (f x)) n m G d (d * L + q) g0 hg0 hsplit
  have hc := Found.Owf409.ev_le f n g0 (fun x => ql f n jn (f x)) (n + ((n + 1) * n + (lgC n + (d * L + q)))) 63
  have hhv := Found.Owf416.f7 n m G d L q (d * L + q) _ _ rfl
    (Found.Owf410.heavy_E f n L (m + G) d q (d * L + q) 63 (fun x => ql f n jn (f x)) g0 hlf hd hsplit rfl hr1 hKn
      hpow hn hg0 hK (fun x _ hx => fib_K f n jn (m + G) hjK x hx))
  rw [<- hcE] at hhv
  have hu := Found.Owf416.f6 n (d * L + q) m G d Tg Wt g0 hg0 hKd hsplit
  have hS := Found.Owf416.f5 n m G d (d * L + q) g0 hg0 hsplit (pw_X n m G d hpow)
  rw [<- hcE] at hP
  have hb : count (fun s => Qv f (fun x => ql f n jn (f x)) n (lgC n) (n + ((n + 1) * n + (lgC n + (d * L + q)))) 63 g0 s &&
        Tg (enc (Gf f s) (enc Wt []))) (allBits (n + ((n + 1) * n + (lgC n + (d * L + q))))) <=
      count (fun w => Ev (fun x => ql f n jn (f x)) n (lgC n) g0 w && Tg (enc (Gf f w) (enc Wt [])))
        (allBits (n + ((n + 1) * n + (lgC n + (d * L + q))))) :=
    Found.Owf2.count_mono _ _ (fun s hs => q_ev _ _ _ hs) _
  have hf := Found.Owf413.hf_arith _ _ _ _ _ _ _ _ _ _ _ E (X_pos m G d) hE hch hb hcE hc hhv hu hS hP
  refine Found.Owf407.fwd_coreS Rd (n + ((n + 1) * n + (lgC n + (d * L + q)))) (Gf f) out 63 _
    (Oc n (lgC n) g0) (Sd n (lgC n) g0) (fun o => Tg (enc o (enc Wt []))) hT hR hG
    (fun s hs => by rw [Found.Owf379.len_Gf, hs])
    (Found.Owf409.qK f n g0 (fun x => ql f n jn (f x)) _ 63)
    (fun s hs h => by rw [Found.Owf409.O_Gf f n (d * L + q) g0 s hs hn] at h; exact h)
    (Found.Owf409.q_sd f n g0 (fun x => ql f n jn (f x)) _ 63)
    (sd_pos _ _ _ hS (R_pos n m G d (d * L + q)) (X_pos m G d)) hf

end Found.Owf417

#print axioms Found.Owf417.fib_K
#print axioms Found.Owf417.sd_pos
#print axioms Found.Owf417.pw_X
#print axioms Found.Owf417.X_pos
#print axioms Found.Owf417.R_pos
#print axioms Found.Owf417.q_ev
#print axioms Found.Owf417.fwd_layer
