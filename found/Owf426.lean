/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 426. found/Owf426 -- the light-output event and the heavy seeds for Gz
  (T332, Liu--Pass forward for general one-way functions, B6-f 9).

  Owf409 and Owf410 for Gz: the event QvZ (layer, guess word g0, at most K0 seeds per output),
  the output slice O of Gz outputs equals the seed slice, at most K0 event seeds per output,
  the event inside the seed slice, Ev <= QvZ + heavy, and the heavy part of Ev is at most
  #layer 7 2^r1 2^q 2^(K n) 2^(d L) / (K0 + 1).
    * QvZ, O_Gz, qKZ, q_sdZ, ev_leZ, heavy_EZ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf425

namespace Found.Owf426

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv count_mono)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf33 (bv_mul)
open Found.Owf37 (tk dp len_dp)
open Found.Owf48 (nOf)
open Found.Owf58 (Nl)
open Found.Owf81 (kI)
open Found.Owf123 (lgC)
open Found.Owf292 (count_or)
open Found.Owf394 (and_l and_r)
open Found.Owf408 (Ev bridge)
open Found.Owf409 (Sd Oc tk_app_le dp_app_le)
open Found.Owf410 (push3)
open Found.Owf420 (Gz)
open Found.Owf423 (preZ)

def QvZ (f : List Bool -> List Bool) (lay : List Bool -> Bool) (n L N K0 : Nat) (g0 w : List Bool) : Bool :=
  Ev lay n L g0 w && Nat.ble (preZ f N w) K0

section
variable (f : List Bool -> List Bool) (n r1 : Nat) (g0 : List Bool)

theorem O_Gz (s : List Bool) (hs : s.length = n + ((n + 1) * n + (lgC n + r1)))
    (hn : nOf (Nl kI) (Nl kI n + (lgC n + r1)) = n) :
    Oc n (lgC n) g0 (Gz f s) = Sd n (lgC n) g0 s := by
  have hl : s.length = Nl kI n + (lgC n + r1) := by rw [hs]; exact (Nat.add_assoc _ _ _).symm
  have key : forall a b : List Bool, Gz f s = a ++ b -> Exists fun E => Gz f s = a ++ E :=
    fun a b h => Exists.intro b h
  have ⟨E, hE⟩ := key (dp (nOf (Nl kI) s.length) s) _ rfl
  rw [hl, hn] at hE
  have hd : (dp n s).length = (n + 1) * n + (lgC n + r1) := len_dp n _ s hs
  have hd2 : (dp ((n + 1) * n) (dp n s)).length = lgC n + r1 := len_dp _ _ _ hd
  unfold Oc Sd
  rw [hE, dp_app_le _ _ _ (by rw [hd]; exact Nat.le_add_right _ _),
    tk_app_le _ _ _ (by rw [hd2]; exact Nat.le_add_right _ _)]

theorem qKZ (lay : List Bool -> Bool) (N K0 : Nat) (y : List Bool) :
    count (fun s => QvZ f lay n (lgC n) N K0 g0 s && beqL (Gz f s) y) (allBits N) <= K0 := by
  have h1 : count (fun s => QvZ f lay n (lgC n) N K0 g0 s && beqL (Gz f s) y) (allBits N) <=
      count (fun s => Nat.ble (count (fun w' => beqL (Gz f w') y) (allBits N)) K0 && beqL (Gz f s) y) (allBits N) := by
    refine count_mono _ _ (fun s hs => ?_) _
    have hq := and_r _ _ (and_l _ _ hs)
    have hy := and_r _ _ hs
    have e : Gz f s = y := Found.Owf2.beqL_eq _ _ hy
    unfold preZ at hq
    rw [e] at hq
    rw [hq, hy]
    rfl
  refine Nat.le_trans h1 ?_
  cases e : Nat.ble (count (fun w' => beqL (Gz f w') y) (allBits N)) K0 with
  | false =>
    exact Nat.le_trans (Nat.le_of_eq (Found.Owf292.count_false (fun s => false && beqL (Gz f s) y) (fun _ => rfl)
      (allBits N))) (Nat.zero_le _)
  | true =>
    exact Nat.le_trans (Nat.le_of_eq (Found.Owf3.count_ext (fun s => true && beqL (Gz f s) y) (fun s => beqL (Gz f s) y)
      (fun _ => rfl) (allBits N))) (Found.Owf48.ble_t _ _ e)

theorem q_sdZ (lay : List Bool -> Bool) (N K0 : Nat) (w : List Bool) (h : QvZ f lay n (lgC n) N K0 g0 w = true) :
    Sd n (lgC n) g0 w = true :=
  and_r _ _ (and_l _ _ h)

theorem ev_leZ (lay : List Bool -> Bool) (N K0 : Nat) :
    count (Ev lay n (lgC n) g0) (allBits N) <=
      count (QvZ f lay n (lgC n) N K0 g0) (allBits N) +
        count (fun w => Ev lay n (lgC n) g0 w && Nat.ble (K0 + 1) (preZ f N w)) (allBits N) := by
  refine Nat.le_trans (count_mono _ (fun w => QvZ f lay n (lgC n) N K0 g0 w ||
    (Ev lay n (lgC n) g0 w && Nat.ble (K0 + 1) (preZ f N w))) (fun w hw => ?_) _) (count_or _ _ _)
  unfold QvZ
  rw [hw]
  cases e : Nat.ble (preZ f N w) K0 with
  | true => rfl
  | false =>
    rw [Found.Owf126.ble_of_le _ _ (Found.Owf48.ble_f _ _ e)]
    rfl

end

section
variable (f : List Bool -> List Bool) (n L K d q r1 K0 : Nat)

theorem heavy_EZ (lay : List Bool -> Bool) (g0 : List Bool) (hlf : forall x, x.length = n -> (f x).length = L)
    (hd : d = n + 1 - K) (hsplit : (n + 1) * n = K * n + d * n) (hq : d * L + q = d * n)
    (hL : L <= n) (hKn : K <= n + 1) (hpow : pow2 n * 2 = pow2 K * pow2 d)
    (hn : Found.Owf48.nOf (Found.Owf58.Nl Found.Owf81.kI) (Found.Owf58.Nl Found.Owf81.kI n + (lgC n + r1)) = n)
    (hg : g0.length = lgC n) (hK : Found.Owf99.valB g0 = K)
    (hfib : forall x, x.length = n -> lay x = true -> Found.Owf360.fib f n x <= pow2 K) :
    count (fun w => Ev lay n (lgC n) g0 w && Nat.ble (K0 + 1) (preZ f (n + ((n + 1) * n + (lgC n + r1))) w))
        (allBits (n + ((n + 1) * n + (lgC n + r1)))) * (K0 + 1) <=
      count lay (allBits n) * (7 * pow2 r1 * pow2 q * (pow2 (K * n) * pow2 (d * L))) := by
  rw [<- sumL_bv, sumL_congr _ (fun w => bv (Ev lay n (lgC n) g0 w) *
    bv (Nat.ble (K0 + 1) (preZ f (n + ((n + 1) * n + (lgC n + r1))) w))) (fun w => (bv_mul _ _).symm) _,
    bridge lay n (lgC n) r1 K d hsplit g0 hg, <- sumL_mulR, <- sumL_bv, <- sumL_mulR]
  refine sumL_mono _ _ _ (fun x hx => ?_)
  rw [Found.Owf10.mul_assoc']
  cases e : lay x with
  | false =>
    show 0 * _ <= 0 * _
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | true =>
    show 1 * _ <= 1 * _
    rw [Nat.one_mul, Nat.one_mul, push3]
    exact Found.Owf425.heavy_seedsZ f n L K d q r1 K0 hlf hd hq hL hKn hpow hn x g0 (allBits_len n x hx) hg hK
      (hfib x (allBits_len n x hx) e)

end

end Found.Owf426

#print axioms Found.Owf426.O_Gz
#print axioms Found.Owf426.qKZ
#print axioms Found.Owf426.q_sdZ
#print axioms Found.Owf426.ev_leZ
#print axioms Found.Owf426.heavy_EZ
