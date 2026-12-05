/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 102. found/Owf102 -- the second hash h2 on the windowed real source.  For a block map
  G with outputs of one length, the block preimage count pcB G K u is a function of G u, so the
  real window
      rwin(W) = [R Lam + t <= sum_i clog(pcB(W_i)^R)]
  is a function of the t-fold output Gt W; every class {W' in window : Gt W' = Gt W} is a full
  class, of size prod_i pcB(W_i) >= 2^Lam (piece 94 and the lower window).  The conditional
  leftover hash lemma (piece 97) then says that (s, Gt W, h_s W) is 2^(-e)-close to
  (s, Gt W, uniform) on the window once 2^m 2^(2e) <= 2^Lam.
    * pcB_congr: equal outputs have equal counts;
    * bsum_congr_Gt: block sums of output functions agree on equal t-fold outputs;
    * rwin, rwin_cls: the real window and its class sizes;
    * h2_lhl: the extractor inequality for h2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf101

namespace Found.Owf102

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf20 (rT)
open Found.Owf37 (tk dp len_tk len_dp app_cancel)
open Found.Owf83 (bl bsum bprod ble_le)
open Found.Owf94 (Gt pcB prod_pc len_Gt)
open Found.Owf95 (pcB_pos)
open Found.Owf97 (cond_lhl)
open Found.Owf101 (gRh lo_win_h)

theorem pcB_congr (G : List Bool -> List Bool) (K : Nat) (u u' : List Bool) (h : G u' = G u) :
    pcB G K u' = pcB G K u := by
  unfold pcB
  rw [h]

section win
variable (G : List Bool -> List Bool) (K L : Nat) (hG : forall u, u.length = K -> (G u).length = L)

include hG in
theorem bsum_congr_Gt (g : List Bool -> Nat) (hg : forall u u', G u' = G u -> g u' = g u) :
    forall t (W W' : List Bool), W.length = bl K t -> W'.length = bl K t ->
      Gt G K t W' = Gt G K t W -> bsum K g t W' = bsum K g t W
  | 0, _, _, _, _, _ => rfl
  | t + 1, W, W', hW, hW', he => by
    have h1 := len_tk K (bl K t) W hW
    have h1' := len_tk K (bl K t) W' hW'
    have ⟨ea, eb⟩ := app_cancel (G (tk K W')) (G (tk K W)) (Gt G K t (dp K W')) (Gt G K t (dp K W))
      ((hG _ h1').trans (hG _ h1).symm) he
    show g (tk K W') + bsum K g t (dp K W') = g (tk K W) + bsum K g t (dp K W)
    rw [hg _ _ ea, bsum_congr_Gt g hg t (dp K W) (dp K W') (len_dp K (bl K t) W hW) (len_dp K (bl K t) W' hW') eb]

/-- The real window. -/
def rwin (R Lam t : Nat) (W : List Bool) : Bool :=
  Nat.ble (R * Lam + t) (bsum K (gRh (pcB G K) R) t W)

include hG in
theorem rwin_congr (R Lam t : Nat) (W W' : List Bool) (hW : W.length = bl K t) (hW' : W'.length = bl K t)
    (he : Gt G K t W' = Gt G K t W) : rwin G K R Lam t W' = rwin G K R Lam t W := by
  unfold rwin
  rw [bsum_congr_Gt G K L hG (gRh (pcB G K) R) (fun u u' h => by unfold gRh; rw [pcB_congr G K u u' h])
    t W W' hW hW' he]

include hG in
/-- Every class inside the real window has at least 2^Lam elements. -/
theorem rwin_cls (R Lam t : Nat) (hR : 1 <= R) (W : List Bool) (hW : W.length = bl K t)
    (hg : rwin G K R Lam t W = true) :
    pow2 Lam <= count (fun W' => rwin G K R Lam t W' && beqL (Gt G K t W') (Gt G K t W)) (allBits (bl K t)) := by
  have h1 := lo_win_h K R Lam t (pcB G K) (fun u hu => pcB_pos G K u hu) W hW hR (ble_le _ _ hg)
  rw [← prod_pc G K L hG t W hW] at h1
  refine Nat.le_trans h1 (Nat.le_of_eq ?_)
  rw [← sumL_bv, ← sumL_bv]
  refine Found.Owf18.sumL_congr_mem _ _ _ (fun W' hm => ?_)
  have hW' := allBits_len _ W' hm
  cases e : beqL (Gt G K t W') (Gt G K t W) with
  | false =>
    show bv false = bv (rwin G K R Lam t W' && false)
    cases rwin G K R Lam t W' <;> rfl
  | true =>
    rw [rwin_congr G K L hG R Lam t W W' hW hW' (Found.Owf2.beqL_eq _ _ e), hg]
    rfl

include hG in
/-- The second hash on the windowed real source. -/
theorem h2_lhl (m e R Lam t : Nat) (hR : 1 <= R) (hm : pow2 m * pow2 (2 * e) <= pow2 Lam)
    (T : List Bool -> List Bool -> List Bool -> Bool) :
    sumL (fun W => bv (rwin G K R Lam t W) * sumL (fun s => bv (T s (Gt G K t W) (rT m W s)))
        (allBits (m * bl K t))) (allBits (bl K t)) * pow2 m * pow2 e <=
      sumL (fun W => bv (rwin G K R Lam t W) * sumL (fun s => sumL (fun z => bv (T s (Gt G K t W) z))
          (allBits m)) (allBits (m * bl K t))) (allBits (bl K t)) * pow2 e +
        pow2 (m * bl K t) * pow2 m * count (rwin G K R Lam t) (allBits (bl K t)) :=
  cond_lhl m (bl K t) e (t * L) (Gt G K t) (rwin G K R Lam t) T (fun W hW => len_Gt G K L hG t W hW)
    (fun W hW hg => Nat.le_trans hm (rwin_cls G K L hG R Lam t hR W hW hg))

end win

end Found.Owf102

#print axioms Found.Owf102.pcB_congr
#print axioms Found.Owf102.bsum_congr_Gt
#print axioms Found.Owf102.rwin_congr
#print axioms Found.Owf102.rwin_cls
#print axioms Found.Owf102.h2_lhl
