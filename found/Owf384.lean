/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 384. found/Owf384 -- the outer sums of the hard-core part
  (T332, Liu--Pass forward for general one-way functions, C2e (b3) 5).

  Inputs of length n + ((n+1) n + (L + r1)) are x ++ (hc ++ (g ++ s2)).  The hard-core part is
  "x on the layer and the guess value valB g in the window m <= v < K".  If for every block
  (x, g, s2) of the part the sum over hc of a quantity S is B x (valB g) s2, then the sum of S
  over the part is the sum over layer points x of the window steps:
    * win, sgW;
    * sgW_at: sgW on x ++ (hc ++ (g ++ s2));
    * outer: sum_w [sgW w] S w = sum_x [lay x] sum_{j < K - m} sum_{s2} B x (m + j) s2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf383

namespace Found.Owf384

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf33 (sumL_mulL)
open Found.Owf37 (tk dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf99 (valB)
open Found.Owf370 (sum0)
open Found.Owf381 (rS sum_valB rS_window)

def win (m K v : Nat) : Bool := Nat.ble m v && Nat.ble (v + 1) K

def sgW (lay : List Bool -> Bool) (n L m K : Nat) (w : List Bool) : Bool :=
  lay (tk n w) && win m K (valB (tk L (dp ((n + 1) * n) (dp n w))))

theorem sgW_at (lay : List Bool -> Bool) (n L m K : Nat) (x hc g s2 : List Bool)
    (hx : x.length = n) (hhc : hc.length = (n + 1) * n) (hg : g.length = L) :
    sgW lay n L m K (x ++ (hc ++ (g ++ s2))) = (lay x && win m K (valB g)) := by
  unfold sgW
  rw [tk_app' n x _ hx, dp_app' n x _ hx, dp_app' _ hc _ hhc, tk_app' L g _ hg]

theorem outer (lay : List Bool -> Bool) (n L r1 m K : Nat) (hmK : m <= K) (hK : K <= pow2 L)
    (S : List Bool -> Nat) (B : List Bool -> Nat -> List Bool -> Nat)
    (hS : forall x g s2, x.length = n -> g.length = L -> s2.length = r1 -> lay x = true ->
      win m K (valB g) = true ->
      sumL (fun hc => S (x ++ (hc ++ (g ++ s2)))) (allBits ((n + 1) * n)) = B x (valB g) s2) :
    sumL (fun w => bv (sgW lay n L m K w) * S w) (allBits (n + ((n + 1) * n + (L + r1)))) =
      sumL (fun x => bv (lay x) * rS (fun j => sumL (fun s2 => B x (m + j) s2) (allBits r1)) (K - m)) (allBits n) := by
  rw [Found.Owf21.sumL_split]
  refine sumL_congr_mem _ _ _ (fun x hx => ?_)
  have hxl := allBits_len _ x hx
  rw [Found.Owf21.sumL_split]
  have e1 : forall hc, InL hc (allBits ((n + 1) * n)) ->
      sumL (fun t => bv (sgW lay n L m K (x ++ (hc ++ t))) * S (x ++ (hc ++ t))) (allBits (L + r1)) =
        sumL (fun g => sumL (fun s2 => bv (lay x && win m K (valB g)) * S (x ++ (hc ++ (g ++ s2)))) (allBits r1))
          (allBits L) := by
    intro hc hhc
    rw [Found.Owf21.sumL_split]
    refine sumL_congr_mem _ _ _ (fun g hg => sumL_congr_mem _ _ _ (fun s2 _ => ?_))
    show bv (sgW lay n L m K (x ++ (hc ++ (g ++ s2)))) * S (x ++ (hc ++ (g ++ s2))) = _
    rw [sgW_at lay n L m K x hc g s2 hxl (allBits_len _ hc hhc) (allBits_len _ g hg)]
  rw [sumL_congr_mem _ _ _ e1,
    sumL_swap (fun hc g => sumL (fun s2 => bv (lay x && win m K (valB g)) * S (x ++ (hc ++ (g ++ s2)))) (allBits r1))
      (allBits L) (allBits ((n + 1) * n))]
  have e2 : forall g, InL g (allBits L) ->
      sumL (fun hc => sumL (fun s2 => bv (lay x && win m K (valB g)) * S (x ++ (hc ++ (g ++ s2)))) (allBits r1))
          (allBits ((n + 1) * n)) =
        bv (lay x) * (bv (win m K (valB g)) * sumL (fun s2 => B x (valB g) s2) (allBits r1)) := by
    intro g hg
    rw [sumL_swap (fun hc s2 => bv (lay x && win m K (valB g)) * S (x ++ (hc ++ (g ++ s2)))) (allBits r1)
      (allBits ((n + 1) * n))]
    cases hl : lay x with
    | false =>
      show _ = 0 * _
      rw [Nat.zero_mul]
      refine (sumL_congr_mem _ (fun _ => 0) _ (fun s2 _ => ?_)).trans (sum0 _)
      refine (sumL_congr_mem _ (fun _ => 0) _ (fun hc _ => ?_)).trans (sum0 _)
      show bv (false && win m K (valB g)) * _ = 0
      exact Nat.zero_mul _
    | true =>
      show _ = 1 * _
      rw [Nat.one_mul]
      cases hw : win m K (valB g) with
      | false =>
        show _ = 0 * _
        rw [Nat.zero_mul]
        refine (sumL_congr_mem _ (fun _ => 0) _ (fun s2 _ => ?_)).trans (sum0 _)
        refine (sumL_congr_mem _ (fun _ => 0) _ (fun hc _ => ?_)).trans (sum0 _)
        show bv (true && false) * _ = 0
        exact Nat.zero_mul _
      | true =>
        show _ = 1 * _
        rw [Nat.one_mul]
        refine sumL_congr_mem _ _ _ (fun s2 hs2 => ?_)
        refine Eq.trans (sumL_congr_mem _ (fun hc => S (x ++ (hc ++ (g ++ s2)))) _ (fun hc _ => ?_)) ?_
        · show bv (true && true) * _ = _
          exact Nat.one_mul _
        · exact hS x g s2 hxl (allBits_len _ g hg) (allBits_len _ s2 hs2) hl hw
  rw [sumL_congr_mem _ _ _ e2, sumL_mulL]
  refine congrArg (fun t => bv (lay x) * t) ?_
  rw [sum_valB (fun v => bv (win m K v) * sumL (fun s2 => B x v s2) (allBits r1)) L]
  exact rS_window (fun v => sumL (fun s2 => B x v s2) (allBits r1)) m K (pow2 L) hmK hK

end Found.Owf384

#print axioms Found.Owf384.sgW_at
#print axioms Found.Owf384.outer
