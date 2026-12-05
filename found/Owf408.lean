/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 408. found/Owf408 -- sums over the generator event as nested sums (T332, Liu--Pass
  forward for general one-way functions, B6 2).

  Seeds of length n + ((n+1) n + (L + r1)) are x ++ ((h ++ z) ++ (g ++ s2)) with |h| = K n and
  |z| = d n, K + d = n + 1.  The event "x on the layer and the guess word equal to g0" turns a
  sum over all seeds into the nested sum used by the hybrids:
    * Ev, Ev_at: the event and its value on a split seed;
    * psum: sum_g [g = g0] Phi g = Phi g0;
    * bridge: sum_w [Ev w] F w = sum_x [lay x] sum_h sum_z sum_{s2} F (x ++ ((h ++ z) ++ (g0 ++ s2))).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf407

namespace Found.Owf408

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf33 (sumL_mulL bv_mul)
open Found.Owf37 (tk dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf398 (mul_inL)

def Ev (lay : List Bool -> Bool) (n L : Nat) (g0 w : List Bool) : Bool :=
  lay (tk n w) && beqL (tk L (dp ((n + 1) * n) (dp n w))) g0

theorem Ev_at (lay : List Bool -> Bool) (n L : Nat) (g0 x hc g s2 : List Bool)
    (hx : x.length = n) (hhc : hc.length = (n + 1) * n) (hg : g.length = L) :
    Ev lay n L g0 (x ++ (hc ++ (g ++ s2))) = (lay x && beqL g g0) := by
  unfold Ev
  rw [tk_app' n x _ hx, dp_app' n x _ hx, dp_app' _ hc _ hhc, tk_app' L g _ hg]

theorem psum (L : Nat) (g0 : List Bool) (hg0 : g0.length = L) (Phi : List Bool -> Nat) :
    sumL (fun g => bv (beqL g g0) * Phi g) (allBits L) = Phi g0 := by
  rw [sumL_congr_mem _ (fun g => bv (beqL g g0) * Phi g0) _ (fun g _ => by
    cases e : beqL g g0 with
    | false => show 0 * _ = 0 * _; rw [Nat.zero_mul, Nat.zero_mul]
    | true => rw [Found.Owf2.beqL_eq g g0 e])]
  rw [sumL_mulR, sumL_bv]
  have e1 : count (fun g => beqL g g0) (allBits L) = 1 :=
    (Found.Owf3.count_ext (fun g => beqL g g0) (fun y => true && beqL y g0) (fun _ => rfl) _).trans
      (Found.Owf340.point L (fun _ => true) g0 hg0)
  rw [e1, Nat.one_mul]

theorem bridge (lay : List Bool -> Bool) (n L r1 K d : Nat) (hsplit : (n + 1) * n = K * n + d * n)
    (g0 : List Bool) (hg0 : g0.length = L) (F : List Bool -> Nat) :
    sumL (fun w => bv (Ev lay n L g0 w) * F w) (allBits (n + ((n + 1) * n + (L + r1)))) =
      sumL (fun x => bv (lay x) * sumL (fun h => sumL (fun z => sumL (fun s2 => F (x ++ ((h ++ z) ++ (g0 ++ s2))))
        (allBits r1)) (allBits (d * n))) (allBits (K * n))) (allBits n) := by
  rw [Found.Owf21.sumL_split]
  refine sumL_congr_mem _ _ _ (fun x hx => ?_)
  have hxl := allBits_len _ x hx
  rw [Found.Owf21.sumL_split, congrArg allBits hsplit, Found.Owf21.sumL_split, mul_inL]
  refine sumL_congr_mem _ _ _ (fun h hh => ?_)
  rw [mul_inL]
  refine sumL_congr_mem _ _ _ (fun z hz => ?_)
  have hhz : (h ++ z).length = (n + 1) * n := by
    rw [Found.Owf140.lenB_app, allBits_len _ h hh, allBits_len _ z hz, hsplit]
  rw [Found.Owf21.sumL_split]
  rw [sumL_congr_mem _ (fun g => bv (beqL g g0) * (bv (lay x) * sumL (fun s2 => F (x ++ ((h ++ z) ++ (g ++ s2))))
    (allBits r1))) _ (fun g hg => ?_)]
  · exact psum L g0 hg0 (fun g => bv (lay x) * sumL (fun s2 => F (x ++ ((h ++ z) ++ (g ++ s2)))) (allBits r1))
  · rw [sumL_congr_mem _ (fun s2 => bv (lay x && beqL g g0) * F (x ++ ((h ++ z) ++ (g ++ s2)))) _
      (fun s2 _ => by rw [Ev_at lay n L g0 x (h ++ z) g s2 hxl hhz (allBits_len _ g hg)])]
    rw [sumL_mulL, <- bv_mul, Nat.mul_comm (bv (lay x)) (bv (beqL g g0)), Found.Owf10.mul_assoc']

end Found.Owf408

#print axioms Found.Owf408.Ev_at
#print axioms Found.Owf408.psum
#print axioms Found.Owf408.bridge
