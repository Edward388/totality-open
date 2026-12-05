/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 239. found/Owf239 -- the good candidate in seed-count form (T332L, P5c (ii)).

  Owf214.fool_cand bounds realS by unifS.  By Owf121 these are the count of accepted seeds of the
  candidate generator GC (seed length Ls + (K0 + Q2)) and the count of accepted strings of the
  output length, and the output length is the seed length plus one when m1 + m2 = K0 + 1:
      #{s : D(a, GC s)} * 2 * (e+2) * 2^N * 2^(N+1)
        <= #{u : |u| = |s| + 1, D(a, u)} * (e+2) * 2^N * 2^(N+1) + err.
    * out_len, fool_gc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf214

namespace Found.Owf239

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf27 (StrongOWa)
open Found.Owf83 (bl)
open Found.Owf91 (FG)
open Found.Owf94 (pcB)
open Found.Owf100 (RBu)
open Found.Owf101 (gRh)
open Found.Owf110 (kfG)
open Found.Owf111 (LFG)
open Found.Owf120 (Good)
open Found.Owf121 (GC real_count unif_count)
open Found.Owf123 (lgC)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf211 (pG pd pL)
open Found.Owf212 (encN)
open Found.Owf214 (Nb fool_cand)

/-- The output length is the seed length plus one. -/
theorem out_len (Ls K0 Q2 m1 m2 : Nat) (h : m1 + m2 = K0 + 1) :
    Ls + m1 + (Q2 + m2) = Ls + (K0 + Q2) + 1 := by
  have e1 : Ls + m1 + (Q2 + m2) = Ls + (m1 + m2) + Q2 := by
    lib_nat
  rw [e1, h]
  lib_nat

/-- The good candidate fools D, counted over seeds of GC and strings one bit longer. -/
theorem fool_gc (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (D : RMN.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 m2 : Nat),
      t + 1 = pL (Nb n) * pG (Nb n) ->
      Good (pL (Nb n) * pG (Nb n)) (sumL (gRh (pcB (RBu (FG (kfG lgC) f) (Nb n)) (Nb n + Nb n)) (pL (Nb n) * pG (Nb n)))
          (allBits (Nb n + Nb n)))
        (pL (Nb n) * pG (Nb n)) (pow2 (Nb n + Nb n)) ((Nb n + Nb n) * (pG (Nb n) * pd (Nb n) + Nb n * pL (Nb n)) + 1)
        (Nb n) m2 ->
      m1 + m2 = bl (Nb n + Nb n) (t + 1) + 1 ->
      count (fun s => acc RMN D (pe b (Nb n))
          (encN a (GC (FG (kfG lgC) f) (LFG (kfG lgC) f) (Nb n) t m1 m2 s)))
          (allBits (m1 * ((t + 1) * (LFG (kfG lgC) f (Nb n) + (Nb n + 1))) +
            (bl (Nb n + Nb n) (t + 1) + m2 * bl (Nb n + Nb n) (t + 1)))) *
          2 * (pe e (Nb n) + 2) * pow2 (Nb n) * pow2 (Nb n + 1) <=
        count (fun u => acc RMN D (pe b (Nb n)) (encN a u))
          (allBits (m1 * ((t + 1) * (LFG (kfG lgC) f (Nb n) + (Nb n + 1))) +
            (bl (Nb n + Nb n) (t + 1) + m2 * bl (Nb n + Nb n) (t + 1)) + 1)) *
          (pe e (Nb n) + 2) * pow2 (Nb n) * pow2 (Nb n + 1) +
        pow2 (m2 * bl (Nb n + Nb n) (t + 1)) * pow2 m2 *
          pow2 (m1 * ((t + 1) * (LFG (kfG lgC) f (Nb n) + (Nb n + 1)))) * pow2 m1 *
          ((pe e (Nb n) + 2) * 2 * pow2 (Nb n + 1) + (pe e (Nb n) + 2) * 6 * pow2 (Nb n) +
            (t + 1) * pow2 (Nb n) * pow2 (Nb n + 1)) := by
  have ⟨n0, h0⟩ := fool_cand f hf Lf hlf cf hLf hw D b e
  refine ⟨n0, fun n hn a t m1 m2 ht hg hm => ?_⟩
  rw [real_count RMN encN,
    ← out_len (m1 * ((t + 1) * (LFG (kfG lgC) f (Nb n) + (Nb n + 1)))) (bl (Nb n + Nb n) (t + 1))
      (m2 * bl (Nb n + Nb n) (t + 1)) m1 m2 hm, unif_count RMN encN]
  exact h0 n hn a t m1 m2 ht hg hm

end Found.Owf239

#print axioms Found.Owf239.out_len
#print axioms Found.Owf239.fool_gc
