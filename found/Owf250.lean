/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 250. found/Owf250 -- the candidate bound in the form used by the hybrid step
  (T332L, P5c (ii)).

  For the padded candidate family at the parameter string p* = pc N (t+1) m1 m2 Ls K0, seed length
  SL = Ls + (K0 + m2 K0), a distinguisher D' run with constant fuel X, and slack K: the bound of
  Owf239.fool_gc (with E = e + 2, 10 K <= 2^N, 2 K (t+1) <= E) gives
      cntGa (padT (GCf F) p*) D' X SL a * 2 * K <= cntUa D' X SL a * K + 2^(SL+1),
  the hypothesis hf of Owf233.stretch_at.
    * hf_pad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf249

namespace Found.Owf250

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf9 (cntGa cntUa)
open Found.Owf83 (bl)
open Found.Owf121 (GC)
open Found.Owf155 (RMN)
open Found.Owf212 (encN)
open Found.Owf243 (padT)
open Found.Owf245 (pc GCf)

theorem hf_pad (F : List Bool -> List Bool) (LF : Nat -> Nat) (N t m1 m2 : Nat)
    (hF : forall w : List Bool, w.length = N -> (F w).length = LF N)
    (hm : m1 + m2 = bl (N + N) (t + 1) + 1) (D' : RMN.Prog) (X : Nat) (a : List Bool) (K E : Nat)
    (hQ : 10 * K <= pow2 N) (hE : 2 * K * (t + 1) <= E) (hE1 : 1 <= E)
    (H : count (fun s => acc RMN D' X (encN a (GC F LF N t m1 m2 s)))
          (allBits (m1 * ((t + 1) * (LF N + (N + 1))) + (bl (N + N) (t + 1) + m2 * bl (N + N) (t + 1)))) *
          2 * E * pow2 N * pow2 (N + 1) <=
        count (fun u => acc RMN D' X (encN a u))
          (allBits (m1 * ((t + 1) * (LF N + (N + 1))) + (bl (N + N) (t + 1) + m2 * bl (N + N) (t + 1)) + 1)) *
          E * pow2 N * pow2 (N + 1) +
        pow2 (m2 * bl (N + N) (t + 1)) * pow2 m2 * pow2 (m1 * ((t + 1) * (LF N + (N + 1)))) * pow2 m1 *
          (E * 2 * pow2 (N + 1) + E * 6 * pow2 N + (t + 1) * pow2 N * pow2 (N + 1))) :
    cntGa RMN encN (padT (GCf F) (pc N (t + 1) m1 m2 (m1 * ((t + 1) * (LF N + (N + 1)))) (bl (N + N) (t + 1))))
        D' (.c X) (m1 * ((t + 1) * (LF N + (N + 1))) + (bl (N + N) (t + 1) + m2 * bl (N + N) (t + 1))) a * 2 * K <=
      cntUa RMN encN D' (.c X) (m1 * ((t + 1) * (LF N + (N + 1))) + (bl (N + N) (t + 1) + m2 * bl (N + N) (t + 1))) a * K +
        pow2 (m1 * ((t + 1) * (LF N + (N + 1))) + (bl (N + N) (t + 1) + m2 * bl (N + N) (t + 1)) + 1) := by
  have e1 : cntGa RMN encN (padT (GCf F) (pc N (t + 1) m1 m2 (m1 * ((t + 1) * (LF N + (N + 1)))) (bl (N + N) (t + 1))))
        D' (.c X) (m1 * ((t + 1) * (LF N + (N + 1))) + (bl (N + N) (t + 1) + m2 * bl (N + N) (t + 1))) a =
      count (fun s => acc RMN D' X (encN a (GC F LF N t m1 m2 s)))
        (allBits (m1 * ((t + 1) * (LF N + (N + 1))) + (bl (N + N) (t + 1) + m2 * bl (N + N) (t + 1)))) :=
    Found.Owf3.count_ext_len _ _ _ (fun s hs => by
      show acc RMN D' X (encN a (padT (GCf F) _ s)) = _
      rw [Found.Owf249.pad_GC F LF N t m1 m2 hF hm s hs])
  have e2 : cntUa RMN encN D' (.c X) (m1 * ((t + 1) * (LF N + (N + 1))) + (bl (N + N) (t + 1) + m2 * bl (N + N) (t + 1))) a =
      count (fun u => acc RMN D' X (encN a u))
        (allBits (m1 * ((t + 1) * (LF N + (N + 1))) + (bl (N + N) (t + 1) + m2 * bl (N + N) (t + 1)) + 1)) := rfl
  rw [e1, e2, <- Found.Owf242.err_pow _ _ m1 m2 hm]
  exact Found.Owf249.conv2 _ _ _ K E (t + 1) (pow2 N) hQ hE hE1 (Found.Owf1.pow2_pos N) H

end Found.Owf250

#print axioms Found.Owf250.hf_pad
