/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 249. found/Owf249 -- the padded candidate family is the candidate generator on its
  seeds, and the arithmetic step in the shape of Owf239.fool_gc (T332L, P5c (ii)).

  With Ls = m1 (t+1)(LF n + n + 1), K0 = bl (n+n) (t+1) and the parameter string
  pc n (t+1) m1 m2 Ls K0 (Owf245), the padded family padT (GCf F) (Owf243) agrees with GC
  (Owf121) on seeds of length Ls + (K0 + m2 K0) (pad_GC).  conv2 is Owf242.conv with the
  products associated as in fool_gc.
    * pad_GC, conv2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf248

namespace Found.Owf249

open Found.Owf83 (bl)
open Found.Owf121 (GC)
open Found.Owf243 (padT padT_eq)
open Found.Owf245 (pc GCf GCf_pc)

theorem pad_GC (F : List Bool -> List Bool) (LF : Nat -> Nat) (n t m1 m2 : Nat)
    (hF : forall w : List Bool, w.length = n -> (F w).length = LF n)
    (hm : m1 + m2 = bl (n + n) (t + 1) + 1) (s : List Bool)
    (hs : s.length = m1 * ((t + 1) * (LF n + (n + 1))) + (bl (n + n) (t + 1) + m2 * bl (n + n) (t + 1))) :
    padT (GCf F) (pc n (t + 1) m1 m2 (m1 * ((t + 1) * (LF n + (n + 1)))) (bl (n + n) (t + 1))) s =
      GC F LF n t m1 m2 s := by
  have e : GCf F (pc n (t + 1) m1 m2 (m1 * ((t + 1) * (LF n + (n + 1)))) (bl (n + n) (t + 1))) s =
      GC F LF n t m1 m2 s :=
    (GCf_pc F n (t + 1) m1 m2 _ _ s).trans (Found.Owf227.gc_eq F LF n t m1 m2 (m2 * bl (n + n) (t + 1)) s hs)
  have hl : (GCf F (pc n (t + 1) m1 m2 (m1 * ((t + 1) * (LF n + (n + 1)))) (bl (n + n) (t + 1))) s).length =
      s.length + 1 := by
    rw [e]
    exact Found.Owf248.GC_len F LF n t m1 m2 hF hm s hs
  exact (padT_eq _ _ _ hl).trans e

theorem conv2 (X Y S K E T Q : Nat) (hQ : 10 * K <= Q) (hE : 2 * K * T <= E) (hE1 : 1 <= E) (hQ1 : 1 <= Q)
    (h : X * 2 * E * Q * (Q + Q) <= Y * E * Q * (Q + Q) +
      S * (E * 2 * (Q + Q) + E * 6 * Q + T * Q * (Q + Q))) :
    X * 2 * K <= Y * K + S := by
  refine Found.Owf242.conv X Y S K E T Q hQ hE hE1 hQ1 ?_
  have e1 : X * 2 * E * (Q * (Q + Q)) = X * 2 * E * Q * (Q + Q) := by lib_nat
  have e2 : Y * E * (Q * (Q + Q)) = Y * E * Q * (Q + Q) := by lib_nat
  rw [e1, e2]
  exact h

end Found.Owf249

#print axioms Found.Owf249.pad_GC
#print axioms Found.Owf249.conv2
