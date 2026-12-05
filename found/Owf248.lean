/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 248. found/Owf248 -- the candidate generator stretches by one bit (T332L, P5c (ii)).

  If F has length LF n on inputs of length n, then on seeds of length
  Ls + (K0 + Q2) (Ls = m1 (t+1)(LF n + n + 1), K0 = bl (n+n) (t+1), Q2 = m2 K0) with
  m1 + m2 = K0 + 1 the candidate generator GC (Owf121) has output length one more than the seed.
    * len_RBu, GC_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf247
import found.Owf239

namespace Found.Owf248

open Found.Owf13 (len_app')
open Found.Owf37 (tk dp len_tk len_dp)
open Found.Owf83 (bl)
open Found.Owf94 (Gt len_Gt)
open Found.Owf100 (RBu)
open Found.Owf121 (GC)

theorem len_RBu (F : List Bool -> List Bool) (n LFn : Nat) (hF : forall w : List Bool, w.length = n -> (F w).length = LFn)
    (u : List Bool) (hu : u.length = n + n) : (RBu F n u).length = LFn + (n + 1) := by
  show (F (tk n u) ++ (dp n u ++ [Found.Owf19.ip (tk n u) (dp n u)])).length = _
  rw [len_app', len_app', hF _ (len_tk n n u hu), len_dp n n u hu]
  rfl

theorem GC_len (F : List Bool -> List Bool) (LF : Nat -> Nat) (n t m1 m2 : Nat)
    (hF : forall w : List Bool, w.length = n -> (F w).length = LF n)
    (hm : m1 + m2 = bl (n + n) (t + 1) + 1) (s : List Bool)
    (hs : s.length = m1 * ((t + 1) * (LF n + (n + 1))) + (bl (n + n) (t + 1) + m2 * bl (n + n) (t + 1))) :
    (GC F LF n t m1 m2 s).length = s.length + 1 := by
  have h1 : (tk (m1 * ((t + 1) * (LF n + (n + 1)))) s).length = m1 * ((t + 1) * (LF n + (n + 1))) :=
    len_tk _ _ s hs
  have h2 : (dp (m1 * ((t + 1) * (LF n + (n + 1)))) s).length = bl (n + n) (t + 1) + m2 * bl (n + n) (t + 1) :=
    len_dp _ _ s hs
  have hW : (tk (bl (n + n) (t + 1)) (dp (m1 * ((t + 1) * (LF n + (n + 1)))) s)).length = bl (n + n) (t + 1) :=
    len_tk _ _ _ h2
  have hS2 : (dp (bl (n + n) (t + 1)) (dp (m1 * ((t + 1) * (LF n + (n + 1)))) s)).length = m2 * bl (n + n) (t + 1) :=
    len_dp _ _ _ h2
  have hX : (Gt (RBu F n) (n + n) (t + 1) (tk (bl (n + n) (t + 1)) (dp (m1 * ((t + 1) * (LF n + (n + 1)))) s))).length =
      (t + 1) * (LF n + (n + 1)) :=
    len_Gt (RBu F n) (n + n) (LF n + (n + 1)) (len_RBu F n (LF n) hF) (t + 1) _ hW
  have r1 := Found.Owf58.len_rT_ge m1
    (Gt (RBu F n) (n + n) (t + 1) (tk (bl (n + n) (t + 1)) (dp (m1 * ((t + 1) * (LF n + (n + 1)))) s)))
    (tk (m1 * ((t + 1) * (LF n + (n + 1)))) s) (by rw [hX, h1]; exact Nat.le_refl _)
  have r2 := Found.Owf58.len_rT_ge m2 (tk (bl (n + n) (t + 1)) (dp (m1 * ((t + 1) * (LF n + (n + 1)))) s))
    (dp (bl (n + n) (t + 1)) (dp (m1 * ((t + 1) * (LF n + (n + 1)))) s)) (by rw [hW, hS2]; exact Nat.le_refl _)
  unfold GC
  rw [len_app', len_app', len_app', h1, r1, hS2, r2, hs]
  exact Found.Owf239.out_len _ _ _ m1 m2 hm

end Found.Owf248

#print axioms Found.Owf248.len_RBu
#print axioms Found.Owf248.GC_len
