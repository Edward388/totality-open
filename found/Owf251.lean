/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 251. found/Owf251 -- the stretched good candidate fools at one security parameter
  (T332L, P5c (ii) closed).

  For a computable strong one-way f, a distinguisher D with fuel pe b N (N = Nb n) and law
  polynomial L: the family hybrid law (Owf247) gives D'; the candidate bound (Owf239) for D' and
  the hybrid step form (Owf250) give, at every large n and every Good index m2, that the l-fold
  stretch of the padded candidate family at p* = pc N (t+1) m1 m2 Ls K0 fools D on seeds of length
  SL = Ls + (K0 + m2 K0) with slack F (Owf233.stretch_at), when the side bounds hold:
  10 (l F + 2) <= 2^N, 2 (l F + 2)(t+1) <= e(N) + 2, |p*| + l <= L(N), SL + 1 <= L(N).
    * good_stretch.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf250

namespace Found.Owf251

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf9 (Gk)
open Found.Owf27 (StrongOWa)
open Found.Owf83 (bl)
open Found.Owf91 (FG)
open Found.Owf94 (pcB)
open Found.Owf100 (RBu)
open Found.Owf101 (gRh)
open Found.Owf110 (kfG kfG_le)
open Found.Owf111 (LFG FG_len)
open Found.Owf120 (Good)
open Found.Owf123 (lgC)
open Found.Owf152 (cFG FG_bound)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf211 (pG pd pL)
open Found.Owf212 (encN)
open Found.Owf214 (Nb)
open Found.Owf236 (encRF)
open Found.Owf243 (padT padT_len)
open Found.Owf245 (pc WfP GCf)

theorem good_stretch (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (L e : PE) (D : RMN.Prog) (b : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 m2 l F : Nat),
      t + 1 = pL (Nb n) * pG (Nb n) ->
      Good (pL (Nb n) * pG (Nb n)) (sumL (gRh (pcB (RBu (FG (kfG lgC) f) (Nb n)) (Nb n + Nb n)) (pL (Nb n) * pG (Nb n)))
          (allBits (Nb n + Nb n)))
        (pL (Nb n) * pG (Nb n)) (pow2 (Nb n + Nb n)) ((Nb n + Nb n) * (pG (Nb n) * pd (Nb n) + Nb n * pL (Nb n)) + 1)
        (Nb n) m2 ->
      m1 + m2 = bl (Nb n + Nb n) (t + 1) + 1 ->
      1 <= l ->
      10 * (l * F + 2) <= pow2 (Nb n) ->
      2 * (l * F + 2) * (t + 1) <= pe e (Nb n) + 2 ->
      (pc (Nb n) (t + 1) m1 m2 (m1 * ((t + 1) * (LFG (kfG lgC) f (Nb n) + (Nb n + 1)))) (bl (Nb n + Nb n) (t + 1))).length + l
        <= pe L (Nb n) ->
      m1 * ((t + 1) * (LFG (kfG lgC) f (Nb n) + (Nb n + 1))) + (bl (Nb n + Nb n) (t + 1) + m2 * bl (Nb n + Nb n) (t + 1)) + 1
        <= pe L (Nb n) ->
      count (fun s => acc RMN D (pe b (Nb n)) (encN a (Gk (padT (GCf (FG (kfG lgC) f))
          (pc (Nb n) (t + 1) m1 m2 (m1 * ((t + 1) * (LFG (kfG lgC) f (Nb n) + (Nb n + 1)))) (bl (Nb n + Nb n) (t + 1)))) l s)))
          (allBits (m1 * ((t + 1) * (LFG (kfG lgC) f (Nb n) + (Nb n + 1))) +
            (bl (Nb n + Nb n) (t + 1) + m2 * bl (Nb n + Nb n) (t + 1)))) * pow2 l * F <=
        count (fun u => acc RMN D (pe b (Nb n)) (encN a u)) (allBits l) *
            pow2 (m1 * ((t + 1) * (LFG (kfG lgC) f (Nb n) + (Nb n + 1))) +
              (bl (Nb n + Nb n) (t + 1) + m2 * bl (Nb n + Nb n) (t + 1))) * F +
          pow2 (m1 * ((t + 1) * (LFG (kfG lgC) f (Nb n) + (Nb n + 1))) +
              (bl (Nb n + Nb n) (t + 1) + m2 * bl (Nb n + Nb n) (t + 1)) + l) := by
  have hFl : forall x : List Bool, (FG (kfG lgC) f x).length <= pe (cFG cf) x.length := fun x =>
    Nat.le_trans (Nat.le_add_right _ _) (FG_bound f Lf hlf cf hLf (kfG lgC) (kfG_le lgC) x)
  have hG := Found.Owf246.cf_GCfPad (FG (kfG lgC) f) (Found.Owf200.comp_FG f hf) (cFG cf) hFl
  have hG1 : forall (p s : List Bool), (padT (GCf (FG (kfG lgC) f)) p s).length = s.length + 1 :=
    padT_len (GCf (FG (kfG lgC) f))
  have ⟨D', b', hlaw⟩ := Found.Owf247.hyb_law_famQ WfP (padT (GCf (FG (kfG lgC) f))) hG hG1 L D b
  have ⟨n0, h0⟩ := Found.Owf239.fool_gc f hf Lf hlf cf hLf hw D' b' e
  refine Exists.intro n0 (fun n hn a t m1 m2 l F ht hg hm hl hK hE hP hS => ?_)
  have hWf : WfP (pc (Nb n) (t + 1) m1 m2 (m1 * ((t + 1) * (LFG (kfG lgC) f (Nb n) + (Nb n + 1)))) (bl (Nb n + Nb n) (t + 1))) :=
    Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))))
  have hF : forall w : List Bool, w.length = Nb n -> (FG (kfG lgC) f w).length = LFG (kfG lgC) f (Nb n) :=
    FG_len f Lf hlf (kfG lgC) (kfG_le lgC) (Nb n)
  refine Found.Owf233.stretch_at RMN encN _ (hG1 _)
    (fun j r a' => encRF (Nb n) (pc (Nb n) (t + 1) m1 m2 (m1 * ((t + 1) * (LFG (kfG lgC) f (Nb n) + (Nb n + 1))))
      (bl (Nb n + Nb n) (t + 1))) j r a')
    D D' (.c (pe b (Nb n))) (.c (pe b' (Nb n))) _ l F hl ?_ ?_ a
  · intro j r a' u hj hu
    exact hlaw (Nb n) _ _ j r a' u hWf (Nat.le_trans (Nat.add_le_add_left hj _) hP) hu hS
  · intro a'
    exact Found.Owf250.hf_pad (FG (kfG lgC) f) (LFG (kfG lgC) f) (Nb n) t m1 m2 hF hm D' (pe b' (Nb n)) a'
      (l * F + 2) (pe e (Nb n) + 2) hK hE (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _))
      (h0 n hn a' t m1 m2 ht hg hm)

end Found.Owf251

#print axioms Found.Owf251.good_stretch
