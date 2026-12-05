/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 209. found/Owf209 -- the generator inequality without the second hash, unbounded laws (T332L, plugging the laws, 9).

  Owf153.gen_FG0U with InvLaw, RegLaw and PredLaw replaced as in Owf208.
    * gen_FG0L.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf208
import found.Owf153

namespace Found.Owf209

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf20 (rT)
open Found.Owf27 (StrongOWa GLLaw)
open Found.Owf28 (PredLaw)
open Found.Owf57 (InvLaw)
open Found.Owf59 (RegLaw)
open Found.Owf81 (kI)
open Found.Owf83 (bl)
open Found.Owf91 (FG guess_hard)
open Found.Owf93 (sgI iso_unique)
open Found.Owf94 (Gt)
open Found.Owf100 (RBu)
open Found.Owf101 (pwin)
open Found.Owf102 (rwin)
open Found.Owf110 (kfG kfG_le)
open Found.Owf111 (LFG FG_len)
open Found.Owf118 (realS unifS norm_core pow2_K1 pow2_W)
open Found.Owf119 (zero_term)
open Found.Owf5 (pow2_add)
open Found.Owf143 (CopyLawU)
open Found.Owf148 (HashLawU)
open Found.Owf152 (GenIneqU cFG FG_bound)
open Found.Owf153 (GenIneq0U cand_normU cand_norm0U)
open Found.Owf81 (Fvar)
open Found.Owf167 (PredLawU)

theorem gen_FG0L (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encPn : Nat -> Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (cf : PE) (hLf : forall n, Lf n <= pe cf n) (lg : Nat -> Nat)
    (encPQn : Nat -> List Bool -> List Bool -> List Bool -> List Bool)
    (encSn : Nat -> Nat -> List Bool -> List Bool -> List Bool) (c2 : PE)
    (hv : StrongOWa M encA (Fvar f))
    (hgl : GLLaw M encA (FG (kfG lg) f)) (hl : PredLawU M encA encPn (cFG cf)) (c : PE) (hcc : forall n, pe (cFG cf) n <= pe c n)
    (hcl : CopyLawU M encA encPQn c)
    (hhl : HashLawU M encA encSn c2) (D : M.Prog) (b e : PE) :
    GenIneq0U M encA (FG (kfG lg) f) (LFG (kfG lg) f) (sgI f (kfG lg)) D b e c c2 := by
  have hkf : forall n s, kfG lg n s <= n + 1 := kfG_le lg
  have hc := Found.Owf202.guess_hardV M encA f Lf hlf hv (kfG lg) hkf (sgI f (kfG lg))
    (fun n x h => Found.Owf2.and_left h) hgl
  have hu : forall N w w', w.length = N -> w'.length = N -> sgI f (kfG lg) N w = true ->
      FG (kfG lg) f w' = FG (kfG lg) f w -> w' = w := by
    intro N w w' h1 h2 hs he
    rw [← h1] at hs
    exact iso_unique f Lf hlf (kfG lg) hkf w w' (h2.trans h1.symm) hs he
  exact Found.Owf207.gen_bound0L M encA (FG (kfG lg) f) (LFG (kfG lg) f) (FG_len f Lf hlf (kfG lg) hkf)
    (sgI f (kfG lg)) hu encPQn encSn c c2 (fun x => Nat.le_trans (FG_bound f Lf hlf cf hLf (kfG lg) hkf x) (hcc _)) (Found.Owf203.hcLoc_U M encA _ _ hc encPn (cFG cf) (fun n x hx => by
      rw [← hx]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_succ _) _) (FG_bound f Lf hlf cf hLf (kfG lg) hkf x)) hl) hcl hhl D b e

end Found.Owf209

#print axioms Found.Owf209.gen_FG0L
