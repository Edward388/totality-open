/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 153. found/Owf153 -- the normalized candidate inequalities with the unbounded copy
  and hash laws (T332L, the hash law, 8).

  Owf118.cand_norm, Owf119.gen_FG0 and Owf119.cand_norm0 with GenIneq and GenIneq0 replaced by
  their U forms (Owf152.GenIneqU and GenIneq0U here, conclusions of Owf150 and Owf151), under
  the length bounds of Owf150.
    * GenIneq0U, gen_FG0U, cand_normU, cand_norm0U.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf152
import found.Owf119

namespace Found.Owf153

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

/-- The conclusion of Owf151.gen_bound0U as a proposition. -/
def GenIneq0U (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool) (LF : Nat -> Nat)
    (sg : Nat -> List Bool -> Bool) (D : M.Prog) (b e c c2 : PE) : Prop :=
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 ee R T S T' : Nat),
      (t + 1) * pe c n <= pe c2 n -> m1 * ((t + 1) * (LF n + (n + 1))) <= pe c2 n -> m1 <= pe c2 n ->
      m1 * ((t + 1) * (LF n + (n + 1))) + m1 <= pe c n ->
      1 <= R -> S + T' = (t + 1) + T ->
      pow2 m1 * pow2 (2 * ee) * pow2 T' <= count (pwin F n (sg n) R T S (t + 1)) (allBits (bl (n + (n + 1)) (t + 1))) ->
      sumL (fun s1 => sumL (fun W => sumL (fun s => bv (acc M D (pe b n) (encA a
          ((s1 ++ rT m1 (Gt (RBu F n) (n + n) (t + 1) W) s1) ++ (s ++ rT 0 W s)))))
          (allBits (0 * bl (n + n) (t + 1)))) (allBits (bl (n + n) (t + 1))))
          (allBits (m1 * ((t + 1) * (LF n + (n + 1))))) *
          pow2 (t + 1) * pow2 m1 * pow2 0 * (pe e n + 2) * pow2 ee * pow2 ee <=
        sumL (fun q => sumL (fun s1 => sumL (fun y => bv (acc M D (pe b n) (encA a ((s1 ++ y) ++ q))))
            (allBits m1)) (allBits (m1 * ((t + 1) * (LF n + (n + 1)))))) (allBits (0 * bl (n + n) (t + 1) + 0)) *
            pow2 (bl (n + (n + 1)) (t + 1)) * (pe e n + 2) * pow2 ee * pow2 ee +
          (pow2 (0 * bl (n + n) (t + 1) + 0) *
              (pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) * pow2 m1 * pow2 (bl (n + (n + 1)) (t + 1))) +
            pow2 (0 * bl (n + n) (t + 1) + 0) *
              (count (fun W => !(pwin F n (sg n) R T S (t + 1) W)) (allBits (bl (n + (n + 1)) (t + 1))) *
                pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) * pow2 m1 * pow2 ee)) * (pe e n + 2) * pow2 ee +
          pow2 (0 * bl (n + n) (t + 1) + 0) * (pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) *
              ((t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n)))) *
            pow2 m1 * pow2 ee * pow2 ee +
          (0 + 0) * pow2 (t + 1) * (pe e n + 2) * pow2 m1 * pow2 ee

theorem gen_FG0U (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (cf : PE) (hLf : forall n, Lf n <= pe cf n) (lg : Nat -> Nat)
    (encPQn : Nat -> List Bool -> List Bool -> List Bool -> List Bool)
    (encSn : Nat -> Nat -> List Bool -> List Bool -> List Bool) (c2 : PE)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kI)
    (hgl : GLLaw M encA (FG (kfG lg) f)) (hl : PredLaw M encA) (hcl : CopyLawU M encA encPQn (cFG cf))
    (hhl : HashLawU M encA encSn c2) (D : M.Prog) (b e : PE) :
    GenIneq0U M encA (FG (kfG lg) f) (LFG (kfG lg) f) (sgI f (kfG lg)) D b e (cFG cf) c2 := by
  have hkf : forall n s, kfG lg n s <= n + 1 := kfG_le lg
  have hc := guess_hard M encA encSV encR f Lf hlf hw hil hrl (kfG lg) hkf (sgI f (kfG lg))
    (fun n x h => Found.Owf2.and_left h) hgl
  have hu : forall N w w', w.length = N -> w'.length = N -> sgI f (kfG lg) N w = true ->
      FG (kfG lg) f w' = FG (kfG lg) f w -> w' = w := by
    intro N w w' h1 h2 hs he
    rw [← h1] at hs
    exact iso_unique f Lf hlf (kfG lg) hkf w w' (h2.trans h1.symm) hs he
  exact Found.Owf151.gen_bound0U M encA (FG (kfG lg) f) (LFG (kfG lg) f) (FG_len f Lf hlf (kfG lg) hkf)
    (sgI f (kfG lg)) hu encPQn encSn (cFG cf) c2 (FG_bound f Lf hlf cf hLf (kfG lg) hkf) hc hl hcl hhl D b e

/-- The normalized inequality for one candidate. -/
theorem cand_normU (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool) (LF : Nat -> Nat)
    (sg : Nat -> List Bool -> Bool) (D : M.Prog) (b e c c2 : PE)
    (hG : GenIneqU M encA F LF sg D b e c c2) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 m2 ee R T S T' Lam j : Nat),
      (t + 1) * pe c n <= pe c2 n -> m1 * ((t + 1) * (LF n + (n + 1))) <= pe c2 n -> m1 <= pe c2 n ->
      m1 * ((t + 1) * (LF n + (n + 1))) + m1 <= pe c n ->
      1 <= R -> S + T' = (t + 1) + T ->
      pow2 m1 * pow2 (2 * ee) * pow2 T' <= count (pwin F n (sg n) R T S (t + 1)) (allBits (bl (n + (n + 1)) (t + 1))) ->
      pow2 m2 * pow2 (2 * ee) <= pow2 Lam ->
      m1 + m2 = bl (n + n) (t + 1) + 1 ->
      count (fun W => !(pwin F n (sg n) R T S (t + 1) W)) (allBits (bl (n + (n + 1)) (t + 1))) * pow2 (j + 1) <=
        4 * pow2 (bl (n + (n + 1)) (t + 1)) ->
      count (fun W => !(rwin (RBu F n) (n + n) R Lam (t + 1) W)) (allBits (bl (n + n) (t + 1))) * pow2 (j + 1) <=
        2 * pow2 (bl (n + n) (t + 1)) ->
      realS M encA F LF D b n a t m1 m2 * 2 * (pe e n + 2) * pow2 ee * pow2 (j + 1) <=
        unifS M encA LF D b n a t m1 m2 * (pe e n + 2) * pow2 ee * pow2 (j + 1) +
        pow2 (m2 * bl (n + n) (t + 1)) * pow2 m2 * pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) * pow2 m1 *
          ((pe e n + 2) * 2 * pow2 (j + 1) + (pe e n + 2) * 6 * pow2 ee + (t + 1) * pow2 ee * pow2 (j + 1)) := by
  have ⟨n0, h0⟩ := hG
  refine Exists.intro n0 (fun n hn a t m1 m2 ee R T S T' Lam j ht1 hs1 hm1 hsm hR hS hbig hLam hm hoP hoR => ?_)
  have h := h0 n hn a t m1 m2 ee R T S T' Lam ht1 hs1 hm1 hsm hR hS hbig hLam
  rw [pow2_add (m2 * bl (n + n) (t + 1)) m2, pow2_K1, pow2_W] at h
  rw [pow2_K1] at hoP
  have hpos : 1 <= pow2 (t + 1) * pow2 (bl (n + n) (t + 1)) * pow2 ee :=
    Found.Owf116.one_le_mul _ _ (Found.Owf116.one_le_mul _ _ (Found.Owf1.pow2_pos _) (Found.Owf1.pow2_pos _))
      (Found.Owf1.pow2_pos _)
  have hm' : pow2 m1 * pow2 m2 = 2 * pow2 (bl (n + n) (t + 1)) := by
    rw [← pow2_add, hm, pow2_add, Nat.mul_comm]
    rfl
  exact norm_core _ _ _ _ _ _ _ _ _ _ _ _ _ t hpos hm' hoP hoR h

/-- The normalized inequality without the second hash. -/
theorem cand_norm0U (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool)
    (LF : Nat -> Nat) (sg : Nat -> List Bool -> Bool) (D : M.Prog) (b e c c2 : PE)
    (hG : GenIneq0U M encA F LF sg D b e c c2) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 ee R T S T' j : Nat),
      (t + 1) * pe c n <= pe c2 n -> m1 * ((t + 1) * (LF n + (n + 1))) <= pe c2 n -> m1 <= pe c2 n ->
      m1 * ((t + 1) * (LF n + (n + 1))) + m1 <= pe c n ->
      1 <= R -> S + T' = (t + 1) + T ->
      pow2 m1 * pow2 (2 * ee) * pow2 T' <= count (pwin F n (sg n) R T S (t + 1)) (allBits (bl (n + (n + 1)) (t + 1))) ->
      m1 = bl (n + n) (t + 1) + 1 ->
      count (fun W => !(pwin F n (sg n) R T S (t + 1) W)) (allBits (bl (n + (n + 1)) (t + 1))) * pow2 (j + 1) <=
        4 * pow2 (bl (n + (n + 1)) (t + 1)) ->
      realS M encA F LF D b n a t m1 0 * 2 * (pe e n + 2) * pow2 ee * pow2 (j + 1) <=
        unifS M encA LF D b n a t m1 0 * (pe e n + 2) * pow2 ee * pow2 (j + 1) +
        pow2 (0 * bl (n + n) (t + 1)) * pow2 0 * pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) * pow2 m1 *
          ((pe e n + 2) * 2 * pow2 (j + 1) + (pe e n + 2) * 6 * pow2 ee + (t + 1) * pow2 ee * pow2 (j + 1)) := by
  have ⟨n0, h0⟩ := hG
  refine Exists.intro n0 (fun n hn a t m1 ee R T S T' j ht1 hs1 hm1 hsm hR hS hbig hm hoP => ?_)
  have h := h0 n hn a t m1 ee R T S T' ht1 hs1 hm1 hsm hR hS hbig
  rw [pow2_add (0 * bl (n + n) (t + 1)) 0, pow2_K1, pow2_W] at h
  rw [pow2_K1] at hoP
  have hpos : 1 <= pow2 (t + 1) * pow2 (bl (n + n) (t + 1)) * pow2 ee :=
    Found.Owf116.one_le_mul _ _ (Found.Owf116.one_le_mul _ _ (Found.Owf1.pow2_pos _) (Found.Owf1.pow2_pos _))
      (Found.Owf1.pow2_pos _)
  have hm' : pow2 m1 * pow2 0 = 2 * pow2 (bl (n + n) (t + 1)) := by
    show pow2 m1 * 1 = _
    rw [Nat.mul_one, hm, pow2_add, Nat.mul_comm]
    rfl
  have hoR : 0 * pow2 (j + 1) <= 2 * pow2 (bl (n + n) (t + 1)) := by
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  refine norm_core _ _ _ _ _ _ _ _ _ _ _ _ 0 t hpos hm' hoP hoR (Nat.le_trans h ?_)
  exact Nat.add_le_add_left (zero_term _ _ _ _ _) _

end Found.Owf153

#print axioms Found.Owf153.gen_FG0U
#print axioms Found.Owf153.cand_normU
#print axioms Found.Owf153.cand_norm0U
