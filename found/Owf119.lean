/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 119. found/Owf119 -- the candidate without the second hash (m2 = 0), for blocks with
  little real entropy.  GenIneq0 is the conclusion of piece 114 (gen_bound0) as a proposition;
  gen_FG0 gives it for the guessed-index block exactly as piece 111 does for gen_bound; and
  cand_norm0 is the normalized form of piece 118 with m1 = K0 + 1 (one bit of stretch), where only
  the pseudo window mass is needed:
      realS 2 E 2^ee 2^(j+1) <= unifS E 2^ee 2^(j+1) + Z (2 E 2^(j+1) + 6 E 2^ee + (t + 1) 2^ee 2^(j+1)).
    * GenIneq0, gen_FG0, cand_norm0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf118

namespace Found.Owf119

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
open Found.Owf40 (CopyLaw)
open Found.Owf43 (HashLaw)
open Found.Owf57 (InvLaw)
open Found.Owf59 (RegLaw)
open Found.Owf81 (kI)
open Found.Owf83 (bl)
open Found.Owf91 (FG guess_hard)
open Found.Owf93 (sgI iso_unique)
open Found.Owf94 (Gt)
open Found.Owf100 (RBu)
open Found.Owf101 (pwin)
open Found.Owf110 (kfG kfG_le)
open Found.Owf111 (LFG FG_len)
open Found.Owf118 (realS unifS norm_core pow2_K1 pow2_W)
open Found.Owf5 (pow2_add)

/-- The conclusion of piece 114 as a proposition. -/
def GenIneq0 (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool) (LF : Nat -> Nat)
    (sg : Nat -> List Bool -> Bool) (D : M.Prog) (b e : PE) : Prop :=
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 ee R T S T' : Nat),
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

theorem gen_FG0 (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (lg : Nat -> Nat)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kI)
    (hgl : GLLaw M encA (FG (kfG lg) f)) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ)
    (hhl : HashLaw M encA encS) (D : M.Prog) (b e : PE) :
    GenIneq0 M encA (FG (kfG lg) f) (LFG (kfG lg) f) (sgI f (kfG lg)) D b e := by
  have hkf : forall n s, kfG lg n s <= n + 1 := kfG_le lg
  have hc := guess_hard M encA encSV encR f Lf hlf hw hil hrl (kfG lg) hkf (sgI f (kfG lg))
    (fun n x h => Found.Owf2.and_left h) hgl
  have hu : forall N w w', w.length = N -> w'.length = N -> sgI f (kfG lg) N w = true ->
      FG (kfG lg) f w' = FG (kfG lg) f w -> w' = w := by
    intro N w w' h1 h2 hs he
    rw [← h1] at hs
    exact iso_unique f Lf hlf (kfG lg) hkf w w' (h2.trans h1.symm) hs he
  exact Found.Owf114.gen_bound0 M encA (FG (kfG lg) f) (LFG (kfG lg) f) (FG_len f Lf hlf (kfG lg) hkf)
    (sgI f (kfG lg)) hu encPQ encS hc hl hcl hhl D b e

theorem zero_term (x1 x2 x3 x4 y : Nat) : (0 + 0) * x1 * x2 * x3 * x4 <= y := by
  have e : (0 + 0) * x1 * x2 * x3 * x4 = 0 := by
    rw [Nat.add_zero, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  rw [e]
  exact Nat.zero_le _

/-- The normalized inequality without the second hash. -/
theorem cand_norm0 (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool)
    (LF : Nat -> Nat) (sg : Nat -> List Bool -> Bool) (D : M.Prog) (b e : PE)
    (hG : GenIneq0 M encA F LF sg D b e) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 ee R T S T' j : Nat),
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
  refine Exists.intro n0 (fun n hn a t m1 ee R T S T' j hR hS hbig hm hoP => ?_)
  have h := h0 n hn a t m1 ee R T S T' hR hS hbig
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

end Found.Owf119

#print axioms Found.Owf119.gen_FG0
#print axioms Found.Owf119.zero_term
#print axioms Found.Owf119.cand_norm0
