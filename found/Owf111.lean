/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 111. found/Owf111 -- the generator inequality for the guessed-index block: F = FG kfG f
  (piece 91 with the guess of piece 110) and the part sg = sgI (isolated right guesses, piece 93).
  The hypotheses of piece 108 are discharged: the output length of FG depends only on the input
  length (FG_len_at, LFG), FG is injective against all inputs on sgI (iso_unique), and the
  inner-product bit is unpredictable on sgI (guess_hard, sgI inside sgS).  So for a strong
  one-way f with the laws, the inequality GenIneq holds for every advice distinguisher.
    * GenIneq: the conclusion of piece 108 as a proposition;
    * FG_len_at, LFG, FG_len: output lengths;
    * gen_FG: the inequality for the guessed-index block.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf110

namespace Found.Owf111

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf20 (rT zs len_zs)
open Found.Owf27 (StrongOWa GLLaw)
open Found.Owf28 (PredLaw)
open Found.Owf37 (tk dp len_tk len_dp len_app)
open Found.Owf40 (CopyLaw)
open Found.Owf43 (HashLaw)
open Found.Owf48 (nOf nOf_le)
open Found.Owf57 (InvLaw)
open Found.Owf58 (ones Nl)
open Found.Owf59 (RegLaw)
open Found.Owf81 (kI)
open Found.Owf83 (bl)
open Found.Owf91 (hG FG len_hG guess_hard)
open Found.Owf93 (sgI iso_unique)
open Found.Owf94 (Gt)
open Found.Owf100 (RBu PBu)
open Found.Owf101 (pwin)
open Found.Owf102 (rwin)
open Found.Owf108 (gen_bound)
open Found.Owf110 (kfG kfG_le)

/-- The conclusion of piece 108 as a proposition. -/
def GenIneq (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool) (LF : Nat -> Nat)
    (sg : Nat -> List Bool -> Bool) (D : M.Prog) (b e : PE) : Prop :=
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 m2 ee R T S T' Lam : Nat),
      1 <= R -> S + T' = (t + 1) + T ->
      pow2 m1 * pow2 (2 * ee) * pow2 T' <= count (pwin F n (sg n) R T S (t + 1)) (allBits (bl (n + (n + 1)) (t + 1))) ->
      pow2 m2 * pow2 (2 * ee) <= pow2 Lam ->
      sumL (fun s1 => sumL (fun W => sumL (fun s => bv (acc M D (pe b n) (encA a
          ((s1 ++ rT m1 (Gt (RBu F n) (n + n) (t + 1) W) s1) ++ (s ++ rT m2 W s)))))
          (allBits (m2 * bl (n + n) (t + 1)))) (allBits (bl (n + n) (t + 1))))
          (allBits (m1 * ((t + 1) * (LF n + (n + 1))))) *
          pow2 (t + 1) * pow2 m1 * pow2 m2 * (pe e n + 2) * pow2 ee * pow2 ee <=
        sumL (fun q => sumL (fun s1 => sumL (fun y => bv (acc M D (pe b n) (encA a ((s1 ++ y) ++ q))))
            (allBits m1)) (allBits (m1 * ((t + 1) * (LF n + (n + 1)))))) (allBits (m2 * bl (n + n) (t + 1) + m2)) *
            pow2 (bl (n + (n + 1)) (t + 1)) * (pe e n + 2) * pow2 ee * pow2 ee +
          (pow2 (m2 * bl (n + n) (t + 1) + m2) *
              (pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) * pow2 m1 * pow2 (bl (n + (n + 1)) (t + 1))) +
            pow2 (m2 * bl (n + n) (t + 1) + m2) *
              (count (fun W => !(pwin F n (sg n) R T S (t + 1) W)) (allBits (bl (n + (n + 1)) (t + 1))) *
                pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) * pow2 m1 * pow2 ee)) * (pe e n + 2) * pow2 ee +
          pow2 (m2 * bl (n + n) (t + 1) + m2) * (pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) *
              ((t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n)))) *
            pow2 m1 * pow2 ee * pow2 ee +
          (pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) *
              (pow2 (m2 * bl (n + n) (t + 1)) * pow2 m2 * pow2 (bl (n + n) (t + 1))) +
            pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) *
              (count (fun W => !(rwin (RBu F n) (n + n) R Lam (t + 1) W)) (allBits (bl (n + n) (t + 1))) *
                pow2 (m2 * bl (n + n) (t + 1)) * pow2 m2 * pow2 ee)) *
            pow2 (t + 1) * (pe e n + 2) * pow2 m1 * pow2 ee

theorem FG_len_at (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (kf : Nat -> List Bool -> Nat) (hkf : forall n s, kf n s <= n + 1)
    (w : List Bool) (n r : Nat) (hw : w.length = n + ((n + 1) * n + r)) (hn : nOf (Nl kI) w.length = n) :
    (FG kf f w).length = n + ((((n + 1) * n + r) + (Lf n + (n + 1))) + 1) := by
  unfold FG
  rw [hn, len_app, Found.Owf67.len_ones]
  show n + ((dp n w ++ (f (tk n w) ++ hG kf n (tk n w) (dp n w))).length + 1) = _
  have hx := len_tk n _ w hw
  have hs := len_dp n _ w hw
  rw [len_app, len_app, hs, hlf n _ hx, len_hG kf hkf n (tk n w) (dp n w) hx (by rw [hs]; exact Nat.le_add_right _ _)]

theorem decomp (L : Nat) : Exists fun r => L = nOf (Nl kI) L + ((nOf (Nl kI) L + 1) * nOf (Nl kI) L + r) := by
  have hle := nOf_le (Nl kI) L (Nat.zero_le _)
  have ⟨r, hr⟩ := Found.Owf10.exists_add _ _ hle
  exact Exists.intro r (hr.symm.trans (Nat.add_assoc _ _ _))

def LFG (kf : Nat -> List Bool -> Nat) (f : List Bool -> List Bool) (N : Nat) : Nat := (FG kf f (zs N)).length

theorem FG_len (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (kf : Nat -> List Bool -> Nat) (hkf : forall n s, kf n s <= n + 1) :
    forall N w, w.length = N -> (FG kf f w).length = LFG kf f N := by
  intro N w hw
  have ⟨r, hr⟩ := decomp N
  unfold LFG
  have h1 := FG_len_at f Lf hlf kf hkf w (nOf (Nl kI) N) r (hw.trans hr) (by rw [hw])
  have h2 := FG_len_at f Lf hlf kf hkf (zs N) (nOf (Nl kI) N) r ((len_zs N).trans hr) (by rw [len_zs])
  rw [h1, h2]

/-- The generator inequality for the guessed-index block. -/
theorem gen_FG (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (lg : Nat -> Nat)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kI)
    (hgl : GLLaw M encA (FG (kfG lg) f)) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ)
    (hhl : HashLaw M encA encS) (D : M.Prog) (b e : PE) :
    GenIneq M encA (FG (kfG lg) f) (LFG (kfG lg) f) (sgI f (kfG lg)) D b e := by
  have hkf : forall n s, kfG lg n s <= n + 1 := kfG_le lg
  have hc := guess_hard M encA encSV encR f Lf hlf hw hil hrl (kfG lg) hkf (sgI f (kfG lg))
    (fun n x h => Found.Owf2.and_left h) hgl
  have hu : forall N w w', w.length = N -> w'.length = N -> sgI f (kfG lg) N w = true ->
      FG (kfG lg) f w' = FG (kfG lg) f w -> w' = w := by
    intro N w w' h1 h2 hs he
    rw [← h1] at hs
    exact iso_unique f Lf hlf (kfG lg) hkf w w' (h2.trans h1.symm) hs he
  exact gen_bound M encA (FG (kfG lg) f) (LFG (kfG lg) f) (FG_len f Lf hlf (kfG lg) hkf) (sgI f (kfG lg)) hu
    encPQ encS hc hl hcl hhl D b e

end Found.Owf111

#print axioms Found.Owf111.FG_len_at
#print axioms Found.Owf111.decomp
#print axioms Found.Owf111.FG_len
#print axioms Found.Owf111.gen_FG
