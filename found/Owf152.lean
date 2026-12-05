/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 152. found/Owf152 -- the generator inequality for the guessed-index block with the
  unbounded copy and hash laws (T332L, the hash law, 7).

  Owf111.gen_FG with CopyLaw and HashLaw replaced by Owf143.CopyLawU and Owf148.HashLawU (true
  in RMF). The copy law needs |FG w| + |w| + 1 <= pe c |w|; this holds with
  c = 3 x + cf + 3 whenever |f x| <= pe cf |x| (FG_bound).
    * GenIneqU: the conclusion of Owf150.gen_boundU as a proposition;
    * cFG, FG_bound: the length bound of the guessed-index block;
    * gen_FGU: the inequality.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf151
import found.Owf111

namespace Found.Owf152

open Found.Pnp3 (OM PE pe pe_mono)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf20 (rT zs len_zs)
open Found.Owf27 (StrongOWa GLLaw)
open Found.Owf28 (PredLaw)
open Found.Owf57 (InvLaw)
open Found.Owf48 (nOf)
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
open Found.Owf110 (kfG kfG_le)
open Found.Owf111 (FG_len_at decomp LFG FG_len)
open Found.Owf143 (CopyLawU)
open Found.Owf148 (HashLawU)
open Found.Owf150 (gen_boundU)

/-- The conclusion of Owf150.gen_boundU as a proposition. -/
def GenIneqU (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool) (LF : Nat -> Nat)
    (sg : Nat -> List Bool -> Bool) (D : M.Prog) (b e c c2 : PE) : Prop :=
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 m2 ee R T S T' Lam : Nat),
      (t + 1) * pe c n <= pe c2 n -> m1 * ((t + 1) * (LF n + (n + 1))) <= pe c2 n -> m1 <= pe c2 n ->
      m1 * ((t + 1) * (LF n + (n + 1))) + m1 <= pe c n ->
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

def cFG (cf : PE) : PE := .add (.add (.mul (.c 3) .x) cf) (.c 3)

theorem ar_FG (n K Lf P : Nat) (h : Lf <= P) :
    n + (((K + (Lf + (n + 1))) + 1)) + (n + K + 1) <= 3 * (n + K) + P + 3 := by
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right h (n + 1)) K) 1) n) (n + K + 1)) ?_
  have e : n + (((K + (P + (n + 1))) + 1)) + (n + K + 1) + K = 3 * (n + K) + P + 3 := by lib_nat
  rw [← e]
  exact Nat.le_add_right _ _

theorem FG_bound (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (cf : PE) (hLf : forall n, Lf n <= pe cf n) (kf : Nat -> List Bool -> Nat) (hkf : forall n s, kf n s <= n + 1) :
    forall w : List Bool, (FG kf f w).length + (w.length + 1) <= pe (cFG cf) w.length := by
  intro w
  have ⟨r, hr⟩ := decomp w.length
  have h1 := FG_len_at f Lf hlf kf hkf w (nOf (Nl kI) w.length) r hr rfl
  rw [h1]
  have hn : nOf (Nl kI) w.length <= w.length :=
    Nat.le_trans (Nat.le_add_right _ ((nOf (Nl kI) w.length + 1) * nOf (Nl kI) w.length + r)) (Nat.le_of_eq hr.symm)
  have hP : Lf (nOf (Nl kI) w.length) <= pe cf w.length := Nat.le_trans (hLf _) (pe_mono _ _ hn cf)
  have a := ar_FG (nOf (Nl kI) w.length) ((nOf (Nl kI) w.length + 1) * nOf (Nl kI) w.length + r)
    (Lf (nOf (Nl kI) w.length)) (pe cf w.length) hP
  rw [← hr] at a
  exact a

/-- The generator inequality for the guessed-index block. -/
theorem gen_FGU (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (cf : PE) (hLf : forall n, Lf n <= pe cf n) (lg : Nat -> Nat)
    (encPQn : Nat -> List Bool -> List Bool -> List Bool -> List Bool)
    (encSn : Nat -> Nat -> List Bool -> List Bool -> List Bool) (c2 : PE)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kI)
    (hgl : GLLaw M encA (FG (kfG lg) f)) (hl : PredLaw M encA) (hcl : CopyLawU M encA encPQn (cFG cf))
    (hhl : HashLawU M encA encSn c2) (D : M.Prog) (b e : PE) :
    GenIneqU M encA (FG (kfG lg) f) (LFG (kfG lg) f) (sgI f (kfG lg)) D b e (cFG cf) c2 := by
  have hkf : forall n s, kfG lg n s <= n + 1 := kfG_le lg
  have hc := guess_hard M encA encSV encR f Lf hlf hw hil hrl (kfG lg) hkf (sgI f (kfG lg))
    (fun n x h => Found.Owf2.and_left h) hgl
  have hu : forall N w w', w.length = N -> w'.length = N -> sgI f (kfG lg) N w = true ->
      FG (kfG lg) f w' = FG (kfG lg) f w -> w' = w := by
    intro N w w' h1 h2 hs he
    rw [← h1] at hs
    exact iso_unique f Lf hlf (kfG lg) hkf w w' (h2.trans h1.symm) hs he
  exact gen_boundU M encA (FG (kfG lg) f) (LFG (kfG lg) f) (FG_len f Lf hlf (kfG lg) hkf) (sgI f (kfG lg)) hu
    encPQn encSn (cFG cf) c2 (FG_bound f Lf hlf cf hLf (kfG lg) hkf) hc hl hcl hhl D b e

end Found.Owf152

#print axioms Found.Owf152.ar_FG
#print axioms Found.Owf152.FG_bound
#print axioms Found.Owf152.gen_FGU
