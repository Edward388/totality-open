/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 65. found/Owf65 -- the collision-form generator at the seed lengths lenR and on every
  seed length.

    * eHR, reg_gen_l: for every distinguisher D and every polynomial e0, eventually
        #{w : D(G w)} * 2 * (e0(n) + 2) <= #{u : D(u)} * (e0(n) + 2) + 2^(l(n) + 1);
    * out_lenR, len_GinjR: on seeds of length l(n) the generator outputs l(n) + 1 bits;
    * GallR, GallR_app, len_GallR: the generator on every seed length (index n = nOf lenR |w|,
      the rest copied);
    * lenBR, len_boundR: with Lf <= eL, lenR (n+1) <= lenBR eL (n).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf64

namespace Found.Owf65

open Found.Pnp3 (OM PE pe comp pe_comp)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf20 (rT len_rT)
open Found.Owf27 (HardCore)
open Found.Owf28 (PredLaw)
open Found.Owf36 (img)
open Found.Owf37 (tk dp len_tk len_dp len_app)
open Found.Owf40 (CopyLaw)
open Found.Owf41 (tk_app dp_app)
open Found.Owf43 (HashLaw)
open Found.Owf44 (bls Ginj)
open Found.Owf47 (choose_ar)
open Found.Owf48 (nOf)
open Found.Owf49 (len_bls ble_true_of_le)
open Found.Owf52 (coll)
open Found.Owf64 (mR LsR lenR reg_fixed)

def eHR (e0 : PE) : PE := .mul (.c 2) (.mul (.add (.mul (.c 5) .x) (.c 5)) (.add e0 (.c 2)))

/-- The collision-form generator fools every distinguisher at the seed lengths l(n). -/
theorem reg_gen_l (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hcol : forall n, coll (img f (allBits n)) * 2 <= 3 * pow2 n)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hc : HardCore M encA f) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (hhl : HashLaw M encA encS)
    (D : M.Prog) (b e0 : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a : List Bool,
      count (fun w => acc M D (pe b n) (encA a (Ginj f n (mR n) (LsR Lf n) (5 * n + 4 + 1) w))) (allBits (lenR Lf n)) *
          2 * (pe e0 n + 2) <=
        count (fun u => acc M D (pe b n) (encA a u)) (allBits (mR n * LsR Lf n + mR n)) * (pe e0 n + 2) +
          2 * pow2 (lenR Lf n) := by
  cases reg_fixed M encA f Lf hcol hlf encPQ encS hc hl hcl hhl D b (eHR e0) with
  | intro n0 hn0 =>
    cases Found.Owf17.eventually_pow2 (.mul (.c 2) (.add e0 (.c 2))) with
    | intro n1 hn1 =>
      refine Exists.intro (n0 + n1) (fun n hn a => ?_)
      have h := hn0 n (Nat.le_trans (Nat.le_add_right n0 n1) hn) a
      have hQ : 2 * (pe e0 n + 2) <= pow2 n := hn1 n (Nat.le_trans (Nat.le_add_left n1 n0) hn)
      have hE : 2 * (5 * n + 4 + 1) * (pe e0 n + 2) <= pe (eHR e0) n + 2 := by
        show 2 * (5 * n + 4 + 1) * (pe e0 n + 2) <= 2 * ((5 * n + 5) * (pe e0 n + 2)) + 2
        have e : 2 * (5 * n + 4 + 1) * (pe e0 n + 2) = 2 * ((5 * n + 5) * (pe e0 n + 2)) := by lib_nat
        rw [e]
        exact Nat.le_add_right _ _
      have hEQ : 1 <= (pe (eHR e0) n + 2) * pow2 n :=
        Nat.le_trans (Found.Owf1.pow2_pos n) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
          (Nat.mul_le_mul_right (pow2 n) (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _))))
      exact choose_ar _ _ _ _ _ _ _ hEQ h hQ hE

theorem out_lenR (Lf : Nat -> Nat) (n : Nat) : mR n * LsR Lf n + mR n = lenR Lf n + 1 := by
  show mR n * LsR Lf n + ((5 * n + 4 + 1) * (n + n) + 1) = mR n * LsR Lf n + (5 * n + 4 + 1) * (n + n) + 1
  exact (Nat.add_assoc _ _ _).symm

theorem len_GinjR (f : List Bool -> List Bool) (Lf : Nat -> Nat) (n : Nat)
    (hlf : forall x, x.length = n -> (f x).length = Lf n) (w : List Bool) (hw : w.length = lenR Lf n) :
    (Ginj f n (mR n) (LsR Lf n) (5 * n + 4 + 1) w).length = lenR Lf n + 1 := by
  have hw' : w.length = mR n * LsR Lf n + (5 * n + 4 + 1) * (n + n) := hw
  have hs := len_tk _ _ w hw'
  have hb := len_bls f Lf n hlf (5 * n + 4 + 1) (dp (mR n * LsR Lf n) w) (len_dp _ _ w hw')
  show (tk (mR n * LsR Lf n) w ++ rT (mR n) (bls f n (5 * n + 4 + 1) (dp (mR n * LsR Lf n) w)) (tk (mR n * LsR Lf n) w)).length = _
  rw [len_app, hs, len_rT (mR n) _ _ (by rw [hs, hb]; rfl), out_lenR]

def GallR (f : List Bool -> List Bool) (Lf : Nat -> Nat) (w : List Bool) : List Bool :=
  match Nat.ble (lenR Lf 0) w.length with
  | true =>
    Ginj f (nOf (lenR Lf) w.length) (mR (nOf (lenR Lf) w.length)) (LsR Lf (nOf (lenR Lf) w.length))
        (5 * nOf (lenR Lf) w.length + 4 + 1) (tk (lenR Lf (nOf (lenR Lf) w.length)) w) ++
      dp (lenR Lf (nOf (lenR Lf) w.length)) w
  | false => w ++ [false]

theorem GallR_app (f : List Bool -> List Bool) (Lf : Nat -> Nat) (v u : List Bool) (n : Nat)
    (h0 : lenR Lf 0 <= (v ++ u).length) (hn : nOf (lenR Lf) (v ++ u).length = n) (hv : v.length = lenR Lf n) :
    GallR f Lf (v ++ u) = Ginj f n (mR n) (LsR Lf n) (5 * n + 4 + 1) v ++ u := by
  unfold GallR
  rw [ble_true_of_le _ _ h0]
  show Ginj f (nOf (lenR Lf) (v ++ u).length) (mR (nOf (lenR Lf) (v ++ u).length)) (LsR Lf (nOf (lenR Lf) (v ++ u).length))
        (5 * nOf (lenR Lf) (v ++ u).length + 4 + 1)
        (tk (lenR Lf (nOf (lenR Lf) (v ++ u).length)) (v ++ u)) ++
      dp (lenR Lf (nOf (lenR Lf) (v ++ u).length)) (v ++ u) = _
  rw [hn, ← hv, tk_app, dp_app]

theorem len_GallR (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (w : List Bool) :
    (GallR f Lf w).length = w.length + 1 := by
  unfold GallR
  cases e : Nat.ble (lenR Lf 0) w.length with
  | false => exact len_app w [false]
  | true =>
    have h0 := Found.Owf48.ble_t _ _ e
    have hle := Found.Owf48.nOf_le (lenR Lf) w.length h0
    generalize nOf (lenR Lf) w.length = n at hle ⊢
    have ⟨r, hr⟩ := Found.Owf10.exists_add _ _ hle
    have hw : w.length = lenR Lf n + r := hr.symm
    show (Ginj f n (mR n) (LsR Lf n) (5 * n + 4 + 1) (tk (lenR Lf n) w) ++ dp (lenR Lf n) w).length = w.length + 1
    rw [len_app, len_GinjR f Lf n (hlf n) _ (len_tk _ _ w hw), len_dp _ _ w hw, hw, Nat.add_right_comm]

/-- A polynomial bound for lenR (n+1) when Lf <= eL. -/
def lenBR (eL : PE) : PE :=
  let X : PE := .add .x (.c 1)
  let A : PE := .add (.add (.mul (.c 5) X) (.c 4)) (.c 1)
  .add (.mul (.add (.mul A (.add X X)) (.c 1)) (.mul A (.add (comp eL X) (.add X (.c 1))))) (.mul A (.add X X))

theorem len_boundR (Lf : Nat -> Nat) (eL : PE) (hL : forall n, Lf n <= pe eL n) (n : Nat) :
    lenR Lf (n + 1) <= pe (lenBR eL) n := by
  show ((5 * (n + 1) + 4 + 1) * (n + 1 + (n + 1)) + 1) * ((5 * (n + 1) + 4 + 1) * (Lf (n + 1) + (n + 1 + 1))) +
      (5 * (n + 1) + 4 + 1) * (n + 1 + (n + 1)) <=
    ((5 * (n + 1) + 4 + 1) * (n + 1 + (n + 1)) + 1) *
        ((5 * (n + 1) + 4 + 1) * (pe (comp eL (.add .x (.c 1))) n + (n + 1 + 1))) +
      (5 * (n + 1) + 4 + 1) * (n + 1 + (n + 1))
  rw [pe_comp]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hL (n + 1)) _))) _

end Found.Owf65

#print axioms Found.Owf65.reg_gen_l
#print axioms Found.Owf65.out_lenR
#print axioms Found.Owf65.len_GinjR
#print axioms Found.Owf65.GallR_app
#print axioms Found.Owf65.len_GallR
#print axioms Found.Owf65.len_boundR
