/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 49. found/Owf49 -- the injective-OWF generator on every seed length.

    * len_blk, len_bls, len_Ginj: on seeds of length l(n) the generator outputs l(n) + 1 bits;
    * out_len: m Ls + m = l(n) + 1;
    * Gall: for a seed w with l(0) <= |w|, take n = nOf l |w|, apply Ginj to the first l(n) bits
      and copy the rest; shorter seeds get one bit appended;
    * Gall_app, len_Gall: Gall (v ++ u) = Ginj v ++ u for |v| = l(n) with n = nOf l |v ++ u|, and
      |Gall w| = |w| + 1;
    * lenB, len_bound: with Lf <= eL, l(n+1) <= lenB eL (n) (a polynomial).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf48

namespace Found.Owf49

open Found.Pnp3 (PE pe comp pe_comp)
open Found.Owf20 (rT len_rT)
open Found.Owf37 (tk dp len_tk len_dp len_app)
open Found.Owf41 (tk_app dp_app)
open Found.Owf44 (blk bls Ginj)
open Found.Owf46 (mP LsP lenP)
open Found.Owf48 (nOf)

theorem len_blk (f : List Bool -> List Bool) (Lf : Nat -> Nat) (n : Nat)
    (hlf : forall x, x.length = n -> (f x).length = Lf n) (v : List Bool) (hv : v.length = n + n) :
    (blk f n v).length = Lf n + (n + 1) := by
  show (f (tk n v) ++ (dp n v ++ [Found.Owf19.ip (tk n v) (dp n v)])).length = Lf n + (n + 1)
  rw [len_app, len_app, hlf _ (len_tk n n v hv), len_dp n n v hv]
  rfl

theorem len_bls (f : List Bool -> List Bool) (Lf : Nat -> Nat) (n : Nat)
    (hlf : forall x, x.length = n -> (f x).length = Lf n) :
    forall (j : Nat) (w : List Bool), w.length = j * (n + n) -> (bls f n j w).length = j * (Lf n + (n + 1))
  | 0, _, _ => (Nat.zero_mul _).symm
  | j + 1, w, hw => by
    have hw' : w.length = j * (n + n) + (n + n) := by rw [hw, Nat.succ_mul]
    show (bls f n j (tk (j * (n + n)) w) ++ blk f n (dp (j * (n + n)) w)).length = (j + 1) * (Lf n + (n + 1))
    rw [len_app, len_bls f Lf n hlf j _ (len_tk _ _ w hw'), len_blk f Lf n hlf _ (len_dp _ _ w hw'), Nat.succ_mul]

theorem out_len (Lf : Nat -> Nat) (n : Nat) : mP n * LsP Lf n + mP n = lenP Lf n + 1 := by
  show mP n * LsP Lf n + ((n + n + 1 + 1) * (n + n) + 1) = mP n * LsP Lf n + (n + n + 1 + 1) * (n + n) + 1
  exact (Nat.add_assoc _ _ _).symm

theorem len_Ginj (f : List Bool -> List Bool) (Lf : Nat -> Nat) (n : Nat)
    (hlf : forall x, x.length = n -> (f x).length = Lf n) (w : List Bool) (hw : w.length = lenP Lf n) :
    (Ginj f n (mP n) (LsP Lf n) (n + n + 1 + 1) w).length = lenP Lf n + 1 := by
  have hw' : w.length = mP n * LsP Lf n + (n + n + 1 + 1) * (n + n) := hw
  have hs := len_tk _ _ w hw'
  have hb := len_bls f Lf n hlf (n + n + 1 + 1) (dp (mP n * LsP Lf n) w) (len_dp _ _ w hw')
  show (tk (mP n * LsP Lf n) w ++ rT (mP n) (bls f n (n + n + 1 + 1) (dp (mP n * LsP Lf n) w)) (tk (mP n * LsP Lf n) w)).length = _
  rw [len_app, hs, len_rT (mP n) _ _ (by rw [hs, hb]; rfl), out_len]

def Gall (f : List Bool -> List Bool) (Lf : Nat -> Nat) (w : List Bool) : List Bool :=
  match Nat.ble (lenP Lf 0) w.length with
  | true =>
    Ginj f (nOf (lenP Lf) w.length) (mP (nOf (lenP Lf) w.length)) (LsP Lf (nOf (lenP Lf) w.length))
        (nOf (lenP Lf) w.length + nOf (lenP Lf) w.length + 1 + 1) (tk (lenP Lf (nOf (lenP Lf) w.length)) w) ++
      dp (lenP Lf (nOf (lenP Lf) w.length)) w
  | false => w ++ [false]

theorem ble_true_of_le : forall (a b : Nat), a <= b -> Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => ble_true_of_le a b (Nat.le_of_succ_le_succ h)

theorem Gall_app (f : List Bool -> List Bool) (Lf : Nat -> Nat) (v u : List Bool) (n : Nat)
    (h0 : lenP Lf 0 <= (v ++ u).length) (hn : nOf (lenP Lf) (v ++ u).length = n) (hv : v.length = lenP Lf n) :
    Gall f Lf (v ++ u) = Ginj f n (mP n) (LsP Lf n) (n + n + 1 + 1) v ++ u := by
  unfold Gall
  rw [ble_true_of_le _ _ h0]
  show Ginj f (nOf (lenP Lf) (v ++ u).length) (mP (nOf (lenP Lf) (v ++ u).length)) (LsP Lf (nOf (lenP Lf) (v ++ u).length))
        (nOf (lenP Lf) (v ++ u).length + nOf (lenP Lf) (v ++ u).length + 1 + 1)
        (tk (lenP Lf (nOf (lenP Lf) (v ++ u).length)) (v ++ u)) ++
      dp (lenP Lf (nOf (lenP Lf) (v ++ u).length)) (v ++ u) = _
  rw [hn, ← hv, tk_app, dp_app]

theorem len_Gall (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (w : List Bool) :
    (Gall f Lf w).length = w.length + 1 := by
  unfold Gall
  cases e : Nat.ble (lenP Lf 0) w.length with
  | false => exact len_app w [false]
  | true =>
    have h0 := Found.Owf48.ble_t _ _ e
    have hle := Found.Owf48.nOf_le (lenP Lf) w.length h0
    generalize nOf (lenP Lf) w.length = n at hle ⊢
    have ⟨r, hr⟩ := Found.Owf10.exists_add _ _ hle
    have hw : w.length = lenP Lf n + r := hr.symm
    show (Ginj f n (mP n) (LsP Lf n) (n + n + 1 + 1) (tk (lenP Lf n) w) ++ dp (lenP Lf n) w).length = w.length + 1
    rw [len_app, len_Ginj f Lf n (hlf n) _ (len_tk _ _ w hw), len_dp _ _ w hw, hw, Nat.add_right_comm]

/-- A polynomial bound for l(n+1) when Lf <= eL. -/
def lenB (eL : PE) : PE :=
  let X : PE := .add .x (.c 1)
  let A : PE := .add (.add (.add X X) (.c 1)) (.c 1)
  .add (.mul (.add (.mul A (.add X X)) (.c 1)) (.mul A (.add (comp eL X) (.add X (.c 1))))) (.mul A (.add X X))

theorem len_bound (Lf : Nat -> Nat) (eL : PE) (hL : forall n, Lf n <= pe eL n) (n : Nat) :
    lenP Lf (n + 1) <= pe (lenB eL) n := by
  show ((n + 1 + (n + 1) + 1 + 1) * (n + 1 + (n + 1)) + 1) * ((n + 1 + (n + 1) + 1 + 1) * (Lf (n + 1) + (n + 1 + 1))) +
      (n + 1 + (n + 1) + 1 + 1) * (n + 1 + (n + 1)) <=
    ((n + 1 + (n + 1) + 1 + 1) * (n + 1 + (n + 1)) + 1) *
        ((n + 1 + (n + 1) + 1 + 1) * (pe (comp eL (.add .x (.c 1))) n + (n + 1 + 1))) +
      (n + 1 + (n + 1) + 1 + 1) * (n + 1 + (n + 1))
  rw [pe_comp]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hL (n + 1)) _))) _

end Found.Owf49

#print axioms Found.Owf49.len_blk
#print axioms Found.Owf49.len_bls
#print axioms Found.Owf49.out_len
#print axioms Found.Owf49.len_Ginj
#print axioms Found.Owf49.ble_true_of_le
#print axioms Found.Owf49.Gall_app
#print axioms Found.Owf49.len_Gall
#print axioms Found.Owf49.len_bound
