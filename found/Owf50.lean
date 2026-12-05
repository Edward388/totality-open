/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 50. found/Owf50 -- one-to-one one-way functions give a one-bit-stretch generator on
  every seed length (the PRGa form of piece 9), hence (piece 10) any polynomial stretch.

    * PadLaw: a distinguisher on u ++ w (u of length l(n) + 1) is a distinguisher on u with w in
      its advice; its time bound is measured in n;
    * lenP_ge: n <= l(n);
    * pad_all: the inequality of Owf47 at the seed lengths l(n) gives the PRGa inequality on every
      seed length k (n = nOf l k, the remaining k - l(n) bits are copied);
    * inj_prga: InjOn, HardCore and the laws give PRGa for Gall.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf49

namespace Found.Owf50

open Found.Pnp3 (OM PE pe comp pe_comp pe_mono)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL count_split)
open Found.Owf9 (PRGa cntGa cntUa)
open Found.Owf10 (sumL_bv sumL_congr mul_assoc')
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf27 (HardCore)
open Found.Owf28 (PredLaw)
open Found.Owf29 (mono_E)
open Found.Owf36 (InjOn)
open Found.Owf39 (sum_le)
open Found.Owf40 (CopyLaw)
open Found.Owf43 (HashLaw)
open Found.Owf44 (Ginj)
open Found.Owf46 (mP LsP lenP)
open Found.Owf47 (inj_gen_l)
open Found.Owf48 (nOf nOf_ge nOf_le nOf_max)
open Found.Owf49 (Gall Gall_app len_Gall out_len lenB len_bound)

def PadLaw (M : OM) (encA : List Bool -> List Bool -> List Bool) (encW : List Bool -> List Bool -> List Bool)
    (l : Nat -> Nat) : Prop :=
  forall (D : M.Prog) (b : PE), Exists fun D' : M.Prog => Exists fun b' : PE =>
    forall (n : Nat) (a w u : List Bool),
      acc M D' (pe b' n) (encA (encW w a) u) = acc M D (pe b (l n + w.length)) (encA a (u ++ w))

theorem lenP_ge (Lf : Nat -> Nat) (n : Nat) : n <= lenP Lf n := by
  show n <= mP n * LsP Lf n + (n + n + 1 + 1) * (n + n)
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  rw [Nat.succ_mul]
  exact Nat.le_trans (Nat.le_add_right n n) (Nat.le_add_left _ _)

/-- Padding: the inequality at seed lengths l(n) gives the PRGa inequality on every seed length. -/
theorem pad_all (M : OM) (encA encW : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (eL : PE) (hLf : forall n, Lf n <= pe eL n)
    (D D' : M.Prog) (b b' e : PE)
    (hF : Exists fun n0 => forall n, n0 <= n -> forall a' : List Bool,
      count (fun w => acc M D' (pe b' n) (encA a' (Ginj f n (mP n) (LsP Lf n) (n + n + 1 + 1) w))) (allBits (lenP Lf n)) *
          2 * (pe (comp e (lenB eL)) n + 2) <=
        count (fun u => acc M D' (pe b' n) (encA a' u)) (allBits (mP n * LsP Lf n + mP n)) * (pe (comp e (lenB eL)) n + 2) +
          2 * pow2 (lenP Lf n))
    (hlaw : forall (n : Nat) (a w u : List Bool),
      acc M D' (pe b' n) (encA (encW w a) u) = acc M D (pe b (lenP Lf n + w.length)) (encA a (u ++ w))) :
    Exists fun n0 => forall k, n0 <= k -> forall a,
      (cntGa M encA (Gall f Lf) D b k a * 2) * (pe e k + 2) <= cntUa M encA D b k a * (pe e k + 2) + pow2 (k + 1) := by
  cases hF with
  | intro n0 hn0 =>
    refine Exists.intro (lenP Lf n0 + n0 + lenP Lf 0) (fun k hk a => ?_)
    have h0 : lenP Lf 0 <= k := Nat.le_trans (Nat.le_add_left _ _) hk
    have hk1 : lenP Lf n0 <= k := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ n0) (Nat.le_add_right _ _)) hk
    have hk2 : n0 <= k := Nat.le_trans (Nat.le_trans (Nat.le_add_left n0 _) (Nat.le_add_right _ _)) hk
    have hge := nOf_ge (lenP Lf) k n0 hk1 hk2
    have hle := nOf_le (lenP Lf) k h0
    have hmax := nOf_max (lenP Lf) (lenP_ge Lf) k
    generalize hn : nOf (lenP Lf) k = n at hge hle hmax
    have ⟨r, hr⟩ := Found.Owf10.exists_add _ _ hle
    have hE : pe e k + 2 <= pe (comp e (lenB eL)) n + 2 := by
      rw [pe_comp]
      exact Nat.add_le_add_right (pe_mono _ _ (Nat.le_trans (Nat.le_of_lt hmax) (len_bound Lf eL hLf n)) e) 2
    let E' := pe (comp e (lenB eL)) n + 2
    have hG : cntGa M encA (Gall f Lf) D b k a =
        sumL (fun w => count (fun v => acc M D' (pe b' n) (encA (encW w a) (Ginj f n (mP n) (LsP Lf n) (n + n + 1 + 1) v)))
          (allBits (lenP Lf n))) (allBits r) := by
      show count (fun s => acc M D (pe b k) (encA a (Gall f Lf s))) (allBits k) = _
      rw [← hr, count_split r (lenP Lf n), sumL_congr _ _ (fun s' => (sumL_bv _ _).symm) _, sumL_swap]
      refine sumL_congr_mem _ _ _ (fun w hw => ?_)
      rw [← sumL_bv]
      refine sumL_congr_mem _ _ _ (fun v hv => ?_)
      have hwl := allBits_len r w hw
      have hvl := allBits_len _ v hv
      have hlen : (v ++ w).length = lenP Lf n + r := by rw [Found.Owf37.len_app, hvl, hwl]
      show bv (acc M D (pe b (lenP Lf n + r)) (encA a (Gall f Lf (v ++ w)))) = _
      rw [Gall_app f Lf v w n (by rw [hlen, hr]; exact h0) (by rw [hlen, hr]; exact hn) hvl, hlaw n a w, hwl]
    have hU : cntUa M encA D b k a =
        sumL (fun w => count (fun u => acc M D' (pe b' n) (encA (encW w a) u)) (allBits (mP n * LsP Lf n + mP n)))
          (allBits r) := by
      show count (fun u => acc M D (pe b k) (encA a u)) (allBits (k + 1)) = _
      rw [← hr, Nat.add_right_comm, ← out_len, count_split r (mP n * LsP Lf n + mP n),
        sumL_congr _ _ (fun s' => (sumL_bv _ _).symm) _, sumL_swap]
      refine sumL_congr_mem _ _ _ (fun w hw => ?_)
      rw [← sumL_bv]
      refine sumL_congr _ _ (fun u => ?_) _
      have hwl := allBits_len r w hw
      show bv (acc M D (pe b (lenP Lf n + r)) (encA a (u ++ w))) = _
      rw [hlaw n a w u, hwl]
    have hsum := sum_le
      (fun w => count (fun v => acc M D' (pe b' n) (encA (encW w a) (Ginj f n (mP n) (LsP Lf n) (n + n + 1 + 1) v)))
        (allBits (lenP Lf n)))
      (fun w => count (fun u => acc M D' (pe b' n) (encA (encW w a) u)) (allBits (mP n * LsP Lf n + mP n)))
      (2 * E') E' (2 * pow2 (lenP Lf n))
      (fun w => by rw [← mul_assoc']; exact hn0 n hge (encW w a)) (allBits r)
    rw [← mul_assoc', Found.Owf6.count_const] at hsum
    rw [hG, hU]
    refine mono_E _ _ _ _ E' (Nat.le_trans hsum (Nat.le_of_eq ?_)) hE
    rw [← hr, Nat.add_right_comm, Found.Owf5.pow2_add (lenP Lf n + 1) r]
    have e : bv true * pow2 r * (2 * pow2 (lenP Lf n)) = pow2 (lenP Lf n + 1) * pow2 r := by
      show 1 * pow2 r * (2 * pow2 (lenP Lf n)) = (pow2 (lenP Lf n) + pow2 (lenP Lf n)) * pow2 r
      generalize pow2 r = R
      generalize pow2 (lenP Lf n) = P
      lib_nat
    rw [e]

/-- One-to-one one-way functions with a hard-core bit give a one-bit-stretch generator. -/
theorem inj_prga (M : OM) (encA encW : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (eL : PE) (hLf : forall n, Lf n <= pe eL n)
    (hi : forall n, InjOn f n) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hc : HardCore M encA f) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (hhl : HashLaw M encA encS)
    (hpad : PadLaw M encA encW (lenP Lf))
    (heasy : Exists fun pf : M.Prog => Exists fun e : PE => forall x, M.run pf (pe e x.length) x = some (Gall f Lf x)) :
    PRGa M encA (Gall f Lf) where
  easy := heasy
  stretch := len_Gall f Lf hlf
  fool := fun D b e => by
    cases hpad D b with
    | intro D' hD =>
      cases hD with
      | intro b' hD =>
        exact pad_all M encA encW f Lf eL hLf D D' b b' e
          (inj_gen_l M encA f Lf hi hlf encPQ encS hc hl hcl hhl D' b' (comp e (lenB eL))) hD

end Found.Owf50

#print axioms Found.Owf50.lenP_ge
#print axioms Found.Owf50.pad_all
#print axioms Found.Owf50.inj_prga
