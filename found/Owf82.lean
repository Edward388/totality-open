/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 82. found/Owf82 -- generators from one-way functions with a computable layer index
  (no regularity): the all-length known-layer function Fvar (piece 81) has collision count at
  most 1.5 times the input count, so the regular-case generator (pieces 61--67) applies to it.

    * gVP, pair_pad: the padded hash compares like the unpadded one;
    * coll_Fvar, coll_Fvar_all: coll(Fvar(U_N)) * 2 <= 3 * 2^N on every length N;
    * len_Fvar: |Fvar w| = LF Lf kI |w| (the output length of piece 67 with kf = kI);
    * var_prga: a strong one-way f (InvLaw, RegLaw kI, GLLaw for Fvar and the generator laws, and
      a program for the generator, i.e. a computable layer index) gives a one-bit-stretch generator
      on every seed length;
    * var_stretch: with the hybrid law, any polynomial stretch.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf81

namespace Found.Owf82

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf9 (PRGa Gk HybLaw)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf27 (StrongOWa GLLaw gl)
open Found.Owf28 (PredLaw)
open Found.Owf33 (sumL_mulL)
open Found.Owf36 (img)
open Found.Owf37 (tk dp len_tk len_dp len_app)
open Found.Owf40 (CopyLaw)
open Found.Owf41 (beqL_app)
open Found.Owf43 (HashLaw)
open Found.Owf48 (nOf nOf_le)
open Found.Owf50 (PadLaw)
open Found.Owf52 (coll)
open Found.Owf57 (InvLaw)
open Found.Owf58 (ones Nl len_rT_ge)
open Found.Owf59 (RegLaw Nl_ge)
open Found.Owf62 (coll_img_eq sumL_split3 col1 beqL_pre bv3)
open Found.Owf64 (lenR)
open Found.Owf65 (GallR)
open Found.Owf66 (reg_prga)
open Found.Owf67 (LF eLF LF_bound len_ones)
open Found.Owf77 (kv kv_le gV var_hash)
open Found.Owf81 (padTo beqL_pad kI hV len_hV Fvar Fvar_eq var_strong_all)

def gVP (f : List Bool -> List Bool) (n : Nat) (s x : List Bool) : List Bool := f x ++ hV f n x s

theorem pair_pad (f : List Bool -> List Bool) (n L : Nat) (hlf : forall x, x.length = n -> (f x).length = L)
    (s x x' : List Bool) (hx : x.length = n) (hx' : x'.length = n) (hs : (n + 1) * n <= s.length) :
    bv (beqL (gVP f n s x') (gVP f n s x)) = bv (beqL (gV f n s x') (gV f n s x)) := by
  have hfl : (f x').length = (f x).length := by rw [hlf x' hx', hlf x hx]
  show bv (beqL (f x' ++ hV f n x' s) (f x ++ hV f n x s)) =
    bv (beqL (f x' ++ rT (kv f n x') x' s) (f x ++ rT (kv f n x) x s))
  rw [beqL_app _ _ _ _ hfl, beqL_app _ _ _ _ hfl]
  cases e : beqL (f x') (f x) with
  | false => rfl
  | true =>
    have hf : f x' = f x := Found.Owf2.beqL_eq _ _ e
    have hk : kv f n x' = kv f n x := by
      show Found.Owf73.clog (count (fun y => beqL (f y) (f x')) (allBits n)) + 1 =
        Found.Owf73.clog (count (fun y => beqL (f y) (f x)) (allBits n)) + 1
      rw [hf]
    have hl : forall z, z.length = n -> (rT (kv f n z) z s).length = kv f n z := fun z hz =>
      len_rT_ge _ _ _ (by rw [hz]; exact Nat.le_trans (Nat.mul_le_mul_right n (kv_le f n z)) hs)
    show bv (true && beqL (padTo (n + 1) (rT (kv f n x') x' s)) (padTo (n + 1) (rT (kv f n x) x s))) =
      bv (true && beqL (rT (kv f n x') x' s) (rT (kv f n x) x s))
    rw [beqL_pad (n + 1) _ _ (by rw [hl x' hx', hl x hx, hk])]

theorem coll_Fvar (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (n r1 : Nat)
    (hn : nOf (Nl kI) (Nl kI n + r1) = n) :
    coll (img (Fvar f) (allBits (Nl kI n + r1))) * 2 <= 3 * pow2 (Nl kI n + r1) := by
  have inner : forall s1 s x, InL s1 (allBits r1) -> InL s (allBits ((n + 1) * n)) -> InL x (allBits n) ->
      sumL (fun w' => bv (beqL (Fvar f w') (Fvar f (x ++ (s ++ s1))))) (allBits (n + (n + 1) * n + r1)) =
        sumL (fun x' => bv (beqL (gVP f n s x') (gVP f n s x))) (allBits n) := by
    intro s1 s x hs1 hs hx
    have l1 := allBits_len r1 s1 hs1
    have l2 := allBits_len ((n + 1) * n) s hs
    have l3 := allBits_len n x hx
    rw [sumL_split3 _ n ((n + 1) * n) r1]
    have e1 : forall s1', InL s1' (allBits r1) ->
        sumL (fun s' => sumL (fun x' => bv (beqL (Fvar f (x' ++ (s' ++ s1'))) (Fvar f (x ++ (s ++ s1)))))
            (allBits n)) (allBits ((n + 1) * n)) =
          bv (beqL s1' s1) * sumL (fun x' => bv (beqL (gVP f n s x') (gVP f n s x))) (allBits n) := by
      intro s1' hs1'
      have l1' := allBits_len r1 s1' hs1'
      have e2 : forall s', InL s' (allBits ((n + 1) * n)) ->
          sumL (fun x' => bv (beqL (Fvar f (x' ++ (s' ++ s1'))) (Fvar f (x ++ (s ++ s1))))) (allBits n) =
            bv (beqL s1' s1) * (bv (beqL s' s) * sumL (fun x' => bv (beqL (gVP f n s' x') (gVP f n s x))) (allBits n)) := by
        intro s' hs'
        have l2' := allBits_len ((n + 1) * n) s' hs'
        rw [← sumL_mulL, ← sumL_mulL]
        refine sumL_congr_mem _ _ _ (fun x' hx' => ?_)
        have l3' := allBits_len n x' hx'
        show bv (beqL (Fvar f (x' ++ (s' ++ s1'))) (Fvar f (x ++ (s ++ s1)))) =
          bv (beqL s1' s1) * (bv (beqL s' s) * bv (beqL (gVP f n s' x') (gVP f n s x)))
        rw [Fvar_eq f n r1 x' s' s1' l3' l2' l1' hn, Fvar_eq f n r1 x s s1 l3 l2 l1 hn, beqL_pre,
          beqL_app _ _ _ _ (by rw [Found.Owf37.len_app, Found.Owf37.len_app, l1, l2, l1', l2']),
          beqL_app _ _ _ _ (by rw [l2, l2'])]
        exact bv3 _ _ _
      rw [sumL_congr_mem _ _ _ e2, sumL_mulL]
      exact congrArg (HMul.hMul (bv (beqL s1' s1)))
        (col1 ((n + 1) * n) s l2 (fun s' => sumL (fun x' => bv (beqL (gVP f n s' x') (gVP f n s x))) (allBits n)))
    rw [sumL_congr_mem _ _ _ e1]
    exact col1 r1 s1 l1 (fun _ => sumL (fun x' => bv (beqL (gVP f n s x') (gVP f n s x))) (allBits n))
  rw [coll_img_eq]
  show sumL (fun w => sumL (fun w' => bv (beqL (Fvar f w') (Fvar f w))) (allBits (n + (n + 1) * n + r1)))
      (allBits (n + (n + 1) * n + r1)) * 2 <= 3 * pow2 (n + (n + 1) * n + r1)
  rw [sumL_split3 _ n ((n + 1) * n) r1]
  have e3 : forall s1, InL s1 (allBits r1) ->
      sumL (fun s => sumL (fun x => sumL (fun w' => bv (beqL (Fvar f w') (Fvar f (x ++ (s ++ s1)))))
          (allBits (n + (n + 1) * n + r1))) (allBits n)) (allBits ((n + 1) * n)) =
        sumL (fun s => coll (img (gV f n s) (allBits n))) (allBits ((n + 1) * n)) := by
    intro s1 hs1
    refine sumL_congr_mem _ _ _ (fun s hs => ?_)
    rw [coll_img_eq]
    have hsl := allBits_len _ s hs
    refine sumL_congr_mem _ _ _ (fun x hx => ?_)
    rw [inner s1 s x hs1 hs hx]
    refine sumL_congr_mem _ _ _ (fun x' hx' => ?_)
    exact pair_pad f n (Lf n) (hlf n) s x x' (allBits_len n x hx) (allBits_len n x' hx') (Nat.le_of_eq hsl.symm)
  rw [sumL_congr_mem _ _ _ e3, Found.Owf20.sumL_const_eq, Found.Owf6.count_const]
  have hh := var_hash f n (Lf n) (hlf n)
  generalize sumL (fun s => coll (img (gV f n s) (allBits n))) (allBits ((n + 1) * n)) = C at hh ⊢
  rw [Found.Owf5.pow2_add, Found.Owf5.pow2_add]
  generalize pow2 ((n + 1) * n) = Hs at hh ⊢
  generalize pow2 n = Z at hh ⊢
  generalize pow2 r1 = R
  have h7 := Nat.mul_le_mul_left R hh
  have e6 : bv true * R * C * 2 = R * (C * 2) := by
    show 1 * R * C * 2 = R * (C * 2)
    lib_nat
  have e7 : 3 * (Z * Hs * R) = R * (3 * (Z * Hs)) := by lib_nat
  rw [e6, e7]
  exact h7

theorem Nl_zero (N : Nat) : Nl kI 0 <= N := Nat.zero_le N

theorem coll_Fvar_all (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (N : Nat) :
    coll (img (Fvar f) (allBits N)) * 2 <= 3 * pow2 N := by
  have hle := nOf_le (Nl kI) N (Nl_zero N)
  generalize hn : nOf (Nl kI) N = n at hle
  have ⟨r1, hr1⟩ := Found.Owf10.exists_add _ _ hle
  subst hr1
  exact coll_Fvar f Lf hlf n r1 hn

theorem len_Fvar (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (N : Nat) (w : List Bool) (hw : w.length = N) :
    (Fvar f w).length = LF Lf kI N := by
  have hle := nOf_le (Nl kI) N (Nl_zero N)
  unfold Fvar LF
  rw [hw]
  generalize nOf (Nl kI) N = n at hle ⊢
  have ⟨d, hd⟩ := Found.Owf10.exists_add n N (Nat.le_trans (Nl_ge kI n) hle)
  have hw' : w.length = n + d := hw.trans hd.symm
  have hx := len_tk n d w hw'
  have hs := len_dp n d w hw'
  have hkd : (n + 1) * n <= d := by
    have h2 : n + (n + 1) * n <= n + d := by rw [hd]; exact hle
    exact Found.Owf3.add_cancel_le n _ _ h2
  have hr : (hV f n (tk n w) (dp n w)).length = n + 1 := len_hV f n _ _ hx (by rw [hs]; exact hkd)
  show (ones n ++ false :: (dp n w ++ (f (tk n w) ++ hV f n (tk n w) (dp n w)))).length = _
  rw [len_app, len_ones]
  show n + ((dp n w ++ (f (tk n w) ++ hV f n (tk n w) (dp n w))).length + 1) = _
  rw [len_app, len_app, hs, hlf n _ hx, hr, ← hd]
  show n + (d + (Lf n + (n + 1)) + 1) = n + d + 1 + (Lf n + (n + 1))
  generalize Lf n = A
  generalize n + 1 = B
  lib_nat

/-- One-way functions with a computable layer index give one-bit-stretch generators. -/
theorem var_prga (M : OM) (encA encW : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (eL : PE)
    (hL : forall n, Lf n <= pe eL n) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kI)
    (hgl : GLLaw M encA (Fvar f)) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ)
    (hhl : HashLaw M encA encS) (hpad : PadLaw M encA encW (lenR (LF Lf kI)))
    (heasy : Exists fun pf : M.Prog => Exists fun e : PE =>
      forall x, M.run pf (pe e x.length) x = some (GallR (Fvar f) (LF Lf kI) x)) :
    PRGa M encA (GallR (Fvar f) (LF Lf kI)) :=
  reg_prga M encA encW (Fvar f) (LF Lf kI) (eLF eL) (LF_bound Lf kI eL (fun n => Nat.le_refl n) hL)
    (coll_Fvar_all f Lf hlf) (len_Fvar f Lf hlf) encPQ encS
    (gl M encA (Fvar f) (var_strong_all M encA encSV encR f Lf hlf hw hil hrl) hgl) hl hcl hhl hpad heasy

/-- Any polynomial stretch from a one-way function with a computable layer index. -/
theorem var_stretch (M : OM) (encA encW : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR encH : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (eL : PE)
    (hL : forall n, Lf n <= pe eL n) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kI)
    (hgl : GLLaw M encA (Fvar f)) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ)
    (hhl : HashLaw M encA encS) (hpad : PadLaw M encA encW (lenR (LF Lf kI)))
    (heasy : Exists fun pf : M.Prog => Exists fun e : PE =>
      forall x, M.run pf (pe e x.length) x = some (GallR (Fvar f) (LF Lf kI) x))
    (hyb : HybLaw M encA (GallR (Fvar f) (LF Lf kI)) encH)
    (L : PE) (n1 : Nat) (hLn : forall n, n1 <= n -> 1 <= pe L n) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a,
      count (fun s => acc M D (pe b n) (encA a (Gk (GallR (Fvar f) (LF Lf kI)) (pe L n) s))) (allBits n) *
          pow2 (pe L n) * (pe e n + 2) <=
        count (fun u => acc M D (pe b n) (encA a u)) (allBits (pe L n)) * pow2 n * (pe e n + 2) +
          pow2 (n + pe L n) :=
  Found.Owf10.stretch_prg M encA (GallR (Fvar f) (LF Lf kI)) encH
    (var_prga M encA encW encSV encR f Lf eL hL hlf encPQ encS hw hil hrl hgl hl hcl hhl hpad heasy)
    hyb L n1 hLn D b e

end Found.Owf82

#print axioms Found.Owf82.pair_pad
#print axioms Found.Owf82.coll_Fvar
#print axioms Found.Owf82.Nl_zero
#print axioms Found.Owf82.coll_Fvar_all
#print axioms Found.Owf82.len_Fvar
#print axioms Found.Owf82.var_prga
#print axioms Found.Owf82.var_stretch
