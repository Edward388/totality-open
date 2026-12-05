/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 67. found/Owf67 -- regular one-way functions give generators of any polynomial
  stretch (the GKL / HILL regular case), in the advice model with the laws of pieces 9--66.

    * len_ones, LF, len_Freg: |Freg w| = N + 1 + Lf(n) + kf(n) + 1 for |w| = N, n = nOf (Nl kf) N;
    * eLF, LF_bound: a polynomial bound for LF when kf n <= n and Lf <= eL (eL monotone in n is
      not needed: pe is monotone);
    * coll_Freg_all: coll(Freg(U_N)) * 2 <= 3 * 2^N on every length N;
    * reg_prga_owf: a regular strong one-way f (InvLaw, RegLaw, GLLaw for Freg and the generator
      laws) gives a one-bit-stretch generator GallR (Freg f kf) LF on every seed length;
    * reg_stretch: with the hybrid law, any polynomial stretch.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf66

namespace Found.Owf67

open Found.Pnp3 (OM PE pe pe_mono)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf9 (PRGa Gk HybLaw)
open Found.Owf20 (rT)
open Found.Owf27 (StrongOWa GLLaw gl)
open Found.Owf28 (PredLaw)
open Found.Owf36 (img)
open Found.Owf37 (tk dp len_tk len_dp len_app)
open Found.Owf40 (CopyLaw)
open Found.Owf43 (HashLaw)
open Found.Owf48 (nOf nOf_le)
open Found.Owf50 (PadLaw)
open Found.Owf52 (coll Reg)
open Found.Owf57 (InvLaw)
open Found.Owf58 (ones Nl Freg len_rT_ge)
open Found.Owf59 (RegLaw Nl_ge)
open Found.Owf60 (reg_strong)
open Found.Owf62 (coll_Freg)
open Found.Owf64 (lenR)
open Found.Owf65 (GallR)
open Found.Owf66 (reg_prga)

theorem len_ones : forall n, (ones n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_ones n)

def LF (Lf kf : Nat -> Nat) (N : Nat) : Nat :=
  N + 1 + (Lf (nOf (Nl kf) N) + (kf (nOf (Nl kf) N) + 1))

theorem Nl_zero (kf : Nat -> Nat) (N : Nat) : Nl kf 0 <= N := Nat.zero_le N

theorem len_Freg (f : List Bool -> List Bool) (kf Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (N : Nat) (w : List Bool) (hw : w.length = N) :
    (Freg f kf w).length = LF Lf kf N := by
  have hle := nOf_le (Nl kf) N (Nl_zero kf N)
  unfold Freg LF
  rw [hw]
  generalize nOf (Nl kf) N = n at hle ⊢
  have ⟨d, hd⟩ := Found.Owf10.exists_add n N (Nat.le_trans (Nl_ge kf n) hle)
  have hw' : w.length = n + d := hw.trans hd.symm
  have hx := len_tk n d w hw'
  have hs := len_dp n d w hw'
  have hkd : (kf n + 1) * n <= d := by
    have h2 : n + (kf n + 1) * n <= n + d := by rw [hd]; exact hle
    exact Found.Owf3.add_cancel_le n _ _ h2
  have hr : (rT (kf n + 1) (tk n w) (dp n w)).length = kf n + 1 := len_rT_ge _ _ _ (by rw [hs, hx]; exact hkd)
  show (ones n ++ false :: (dp n w ++ (f (tk n w) ++ rT (kf n + 1) (tk n w) (dp n w)))).length = _
  rw [len_app, len_ones]
  show n + ((dp n w ++ (f (tk n w) ++ rT (kf n + 1) (tk n w) (dp n w))).length + 1) = _
  rw [len_app, len_app, hs, hlf n _ hx, hr, ← hd]
  generalize Lf n = A
  generalize kf n + 1 = B
  lib_nat

def eLF (eL : PE) : PE := .add (.add (.add .x (.c 1)) eL) (.add .x (.c 1))

theorem LF_bound (Lf kf : Nat -> Nat) (eL : PE) (hk : forall n, kf n <= n) (hL : forall n, Lf n <= pe eL n)
    (N : Nat) : LF Lf kf N <= pe (eLF eL) N := by
  have hle := nOf_le (Nl kf) N (Nl_zero kf N)
  have hn : nOf (Nl kf) N <= N := Nat.le_trans (Nl_ge kf _) hle
  show N + 1 + (Lf (nOf (Nl kf) N) + (kf (nOf (Nl kf) N) + 1)) <= N + 1 + pe eL N + (N + 1)
  rw [← Nat.add_assoc]
  refine Nat.add_le_add (Nat.add_le_add_left ?_ _) (Nat.add_le_add_right (Nat.le_trans (hk _) hn) 1)
  exact Nat.le_trans (hL _) (pe_mono _ _ hn eL)

theorem coll_Freg_all (f : List Bool -> List Bool) (kf Lf : Nat -> Nat) (hr : forall n, Reg f n (kf n))
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (N : Nat) :
    coll (img (Freg f kf) (allBits N)) * 2 <= 3 * pow2 N := by
  have hle := nOf_le (Nl kf) N (Nl_zero kf N)
  generalize hn : nOf (Nl kf) N = n at hle
  have ⟨r1, hr1⟩ := Found.Owf10.exists_add _ _ hle
  subst hr1
  exact coll_Freg f kf Lf hr hlf n r1 hn

/-- Regular strong one-way functions give a one-bit-stretch generator on every seed length. -/
theorem reg_prga_owf (M : OM) (encA encW : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (kf Lf : Nat -> Nat) (eL : PE) (hk : forall n, kf n <= n)
    (hL : forall n, Lf n <= pe eL n) (hr : forall n, Reg f n (kf n))
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kf)
    (hgl : GLLaw M encA (Freg f kf)) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ)
    (hhl : HashLaw M encA encS) (hpad : PadLaw M encA encW (lenR (LF Lf kf)))
    (heasy : Exists fun pf : M.Prog => Exists fun e : PE =>
      forall x, M.run pf (pe e x.length) x = some (GallR (Freg f kf) (LF Lf kf) x)) :
    PRGa M encA (GallR (Freg f kf) (LF Lf kf)) :=
  reg_prga M encA encW (Freg f kf) (LF Lf kf) (eLF eL) (LF_bound Lf kf eL hk hL)
    (coll_Freg_all f kf Lf hr hlf) (len_Freg f kf Lf hlf) encPQ encS
    (gl M encA (Freg f kf) (reg_strong M encA encSV encR f kf Lf hk hr hlf hw hil hrl) hgl) hl hcl hhl hpad heasy

/-- Any polynomial stretch from a regular strong one-way function. -/
theorem reg_stretch (M : OM) (encA encW : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR encH : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (kf Lf : Nat -> Nat) (eL : PE) (hk : forall n, kf n <= n)
    (hL : forall n, Lf n <= pe eL n) (hr : forall n, Reg f n (kf n))
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kf)
    (hgl : GLLaw M encA (Freg f kf)) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ)
    (hhl : HashLaw M encA encS) (hpad : PadLaw M encA encW (lenR (LF Lf kf)))
    (heasy : Exists fun pf : M.Prog => Exists fun e : PE =>
      forall x, M.run pf (pe e x.length) x = some (GallR (Freg f kf) (LF Lf kf) x))
    (hyb : HybLaw M encA (GallR (Freg f kf) (LF Lf kf)) encH)
    (L : PE) (n1 : Nat) (hLn : forall n, n1 <= n -> 1 <= pe L n) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a,
      count (fun s => acc M D (pe b n) (encA a (Gk (GallR (Freg f kf) (LF Lf kf)) (pe L n) s))) (allBits n) *
          pow2 (pe L n) * (pe e n + 2) <=
        count (fun u => acc M D (pe b n) (encA a u)) (allBits (pe L n)) * pow2 n * (pe e n + 2) +
          pow2 (n + pe L n) :=
  Found.Owf10.stretch_prg M encA (GallR (Freg f kf) (LF Lf kf)) encH
    (reg_prga_owf M encA encW encSV encR f kf Lf eL hk hL hr hlf encPQ encS hw hil hrl hgl hl hcl hhl hpad heasy)
    hyb L n1 hLn D b e

end Found.Owf67

#print axioms Found.Owf67.len_ones
#print axioms Found.Owf67.Nl_zero
#print axioms Found.Owf67.len_Freg
#print axioms Found.Owf67.LF_bound
#print axioms Found.Owf67.coll_Freg_all
#print axioms Found.Owf67.reg_prga_owf
#print axioms Found.Owf67.reg_stretch
