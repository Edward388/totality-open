/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 212. found/Owf212 -- the good candidate in RMN with the polynomial parameters and no
  law assumption (T332L, the general generator, P5a 2).

  Owf210.cand_goodL in RMN: StrongOWa (Fvar f) from Owf201 (InvLawU with the bound cf,
  RegLawU with cR = (x + 2)^2 + cf), GLLaw for FG (kfG lgC) f from Owf200 (f computable),
  PredLawU, CopyLawU and HashLawU from Owf155/167; the parameters are those of Owf211
  (j = ee = n, Lr = 1, R = L G).  Left as hypotheses: t + 1 = L G, the copy and hash length
  bounds, the part density, Good and one bit of stretch.
    * encN, cR, cR_z, cR_r, cR_k;
    * fvar_strongN: StrongOWa RMN (Fvar f);
    * cand_goodN.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf211
import found.Owf200

namespace Found.Owf212

open Found.Pnp3 (OM PE pe)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf8 (sumL)
open Found.Owf27 (StrongOWa)
open Found.Owf81 (kI Fvar)
open Found.Owf83 (bl)
open Found.Owf91 (FG)
open Found.Owf93 (sgI)
open Found.Owf94 (pcB)
open Found.Owf100 (RBu)
open Found.Owf101 (gRh)
open Found.Owf110 (kfG)
open Found.Owf111 (LFG)
open Found.Owf118 (realS unifS)
open Found.Owf120 (Good)
open Found.Owf123 (lgC)
open Found.Owf152 (cFG)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf211 (pDl pB pG pd pL one_le_LG one_le_d dd_ok main_ok)

def encN (a u : List Bool) : List Bool := enc u a

def cR (cf : PE) : PE := .add (.mul (.add .x (.c 2)) (.add .x (.c 2))) cf

theorem cR_z (Lf : Nat -> Nat) (cf : PE) (hLf : forall n, Lf n <= pe cf n) (n : Nat) :
    (n + 1) * n + (Lf n + (n + 1)) <= pe (cR cf) n := by
  show _ <= (n + 2) * (n + 2) + pe cf n
  have h : (n + 1) * n + (n + 1) <= (n + 2) * (n + 2) := Nat.le.intro (k := 2 * n + 3) (by lib_nat)
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add h (hLf n))
  generalize Lf n = A
  lib_nat

theorem cR_r (cf : PE) (n : Nat) : n + n + 2 <= pe (cR cf) n :=
  Nat.le_trans (Nat.le.intro (k := n * n + 2 * n + 2) (by lib_nat) : n + n + 2 <= (n + 2) * (n + 2))
    (Nat.le_add_right _ _)

theorem cR_k (cf : PE) (n : Nat) : n <= pe (cR cf) n :=
  Nat.le_trans (Nat.le_add_right n (n + 2)) (cR_r cf n)

theorem fvar_strongN (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) : StrongOWa RMN encN (Fvar f) :=
  Found.Owf201.var_strong_allU RMN encN Found.Owf143.encPQu Found.Owf160.encRn f Lf hlf cf (cR cf) hLf
    (cR_z Lf cf hLf) (cR_r cf) (cR_k cf) hw (Found.Owf156.inv_law_n cf) (Found.Owf160.reg_law_n kI (cR cf))

/-- The good candidate in RMN, no law assumed. -/
theorem cand_goodN (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (c c2 : PE) (hcc : forall n, pe (cFG cf) n <= pe c n)
    (D : RMN.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 m2 : Nat),
      t + 1 = pL n * pG n ->
      (t + 1) * pe c n <= pe c2 n -> m1 * ((t + 1) * (LFG (kfG lgC) f n + (n + 1))) <= pe c2 n ->
      m1 <= pe c2 n -> m1 * ((t + 1) * (LFG (kfG lgC) f n + (n + 1))) + m1 <= pe c n ->
      2 <= n -> pow2 n <= count (sgI f (kfG lgC) n) (allBits n) * pDl n ->
      Good (pL n * pG n) (sumL (gRh (pcB (RBu (FG (kfG lgC) f) n) (n + n)) (pL n * pG n)) (allBits (n + n)))
        (pL n * pG n) (pow2 (n + n)) ((n + n) * (pG n * pd n + n * pL n) + 1) n m2 ->
      m1 + m2 = bl (n + n) (t + 1) + 1 ->
      realS RMN encN (FG (kfG lgC) f) (LFG (kfG lgC) f) D b n a t m1 m2 * 2 * (pe e n + 2) * pow2 n * pow2 (n + 1) <=
        unifS RMN encN (LFG (kfG lgC) f) D b n a t m1 m2 * (pe e n + 2) * pow2 n * pow2 (n + 1) +
        pow2 (m2 * bl (n + n) (t + 1)) * pow2 m2 * pow2 (m1 * ((t + 1) * (LFG (kfG lgC) f n + (n + 1)))) * pow2 m1 *
          ((pe e n + 2) * 2 * pow2 (n + 1) + (pe e n + 2) * 6 * pow2 n + (t + 1) * pow2 n * pow2 (n + 1)) := by
  have ⟨n0, h0⟩ := Found.Owf210.cand_goodL RMN encN Found.Owf167.encPn f Lf hlf cf hLf lgC Found.Owf143.encPQu
    Found.Owf148.encSu c2 (fvar_strongN f Lf hlf cf hLf hw) (Found.Owf200.gl_law_FG f hf)
    (Found.Owf167.pred_law_n (cFG cf)) c hcc (Found.Owf155.copy_law_n c) (Found.Owf155.hash_law_n c2) D b e
  refine Exists.intro n0 (fun n hn a t m1 m2 ht ht1 hs1 hm1 hsm hn2 hden hgood hm => ?_)
  exact h0 n hn a t (pL n) (pG n) (pd n) n n (pL n * pG n) 1 (pDl n) m1 m2 ht1 hs1 hm1 hsm
    (Nat.le_trans (Nat.le_succ 1) hn2) (one_le_LG n) (one_le_d n) hn2 ht
    (dd_ok n)
    (Nat.le_of_eq (Nat.one_mul _).symm) hden (main_ok n) hgood hm

end Found.Owf212

#print axioms Found.Owf212.cR_z
#print axioms Found.Owf212.cR_r
#print axioms Found.Owf212.cR_k
#print axioms Found.Owf212.fvar_strongN
#print axioms Found.Owf212.cand_goodN
