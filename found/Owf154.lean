/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 154. found/Owf154 -- one good candidate for the guessed-index block with the
  unbounded copy and hash laws (T332L, the hash law, 9).

  Owf120.cand_good with CopyLaw and HashLaw replaced by Owf143.CopyLawU and Owf148.HashLawU
  (true in RMF, any constants), through Owf152.gen_FGU and Owf153; the new conditions are the
  length bounds of the hash seed and blocks, and |f x| <= pe cf |x|.
    * cand_goodU.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf153
import found.Owf120

namespace Found.Owf154

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf27 (StrongOWa GLLaw)
open Found.Owf28 (PredLaw)
open Found.Owf37 (tk)
open Found.Owf40 (CopyLaw)
open Found.Owf43 (HashLaw)
open Found.Owf57 (InvLaw)
open Found.Owf59 (RegLaw)
open Found.Owf81 (kI)
open Found.Owf83 (bl)
open Found.Owf91 (FG)
open Found.Owf93 (sgI)
open Found.Owf94 (pcB)
open Found.Owf100 (RBu)
open Found.Owf101 (gRh)
open Found.Owf110 (kfG)
open Found.Owf111 (LFG)
open Found.Owf115 (exists_div)
open Found.Owf118 (realS unifS)
open Found.Owf5 (pow2_add)

open Found.Owf120 (pow2_pow bl_mul Good choose_T2 eight_le)
open Found.Owf143 (CopyLawU)
open Found.Owf148 (HashLawU)
open Found.Owf152 (cFG)

/-- The bound for the good candidate. -/
theorem cand_goodU (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (cf : PE) (hLf : forall n, Lf n <= pe cf n) (lg : Nat -> Nat)
    (encPQn : Nat -> List Bool -> List Bool -> List Bool -> List Bool)
    (encSn : Nat -> Nat -> List Bool -> List Bool -> List Bool) (c2 : PE)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kI)
    (hgl : GLLaw M encA (FG (kfG lg) f)) (hl : PredLaw M encA) (hcl : CopyLawU M encA encPQn (cFG cf))
    (hhl : HashLawU M encA encSn c2) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t L G d j ee R Lr Dl m1 m2 : Nat),
      (t + 1) * pe (cFG cf) n <= pe c2 n -> m1 * ((t + 1) * (LFG (kfG lg) f n + (n + 1))) <= pe c2 n ->
      m1 <= pe c2 n -> m1 * ((t + 1) * (LFG (kfG lg) f n + (n + 1))) + m1 <= pe (cFG cf) n ->
      1 <= n -> 1 <= R -> 1 <= d -> 2 <= j -> t + 1 = L * G -> 2 * L * G <= d * d -> L * G <= Lr * R ->
      pow2 n <= count (sgI f (kfG lg) n) (allBits n) * Dl ->
      (2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3 + G * d + j * L) * Dl <= L * G ->
      Good (L * G) (sumL (gRh (pcB (RBu (FG (kfG lg) f) n) (n + n)) R) (allBits (n + n))) R (pow2 (n + n))
        ((n + n) * (G * d + j * L) + Lr) ee m2 ->
      m1 + m2 = bl (n + n) (t + 1) + 1 ->
      realS M encA (FG (kfG lg) f) (LFG (kfG lg) f) D b n a t m1 m2 * 2 * (pe e n + 2) * pow2 ee * pow2 (j + 1) <=
        unifS M encA (LFG (kfG lg) f) D b n a t m1 m2 * (pe e n + 2) * pow2 ee * pow2 (j + 1) +
        pow2 (m2 * bl (n + n) (t + 1)) * pow2 m2 * pow2 (m1 * ((t + 1) * (LFG (kfG lg) f n + (n + 1)))) * pow2 m1 *
          ((pe e n + 2) * 2 * pow2 (j + 1) + (pe e n + 2) * 6 * pow2 ee + (t + 1) * pow2 ee * pow2 (j + 1)) := by
  have ⟨na, ha0⟩ := Found.Owf153.cand_normU M encA (FG (kfG lg) f) (LFG (kfG lg) f) (sgI f (kfG lg)) D b e (cFG cf) c2
    (Found.Owf152.gen_FGU M encA encSV encR f Lf hlf cf hLf lg encPQn encSn c2 hw hil hrl hgl hl hcl hhl D b e)
  have ⟨nb, hb0⟩ := Found.Owf153.cand_norm0U M encA (FG (kfG lg) f) (LFG (kfG lg) f) (sgI f (kfG lg)) D b e (cFG cf) c2
    (Found.Owf153.gen_FG0U M encA encSV encR f Lf hlf cf hLf lg encPQn encSn c2 hw hil hrl hgl hl hcl hhl D b e)
  refine Exists.intro (na + nb) (fun n hn a t L G d j ee R Lr Dl m1 m2 ht1 hs1 hm1 hsm hN hR hd hj ht hdd hLr hden hP hgood hm => ?_)
  have hna : na <= n := Nat.le_trans (Nat.le_add_right na nb) hn
  have hnb : nb <= n := Nat.le_trans (Nat.le_add_left nb na) hn
  have hP0 : 1 <= pow2 (n + n) := Found.Owf1.pow2_pos _
  have hDl : 1 <= Dl := by
    cases Dl with
    | zero =>
      exfalso
      have h0 := Nat.le_trans (Found.Owf1.pow2_pos n) hden
      rw [Nat.mul_zero] at h0
      exact Nat.not_succ_le_zero 0 h0
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  -- the window bounds
  have hE : G * (R * (n + n) * d) + j * L * (R * (n + n)) <= (n + n) * (G * d + j * L) * R :=
    Nat.le_of_eq (by lib_nat)
  have hE' : L * G + (G * (R * (n + n) * d) + j * L * (R * (n + n))) <= ((n + n) * (G * d + j * L) + Lr) * R := by
    have e : ((n + n) * (G * d + j * L) + Lr) * R = (G * (R * (n + n) * d) + j * L * (R * (n + n))) + Lr * R := by lib_nat
    rw [e, Nat.add_comm (L * G)]
    exact Nat.add_le_add_left hLr _
  have hsum : sumL (gRh (pcB (RBu (FG (kfG lg) f) n) (n + n)) R) (allBits (n + n)) <= R * (n + n) * pow2 (n + n) :=
    Found.Owf115.sum_le_const _ _ _ (Found.Owf116.gr_le (FG (kfG lg) f) n R)
  have ha : L * G * sumL (gRh (pcB (RBu (FG (kfG lg) f) n) (n + n)) R) (allBits (n + n)) <=
      R * bl (n + n) (t + 1) * pow2 (n + n) := by
    rw [ht, bl_mul]
    refine Nat.le_trans (Nat.mul_le_mul_left _ hsum) (Nat.le_of_eq ?_)
    generalize pow2 (n + n) = P0
    lib_nat
  have ⟨T, hU, hmB, hcase⟩ := choose_T2 (L * G) _ R (pow2 (n + n)) _ _ _ ee _ m2 hR hP0 hE hE' ha hgood
  -- the part bound and the length budget
  have hSP : (2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3 + G * d + j * L) * pow2 (n + (n + 1)) <=
      L * G * sumL (fun u => bv (sgI f (kfG lg) n (tk n u))) (allBits (n + (n + 1))) := by
    rw [Found.Owf109.mean_P]
    refine Found.Owf10.mul_cancel_le Dl _ _ hDl ?_
    have e1 : Dl * ((2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3 + G * d + j * L) * pow2 (n + (n + 1))) =
        ((2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3 + G * d + j * L) * Dl) * pow2 (n + (n + 1)) := by
      generalize pow2 (n + (n + 1)) = P1
      generalize 2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3 + G * d + j * L = X
      lib_nat
    rw [e1]
    refine Nat.le_trans (Nat.mul_le_mul_right _ hP) ?_
    rw [pow2_add n (n + 1)]
    have e2 : Dl * (L * G * (pow2 (n + 1) * count (sgI f (kfG lg) n) (allBits n))) =
        L * G * pow2 (n + 1) * (count (sgI f (kfG lg) n) (allBits n) * Dl) := by
      generalize count (sgI f (kfG lg) n) (allBits n) = C
      generalize pow2 (n + 1) = Q
      lib_nat
    rw [e2]
    have e3 : L * G * (pow2 n * pow2 (n + 1)) = L * G * pow2 (n + 1) * pow2 n := by
      generalize pow2 n = A
      generalize pow2 (n + 1) = Q
      lib_nat
    rw [e3]
    exact Nat.mul_le_mul_left _ hden
  have hSle : 2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3 <= (t + 1) + T := by
    rw [ht]
    refine Nat.le_trans ?_ (Nat.le_add_right _ T)
    refine Nat.le_trans (Nat.le_add_right _ (G * d + j * L)) ?_
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.le_trans (Nat.mul_le_mul_left _ hDl) hP))
    rw [Nat.add_assoc _ (G * d)]
  have ⟨T', hT'⟩ := Found.Owf10.exists_add _ _ hSle
  -- the pseudo window mass
  have hpm := Found.Owf116.pwin_norm (FG (kfG lg) f) n (sgI f (kfG lg) n) R T
    (2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3) L G d j hN hR hd hdd
    hU hSP
  rw [← ht, ← pow2_pow] at hpm
  have hoP : count (fun W => !(Found.Owf101.pwin (FG (kfG lg) f) n (sgI f (kfG lg) n) R T
      (2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3) (t + 1) W)) (allBits (bl (n + (n + 1)) (t + 1))) * pow2 (j + 1) <=
      4 * pow2 (bl (n + (n + 1)) (t + 1)) := by
    refine Nat.le_trans hpm (Nat.le_of_eq ?_)
    generalize pow2 (bl (n + (n + 1)) (t + 1)) = X
    lib_nat
  have hout : count (fun W => !(Found.Owf101.pwin (FG (kfG lg) f) n (sgI f (kfG lg) n) R T
      (2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3) (t + 1) W)) (allBits (bl (n + (n + 1)) (t + 1))) * 2 <=
      pow2 (bl (n + (n + 1)) (t + 1)) := by
    refine Found.Owf10.mul_cancel_le 4 _ _ (Nat.le_add_left 1 3) ?_
    refine Nat.le_trans ?_ hoP
    generalize count (fun W => !(Found.Owf101.pwin (FG (kfG lg) f) n (sgI f (kfG lg) n) R T
      (2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3) (t + 1) W)) (allBits (bl (n + (n + 1)) (t + 1))) = C
    have e : 4 * (C * 2) = C * 8 := by lib_nat
    rw [e]
    exact Nat.mul_le_mul_left C (eight_le j hj)
  have hK1 : bl (n + (n + 1)) (t + 1) = bl (n + n) (t + 1) + (t + 1) := Found.Owf118.bl_succ (n + n) (t + 1)
  have hfit : m1 + 2 * ee + T' + 1 <= bl (n + (n + 1)) (t + 1) := by
    rw [hK1]
    refine Found.Owf117.fit (t + 1) T _ T' m1 m2 ((n + n) * (G * d + j * L)) ((n + n) * (G * d + j * L) + Lr) ee
      (bl (n + n) (t + 1)) (Nat.le_of_eq (by lib_nat)) hT' hm ?_
    cases hcase with
    | inl h => exact Or.inl h
    | inr h =>
      have ⟨Lam, hL, _, hTL⟩ := h
      exact Or.inr (Exists.intro Lam (And.intro hL hTL))
  have hbig := Found.Owf117.hbig_of _ m1 ee T' _ hfit hout
  cases hcase with
  | inl h =>
    have ⟨h0, _⟩ := h
    subst h0
    exact hb0 n hnb a t m1 ee R T _ T' j ht1 hs1 hm1 hsm hR hT' hbig ((Nat.add_zero m1).symm.trans hm) hoP
  | inr h =>
    have ⟨Lam, hL, hLw, _⟩ := h
    have hLam : pow2 m2 * pow2 (2 * ee) <= pow2 Lam := by
      rw [← hL, pow2_add]
      exact Nat.le_refl _
    have hrm := Found.Owf116.rwin_norm (FG (kfG lg) f) n R Lam L G d j hN hR hd hdd
      (by rw [← Nat.add_assoc] at hLw; exact hLw)
    rw [← ht, ← pow2_pow] at hrm
    exact ha0 n hna a t m1 m2 ee R T _ T' Lam j ht1 hs1 hm1 hsm hR hT' hbig hLam hm hoP hrm

end Found.Owf154

#print axioms Found.Owf154.cand_goodU
