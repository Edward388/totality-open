/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 330. found/Owf330 -- from the direct product to every input length (T332L, weak to
  strong, 13).

  Yao's amplification (Owf328.yaoN) bounds the success on the direct product Fimg n f m of
  inputs of length Ld n = n m (m = mlen q n), with a budget polynomial in n.  The function FP
  defined on every length N takes n = nOf Ld N (Owf48), applies the direct product to the first
  Ld n bits, copies the remaining bits and writes 1^N in front.  If every inverter A for FP with
  budget pe eA N gives, for each copied suffix w, a direct-product inverter B whose success
  covers A's on u ++ w, with a budget pe e n >= pe eA N (DPLaw), then StrongDP gives StrongOWa
  for FP: the count over x = u ++ w splits over the suffixes (Owf267.split_count) and each part
  is bounded by StrongDP.
    * Ld, FP, DPLaw;
    * ld_ge: n <= Ld n; big_n: large N give large nOf Ld N;
    * strong_fp: StrongDP f, DPLaw f -> StrongOWa (FP f).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf329

namespace Found.Owf330

open Found.Pnp3 (OM PE pe)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf1 (count invOut)
open Found.Owf13 (Fimg)
open Found.Owf18 (mlen succS StrongDP count_mono_len)
open Found.Owf27 (StrongOWa)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf nOf_le nOf_ge)

def Ld (q : PE) (n : Nat) : Nat := n * mlen q n

def FP (q : PE) (f : List Bool -> List Bool) (x : List Bool) : List Bool :=
  enc (tr x.length) (Fimg (nOf (Ld q) x.length) f (mlen q (nOf (Ld q) x.length))
    (tk (Ld q (nOf (Ld q) x.length)) x) ++ dp (Ld q (nOf (Ld q) x.length)) x)

def DPLaw (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (q : PE) : Prop :=
  forall (A : M.Prog) (eA : PE), Exists fun B : M.Prog => Exists fun e : PE =>
    (forall n r, nOf (Ld q) (Ld q n + r) = n -> pe eA (Ld q n + r) <= pe e n) /\
    forall (n : Nat) (advA w : List Bool), nOf (Ld q) (Ld q n + w.length) = n ->
      Exists fun advB : List Bool => forall u : List Bool, u.length = Ld q n ->
        invOut (FP q f) (u ++ w) (M.run A (pe eA (Ld q n + w.length)) (encA advA (FP q f (u ++ w)))) = true ->
        succS M encA f B e n (mlen q n) advB u = true

theorem ld_zero (q : PE) : Ld q 0 = 0 := Nat.zero_mul _

theorem ld_ge (q : PE) : forall n, n <= Ld q n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show n + 1 <= (n + 1) * ((pe q (n + 1) + 1) * (n + 1))
    have h : 1 <= (pe q (n + 1) + 1) * (n + 1) :=
      Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _))
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one (n + 1)).symm) (Nat.mul_le_mul_left (n + 1) h)

theorem big_n (q : PE) (n0 N : Nat) (h : Ld q n0 + n0 <= N) : n0 <= nOf (Ld q) N :=
  nOf_ge (Ld q) N n0 (Nat.le_trans (Nat.le_add_right _ _) h) (Nat.le_trans (Nat.le_add_left _ _) h)

theorem strong_fp (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (q : PE)
    (hs : StrongDP M encA f q) (hlaw : DPLaw M encA f q) : StrongOWa M encA (FP q f) := by
  intro A eA
  have ⟨B, e, he, hB⟩ := hlaw A eA
  have ⟨n0, hn0⟩ := hs B e
  refine Exists.intro (Ld q n0 + n0) (fun N hN adv => ?_)
  let n := nOf (Ld q) N
  have hL : Ld q n <= N := nOf_le (Ld q) N (Nat.le_trans (Nat.le_of_eq (ld_zero q)) (Nat.zero_le N))
  have ⟨r, hr⟩ := Found.Owf10.exists_add _ _ hL
  have hnr : nOf (Ld q) (Ld q n + r) = n := (congrArg (nOf (Ld q)) hr).trans rfl
  have hn : n0 <= n := big_n q n0 N hN
  rw [<- hr]
  let P : List Bool -> Bool := fun x => invOut (FP q f) x (M.run A (pe eA (Ld q n + r)) (encA adv (FP q f x)))
  let Q : List Bool -> List Bool -> Bool := fun w u => P (u ++ w)
  have hsplit := Found.Owf267.split_count (Ld q n) r P Q (fun _ _ _ _ => rfl)
  show count P (allBits (Ld q n + r)) * (pe eA (Ld q n + r) + 2) <= pow2 (Ld q n + r)
  rw [hsplit]
  have hpart : forall w, InL w (allBits r) ->
      count (Q w) (allBits (Ld q n)) * (pe e n + 2) <= pow2 (Ld q n) := fun w hw => by
    have hwl : w.length = r := allBits_len r w hw
    have hnw : nOf (Ld q) (Ld q n + w.length) = n := by rw [hwl]; exact hnr
    have ⟨advB, hadv⟩ := hB n adv w hnw
    have hc : count (Q w) (allBits (Ld q n)) <= count (succS M encA f B e n (mlen q n) advB) (allBits (Ld q n)) :=
      count_mono_len (Ld q n) _ _ (fun u hu hq => by
        have hq' : invOut (FP q f) (u ++ w) (M.run A (pe eA (Ld q n + w.length))
            (encA adv (FP q f (u ++ w)))) = true := by
          rw [hwl]
          exact hq
        exact hadv u hu hq')
    exact Nat.le_trans (Nat.mul_le_mul_right _ hc) (hn0 n hn advB)
  have hsum := Found.Owf80.sumL_le_mul (fun w => count (Q w) (allBits (Ld q n))) (pe e n + 2) (pow2 (Ld q n))
    (allBits r) hpart
  rw [Found.Owf8.len_allBits] at hsum
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (he n r hnr) 2)) ?_
  refine Nat.le_trans hsum (Nat.le_of_eq ?_)
  rw [Found.Owf5.pow2_add]
  exact Nat.mul_comm _ _

end Found.Owf330

#print axioms Found.Owf330.ld_zero
#print axioms Found.Owf330.ld_ge
#print axioms Found.Owf330.big_n
#print axioms Found.Owf330.strong_fp
