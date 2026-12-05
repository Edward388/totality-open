/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 298. found/Owf298 -- the Liu--Pass candidate on all input lengths and an inverter
  for it (T332L, Liu--Pass backward, 7).

  fAll w = enc (1^|w|) (fLP (Rf |w|) (BF |w|) (NF |w|) w), with a clocked decoder Rf m for each length: the parameters are read off the
  input length, and the output carries the length so that an inverse has the same length.
    * tr_inj: 1^a = 1^b gives a = b;
    * succ_all_lp: a success of an RMN-style inverter A (fuel pe eA m, advice adv) on fAll at a
      string of length m is a success of invW y = A (enc adv-free form) on fLP with the
      parameters of m;
    * lp_step: if at length m = BF m + NF m (with NF m + 1 <= 2^(BF m)) the inverter succeeds on
      more than a q/(q+1) fraction (2^m q + 1 <= S (q + 1)), the strings of every length n on
      which the derived decider can be wrong satisfy #bad (q + 1) <= 2^m.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf297

namespace Found.Owf298

open Found.Pnp3 (OM PE pe)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf1 (count beqL invOut)
open Found.Owf2 (beqL_eq beqL_refl)
open Found.Owf3 (add_cancel_le add_mul')
open Found.Owf212 (encN)
open Found.Owf219 (fE sE fE_enc sE_enc)
open Found.Owf292 (bad)
open Found.Owf296 (fLP invA failW)
open Found.Owf297 (lp_bad)

theorem tr_inj (a b : Nat) (h : tr a = tr b) : a = b := by
  have e := congrArg List.length h
  rw [Found.Owf147.tr_len, Found.Owf147.tr_len] at e
  exact e

section
variable (M : OM) (Rf : Nat -> List Bool -> Option (List Bool)) (BF NF : Nat -> Nat)

def fAll (w : List Bool) : List Bool :=
  enc (tr w.length) (fLP (Rf w.length) (BF w.length) (NF w.length) w)

def invW (A : M.Prog) (eA : PE) (adv : List Bool) (m : Nat) (y : List Bool) : Option (List Bool) :=
  M.run A (pe eA m) (encN adv (enc (tr m) y))

theorem succ_all_lp (A : M.Prog) (eA : PE) (adv : List Bool) (m : Nat) (w : List Bool) (hw : w.length = m)
    (h : invOut (fAll Rf BF NF) w (M.run A (pe eA m) (encN adv (fAll Rf BF NF w))) = true) :
    invOut (fLP (Rf m) (BF m) (NF m)) w
      (invW M A eA adv m (fLP (Rf m) (BF m) (NF m) w)) = true := by
  have ew : fAll Rf BF NF w = enc (tr m) (fLP (Rf m) (BF m) (NF m) w) := by
    unfold fAll
    rw [hw]
  have er : invW M A eA adv m (fLP (Rf m) (BF m) (NF m) w) =
      M.run A (pe eA m) (encN adv (fAll Rf BF NF w)) := by
    unfold invW
    rw [ew]
  rw [er]
  cases hr : M.run A (pe eA m) (encN adv (fAll Rf BF NF w)) with
  | none =>
    rw [hr] at h
    exact Bool.noConfusion (h : false = true)
  | some y =>
    rw [hr] at h
    have h' : beqL (fAll Rf BF NF y) (fAll Rf BF NF w) = true := h
    have he := beqL_eq _ _ h'
    rw [ew] at he
    have hl : y.length = m := by
      have a := congrArg fE he
      unfold fAll at a
      rw [fE_enc, fE_enc] at a
      exact tr_inj _ _ a
    have hs : fLP (Rf m) (BF m) (NF m) y = fLP (Rf m) (BF m) (NF m) w := by
      have a := congrArg sE he
      unfold fAll at a
      rw [sE_enc, sE_enc, hl] at a
      exact a
    show beqL (fLP (Rf m) (BF m) (NF m) y) (fLP (Rf m) (BF m) (NF m) w) = true
    rw [hs]
    exact beqL_refl _

theorem arith (F S S' X P Q : Nat) (hsum : F * Q + S * Q = X + P) (hS : X + 1 <= S') (hS' : S' <= S * Q) :
    F * Q <= P := by
  have a : X + (F * Q + 1) <= X + P := by
    rw [<- hsum]
    have b : X + (F * Q + 1) = F * Q + (X + 1) := by
      generalize F * Q = Y
      lib_nat
    rw [b]
    exact Nat.add_le_add_left (Nat.le_trans hS hS') _
  exact Nat.le_of_succ_le (add_cancel_le _ _ _ a)

theorem lp_step (A : M.Prog) (eA q : PE) (adv : List Bool) (m n : Nat)
    (hm : BF m + NF m = m) (hB : NF m + 1 <= pow2 (BF m))
    (hinv : pow2 m * pe q m + 1 <=
      count (fun w => invOut (fAll Rf BF NF) w (M.run A (pe eA m) (encN adv (fAll Rf BF NF w))))
        (allBits m) * (pe q m + 1)) :
    count (bad (Rf m) (NF m) (invA (BF m) (invW M A eA adv m))) (allBits n) * (pe q m + 1) <= pow2 m := by
  let g := fun w => invOut (fLP (Rf m) (BF m) (NF m)) w
    (invW M A eA adv m (fLP (Rf m) (BF m) (NF m) w))
  have hmono := Found.Owf18.count_mono_len m _ g (fun w hw hs => succ_all_lp M Rf BF NF A eA adv m w hw hs)
  have hsum0 := Found.Owf16.count_not g (allBits m)
  rw [Found.Owf8.len_allBits] at hsum0
  have hsum : count (failW (Rf m) (BF m) (NF m) (invW M A eA adv m)) (allBits m) * (pe q m + 1) +
      count g (allBits m) * (pe q m + 1) = pow2 m * pe q m + pow2 m := by
    rw [<- add_mul']
    exact congrArg (fun z => z * (pe q m + 1)) hsum0
  have hF := arith _ _ _ _ _ _ hsum hinv (Nat.mul_le_mul_right _ hmono)
  have hw : count (failW (Rf m) (BF m) (NF m) (invW M A eA adv m)) (allBits (BF m + NF m)) * (pe q m + 1) <=
      pow2 (BF m + NF m) := by
    rw [hm]
    exact hF
  have r := lp_bad (Rf m) (BF m) (NF m) (invW M A eA adv m) n (pe q m + 1) hB hw
  rw [hm] at r
  exact r

end

end Found.Owf298

#print axioms Found.Owf298.tr_inj
#print axioms Found.Owf298.succ_all_lp
#print axioms Found.Owf298.arith
#print axioms Found.Owf298.lp_step
