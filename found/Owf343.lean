/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 343. found/Owf343 -- the description threshold with polynomial advice (T332, the
  corrected average-case hypothesis).

  In Owf317.KtAvgHard the program D runs with budget pe b |z| on z = <x, 1^m, adv>, and the
  advice may be arbitrarily long.  Then a program that looks the answers up in a table given as
  advice (all strings with a description of length <= N, at most 2^(N+1) of them) is always
  right, so KtAvgHard holds for no decoder.  KtAvgHardB gives D only the first pe b m + 1 bits
  of the advice, as in the usual model with polynomial advice; the table no longer fits.
  The backward direction carries over: the inverter A reads at most pe eA m + 1 bits of its
  advice (Owf141.frun_local, Owf166.pfx_eq), so cutting the advice changes none of its answers,
  and the count of Owf317 runs on the cut advice.
    * tk_tk, enc_cut: cutting twice, and the prefix of <v, cut advice>;
    * invW_cut, invA_congr, bad_congr: the inverter's answers on cut advice;
    * KtAvgHardB, lp_backwardB: KtAvgHardB I Q q -> the Liu--Pass candidate is weakly one-way.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf342

namespace Found.Owf343

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Owf1 (count)
open Found.Owf18 (WeakOWa count_mono_len)
open Found.Owf155 (RMN)
open Found.Owf212 (encN)
open Found.Owf292 (bad succI)
open Found.Owf296 (invA)
open Found.Owf298 (fAll invW)
open Found.Owf300 (spl spl_inv)
open Found.Owf301 (Rdec)
open Found.Owf313 (zIn invP m_le)
open Found.Owf314 (IsZ decF cf_decF)
open Found.Owf316 (wrongL count_wrong)
open Found.Owf317 (errK err_wrong)

theorem tk_tk : forall (K K' : Nat) (l : List Bool), K <= K' ->
    Found.Owf141.tk K (Found.Owf141.tk K' l) = Found.Owf141.tk K l
  | 0, 0, [], _ => rfl
  | 0, _ + 1, [], _ => rfl
  | 0, 0, _ :: _, _ => rfl
  | 0, _ + 1, _ :: _, _ => rfl
  | _ + 1, 0, [], _ => rfl
  | _ + 1, _ + 1, [], _ => rfl
  | _ + 1, 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | K + 1, K' + 1, b :: l, h => congrArg (List.cons b) (tk_tk K K' l (Nat.le_of_succ_le_succ h))

theorem enc_cut (K K' : Nat) (v adv : List Bool) (h : K <= K') :
    Found.Owf37.tk K (enc v (Found.Owf141.tk K' adv)) = Found.Owf37.tk K (enc v adv) := by
  rw [<- Found.Owf166.pfx_eq K (Found.Owf141.tk K' adv) v, tk_tk K K' adv h, Found.Owf166.pfx_eq K adv v]

theorem invW_cut (A : RMN.Prog) (eA : PE) (adv : List Bool) (m K : Nat) (hK : pe eA m + 1 <= K)
    (y : List Bool) : invW RMN A eA (Found.Owf141.tk K adv) m y = invW RMN A eA adv m y := by
  show Found.Owf125.frun (A.1 :: A.2) (pe eA m) (enc (enc (tr m) y) (Found.Owf141.tk K adv)) =
    Found.Owf125.frun (A.1 :: A.2) (pe eA m) (enc (enc (tr m) y) adv)
  exact Found.Owf141.frun_local A.1 A.2 (pe eA m) _ _
    ((Found.Owf158.tk_eq _ _).trans ((enc_cut (pe eA m + 1) K (enc (tr m) y) adv hK).trans
      (Found.Owf158.tk_eq _ _).symm))

theorem invA_congr (B : Nat) (F F' : List Bool -> Option (List Bool)) (hF : forall y, F y = F' y)
    (l : Nat) (x : List Bool) : invA B F l x = invA B F' l x := by
  unfold invA
  cases Found.Owf296.firstV l (allBits B) with
  | none => rfl
  | some q =>
    show (match F (enc q (true :: x)) with
      | none => none
      | some w' => some (Found.Owf37.tk l (Found.Owf37.dp B w'))) =
      (match F' (enc q (true :: x)) with
      | none => none
      | some w' => some (Found.Owf37.tk l (Found.Owf37.dp B w')))
    rw [hF (enc q (true :: x))]

theorem bad_congr (R : List Bool -> Option (List Bool)) (N : Nat) (inv inv' : Nat -> List Bool -> Option (List Bool))
    (h : forall l y, inv l y = inv' l y) (x : List Bool) : bad R N inv x = bad R N inv' x := by
  unfold bad
  cases Found.Owf292.kmin R x 0 (N + 1) with
  | none => rfl
  | some p =>
    show (!(succI R inv p.1 x)) = !(succI R inv' p.1 x)
    unfold succI
    rw [h p.1 x]

/-- Average-case hardness with advice cut to pe b m + 1 bits. -/
def KtAvgHardB (I : List Ins) (Q q : PE) : Prop :=
  forall (D : RMN.Prog) (b : PE), Exists fun n0 => forall m, n0 <= m -> forall adv : List Bool,
    Exists fun n => pow2 m + 1 <= count (errK I Q D b m (Found.Owf141.tk (pe b m + 1) adv)) (allBits n) * (pe q m + 1)

theorem lp_backwardB (I : List Ins) (Q q : PE) (hK : KtAvgHardB I Q q) :
    WeakOWa RMN encN (fAll (Rdec I Q) (fun m => (spl m).1) (fun m => (spl m).2)) q := by
  refine Found.Owf299.lp_weak RMN (Rdec I Q) (fun m => (spl m).1) (fun m => (spl m).2) q 0
    (fun m _ => spl_inv m) ?_
  intro A eA
  have ⟨D, b0, hD0⟩ := Found.Owf310.comp_runP IsZ (decF (A.1 :: A.2) eA I Q) (cf_decF (A.1 :: A.2) eA I Q)
  let b : PE := .add b0 eA
  have hD : forall z, IsZ z -> RMN.run D (pe b z.length) z = some (decF (A.1 :: A.2) eA I Q z) :=
    fun z hz => RMN.fuel_mono D _ _ _ _ (hD0 z hz) (Nat.le_add_right _ _)
  have ⟨n0, h0⟩ := hK D b
  refine Exists.intro n0 (fun m hm adv => ?_)
  let adv' := Found.Owf141.tk (pe b m + 1) adv
  have ⟨n, hn⟩ := h0 m hm adv
  refine Exists.intro n (Nat.le_trans hn (Nat.mul_le_mul_right _ ?_))
  have hcut : pe eA m + 1 <= pe b m + 1 := Nat.succ_le_succ (Nat.le_add_left _ _)
  have hc : count (bad (Rdec I Q m) (spl m).2 (invA (spl m).1 (invW RMN A eA adv' m))) (allBits n) =
      count (bad (Rdec I Q m) (spl m).2 (invA (spl m).1 (invW RMN A eA adv m))) (allBits n) :=
    Found.Owf3.count_ext _ _ (fun x => bad_congr _ _ _ _ (fun l y => invA_congr _ _ _
      (fun y' => invW_cut A eA adv m (pe b m + 1) hcut y') l y) x) _
  refine Nat.le_trans ?_ (Nat.le_of_eq hc)
  refine Nat.le_trans (count_mono_len n (errK I Q D b m adv')
    (wrongL (Rdec I Q m) (invP (A.1 :: A.2) eA (spl m).1 (zIn (tr n) m adv').length m adv') (spl m).2)
    (fun x hx he => err_wrong I Q A eA D b hD m n adv' x hx he)) ?_
  refine Nat.le_trans (count_wrong (Rdec I Q m)
    (invP (A.1 :: A.2) eA (spl m).1 (zIn (tr n) m adv').length m adv') (spl m).2 (allBits n)) ?_
  exact Found.Owf315.count_bad (Rdec I Q m) A eA (spl m).1 (zIn (tr n) m adv').length m adv'
    (m_le (tr n) m adv') (spl m).2 (spl_inv m).2 (allBits n)

end Found.Owf343

#print axioms Found.Owf343.tk_tk
#print axioms Found.Owf343.enc_cut
#print axioms Found.Owf343.invW_cut
#print axioms Found.Owf343.invA_congr
#print axioms Found.Owf343.bad_congr
#print axioms Found.Owf343.lp_backwardB
