/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 317. found/Owf317 -- average-case hardness of the shortest description length makes
  the Liu--Pass candidate weakly one-way (T332L, Liu--Pass backward, 26).

  The decoder is the clocked staged program I at fuel pe Q m on enc d (1^m) (Owf301.Rdec); the
  candidate fAll (Owf298) reads the split m = B + N of Owf300.spl.
    * errK D b m adv x: the program D at fuel pe b |z| on z = enc x (enc (1^m) adv) does not
      print 1^(kOf x), the shortest description length of x (capped at N + 1);
    * KtAvgHard I Q q: every program D with budget b errs, at every large m and every advice,
      on more than 2^m / (q m + 1) strings of some length n;
    * zlen: |z| depends only on |x|;
    * err_wrong: an error of the program that computes the decider (Owf314.decF, Owf310.comp_runP)
      is a wrong answer of decL for the inverter invP (Owf316.wrongL);
    * lp_backward: KtAvgHard I Q q -> fAll is weakly one-way with bound q (Owf18.WeakOWa), by
      Owf299.lp_weak with the chain #err <= #wrong (Owf316) <= #bad for invP <= #bad for invA
      (Owf315).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf316

namespace Found.Owf317

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Owf1 (count beqL)
open Found.Owf2 (beqL_refl)
open Found.Owf18 (WeakOWa count_mono_len)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf212 (encN)
open Found.Owf292 (kOf)
open Found.Owf293 (decL)
open Found.Owf298 (fAll)
open Found.Owf300 (spl spl_inv)
open Found.Owf301 (Rdec)
open Found.Owf313 (zIn invP m_le)
open Found.Owf314 (IsZ decF cf_decF decF_val)
open Found.Owf316 (wrongL count_wrong)

def errK (I : List Ins) (Q : PE) (D : RMN.Prog) (b : PE) (m : Nat) (adv x : List Bool) : Bool :=
  match RMN.run D (pe b (zIn x m adv).length) (zIn x m adv) with
  | none => true
  | some y => !(beqL y (tr (kOf (Rdec I Q m) (spl m).2 x)))

def KtAvgHard (I : List Ins) (Q q : PE) : Prop :=
  forall (D : RMN.Prog) (b : PE), Exists fun n0 => forall m, n0 <= m -> forall adv : List Bool,
    Exists fun n => pow2 m + 1 <= count (errK I Q D b m adv) (allBits n) * (pe q m + 1)

theorem zlen (x : List Bool) (n m : Nat) (adv : List Bool) (hx : x.length = n) :
    (zIn x m adv).length = (zIn (tr n) m adv).length := by
  unfold zIn
  rw [enc_len, enc_len (tr n), hx, tr_len]

theorem err_wrong (I : List Ins) (Q : PE) (A : RMN.Prog) (eA : PE) (D : RMN.Prog) (b : PE)
    (hD : forall z, IsZ z -> RMN.run D (pe b z.length) z = some (decF (A.1 :: A.2) eA I Q z))
    (m n : Nat) (adv x : List Bool) (hx : x.length = n) (h : errK I Q D b m adv x = true) :
    wrongL (Rdec I Q m) (invP (A.1 :: A.2) eA (spl m).1 (zIn (tr n) m adv).length m adv) (spl m).2 x = true := by
  have hz : IsZ (zIn x m adv) := Exists.intro x (Exists.intro m (Exists.intro adv rfl))
  have hr := hD (zIn x m adv) hz
  have hv := decF_val (A.1 :: A.2) eA I Q x m adv
  rw [zlen x n m adv hx] at hv
  have e : errK I Q D b m adv x =
      !(beqL (tr (decL (Rdec I Q m) (invP (A.1 :: A.2) eA (spl m).1 (zIn (tr n) m adv).length m adv)
        ((spl m).2 + 1) x 0 ((spl m).2 + 1))) (tr (kOf (Rdec I Q m) (spl m).2 x))) := by
    show (match RMN.run D (pe b (zIn x m adv).length) (zIn x m adv) with
      | none => true
      | some y => !(beqL y (tr (kOf (Rdec I Q m) (spl m).2 x)))) = _
    rw [hr, hv]
  have ew : wrongL (Rdec I Q m) (invP (A.1 :: A.2) eA (spl m).1 (zIn (tr n) m adv).length m adv) (spl m).2 x =
      !(Nat.beq (decL (Rdec I Q m) (invP (A.1 :: A.2) eA (spl m).1 (zIn (tr n) m adv).length m adv)
        ((spl m).2 + 1) x 0 ((spl m).2 + 1)) (kOf (Rdec I Q m) (spl m).2 x)) := rfl
  rw [ew]
  cases hb : Nat.beq (decL (Rdec I Q m) (invP (A.1 :: A.2) eA (spl m).1 (zIn (tr n) m adv).length m adv)
      ((spl m).2 + 1) x 0 ((spl m).2 + 1)) (kOf (Rdec I Q m) (spl m).2 x) with
  | false => rfl
  | true =>
    have eq := Found.Pnp2.beq_eq _ _ hb
    rw [e, eq, beqL_refl] at h
    exact Bool.noConfusion (h : false = true)

theorem lp_backward (I : List Ins) (Q q : PE) (hK : KtAvgHard I Q q) :
    WeakOWa RMN encN (fAll (Rdec I Q) (fun m => (spl m).1) (fun m => (spl m).2)) q := by
  refine Found.Owf299.lp_weak RMN (Rdec I Q) (fun m => (spl m).1) (fun m => (spl m).2) q 0
    (fun m _ => spl_inv m) ?_
  intro A eA
  have ⟨D, b, hD⟩ := Found.Owf310.comp_runP IsZ (decF (A.1 :: A.2) eA I Q) (cf_decF (A.1 :: A.2) eA I Q)
  have ⟨n0, h0⟩ := hK D b
  refine Exists.intro n0 (fun m hm adv => ?_)
  have ⟨n, hn⟩ := h0 m hm adv
  refine Exists.intro n (Nat.le_trans hn (Nat.mul_le_mul_right _ ?_))
  refine Nat.le_trans (count_mono_len n (errK I Q D b m adv)
    (wrongL (Rdec I Q m) (invP (A.1 :: A.2) eA (spl m).1 (zIn (tr n) m adv).length m adv) (spl m).2)
    (fun x hx he => err_wrong I Q A eA D b hD m n adv x hx he)) ?_
  refine Nat.le_trans (count_wrong (Rdec I Q m)
    (invP (A.1 :: A.2) eA (spl m).1 (zIn (tr n) m adv).length m adv) (spl m).2 (allBits n)) ?_
  exact Found.Owf315.count_bad (Rdec I Q m) A eA (spl m).1 (zIn (tr n) m adv).length m adv
    (m_le (tr n) m adv) (spl m).2 (spl_inv m).2 (allBits n)

end Found.Owf317

#print axioms Found.Owf317.zlen
#print axioms Found.Owf317.err_wrong
#print axioms Found.Owf317.lp_backward
