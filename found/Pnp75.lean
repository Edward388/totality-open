/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 75. found/Pnp75 -- what the verifier V_f decides, and that it is in P on the
  register machine (toward search-to-decision on the register machine, open lemma O5rm).

  On a well-formed input enc (enc z (enc p (tr k))) s (tr k: k ones, Pnp23), vF f (Pnp74)
  accepts exactly when |s| <= k and f (p ++ s) = z. Proved:
    * revApp_rr, revApp_nil2: reversing twice;
    * vF_yes: if |s| <= k then vF f (enc (enc z (enc p (tr k))) s) = beqL z (f (p ++ s));
    * vF_no: if k < |s| then it is false;
    * v_inP: for every F computing f in polynomial time, vF f is in P_RM (Owf4.InPrm),
      with Inside from Pnp72.runs_first.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp74

namespace Found.Pnp75

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len app_nil'')
open Found.Pnp72 (unG unG_enc runs_first)
open Found.Pnp73 (lc lc_le lc_gt)
open Found.Pnp74 (vP vF vE v_run selB revApp_len)
open Found.Owf1 (beqL)
open Found.Owf4 (CompRM DecRM InPrm)

theorem revApp_rr : forall (l m n : List Bool), revApp (revApp l m) n = revApp m (l ++ n)
  | [], _, _ => rfl
  | b :: l, m, n => revApp_rr l (b :: m) n

theorem revApp_nil2 (l : List Bool) : revApp (revApp l []) [] = l := by
  rw [revApp_rr]
  exact app_nil'' l

theorem unG1 (x w : List Bool) : (unG (enc x w) []).1 = revApp x [] := by rw [unG_enc]
theorem unG2 (x w : List Bool) : (unG (enc x w) []).2 = w := by rw [unG_enc]

theorem lenT (s : List Bool) (k : Nat) :
    (revApp s []).length <= (tr k).length <-> s.length <= k := by
  rw [revApp_len, tr_len]
  exact Iff.intro (fun h => h) (fun h => h)

theorem vF_yes (f : List Bool -> List Bool) (z p s : List Bool) (k : Nat) (h : s.length <= k) :
    vF f (enc (enc z (enc p (tr k))) s) = beqL z (f (p ++ s)) := by
  have hl : (revApp s []).length <= (tr k).length := (lenT s k).2 h
  have c := lc_le (revApp s []) (tr k) [] hl
  unfold vF
  rw [unG1, unG2, revApp_nil2, unG1, unG2, unG1, unG2, c.1, c.2, revApp_nil2, revApp_nil2, revApp_rr]
  rfl

theorem vF_no (f : List Bool -> List Bool) (z p s : List Bool) (k : Nat) (h : k < s.length) :
    vF f (enc (enc z (enc p (tr k))) s) = false := by
  have hl : (tr k).length < (revApp s []).length := by
    rw [revApp_len, tr_len]; exact h
  have c := lc_gt (revApp s []) (tr k) [] hl
  unfold vF
  rw [unG1, unG2, revApp_nil2, unG1, unG2, unG1, unG2, c]
  rfl

theorem v_inP (F : List Ins) (eF : PE) (f : List Bool -> List Bool) (hF : CompRM F eF f) : InPrm (vF f) := by
  refine Exists.intro (vP F) (Exists.intro (vE eF) (fun a => ?_))
  cases v_run F eF f hF a with
  | intro N hN =>
    cases hN with
    | intro y hy =>
      cases runs_first (vP F) N (Found.Pnp59.inpR a) y hy.2.1 with
      | intro N' h' =>
        exact Exists.intro N' (Exists.intro y (And.intro (Nat.le_trans h'.1 hy.1)
          (And.intro h'.2.1 (And.intro h'.2.2 hy.2.2))))

end Found.Pnp75

#print axioms Found.Pnp75.revApp_rr
#print axioms Found.Pnp75.revApp_nil2
#print axioms Found.Pnp75.unG1
#print axioms Found.Pnp75.unG2
#print axioms Found.Pnp75.lenT
#print axioms Found.Pnp75.vF_yes
#print axioms Found.Pnp75.vF_no
#print axioms Found.Pnp75.v_inP
