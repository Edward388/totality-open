/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 311. found/Owf311 -- a clocked run of a staged program, computed (T332L,
  Liu--Pass backward, 20).

  For a staged program As, a clock polynomial e, computed maps n(z) (in unary) and u(z) with
  |u z| <= pe c (n z), the map z |-> optL (frun As (pe e (n z)) (u z)) is computed: the clocked
  evaluation stage EvalO (Owf186) runs the one-stage form CompN As e (Owf132) on enc u (1^n)
  with a clock above bndN.  The output is the run's output, or [] on a timeout.
    * QN: the clock polynomial; qn_bnd: bndN |As| e n L <= pe (QN |As| e c) n for L <= pe c n;
    * pre_o: the projection of the evaluation stage's output;
    * cf_runS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf310

namespace Found.Owf311

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf4 (resRM)
open Found.Owf125 (frun)
open Found.Owf132 (CompN bndN compN_eq)
open Found.Owf147 (tr_len)
open Found.Owf170 (optL)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_ext)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2)
open Found.Owf306 (IsPre F3 cf_F3 tup3_F3)

def QN (k : Nat) (e c : PE) : PE :=
  .add (.add (.add (.mul (.c 7) c) (.c 3)) (.mul (.c k) (Found.Pnp42.ecP e))) (.mul (.c k) (.add (.mul (.c 8) e) (.c 3)))

theorem qn_bnd (k : Nat) (e c : PE) (n L : Nat) (hL : L <= pe c n) : bndN k e n L <= pe (QN k e c) n := by
  refine Nat.le_trans (Found.Owf167.bndN_mono k e n L (pe c n) hL) (Nat.le_of_eq ?_)
  show _ = 7 * pe c n + 3 + k * pe (Found.Pnp42.ecP e) n + k * (8 * pe e n + 3)
  rw [Found.Pnp42.ecP_pe]
  unfold bndN
  generalize pe c n = C
  generalize Found.Pnp36.ecost e n = E
  generalize pe e n = P
  lib_nat

theorem pre_o (I : List Ins) (Q : PE) (n : Nat) (u : List Bool) :
    pk 2 (F3 I Q (enc (tr n) (enc u (enc [] [])))) = optL (resRM I (pe Q n) (enc u (tr n))) := by
  show fE (sE (sE (F3 I Q (enc (tr n) (enc u (enc [] [])))))) = _
  unfold F3
  repeat (first | rw [fE_enc] | rw [sE_enc])
  rw [tr_len]

set_option maxHeartbeats 0 in
theorem cf_runS (As : List (List Ins)) (e c : PE) (P : List Bool -> Prop)
    (hn hu : List Bool -> List Bool) (cn : CompF P hn) (cu : CompF P hu) (n : List Bool -> Nat)
    (hnz : forall z, P z -> hn z = tr (n z)) (hb : forall z, P z -> (hu z).length <= pe c (n z)) :
    CompF P (fun z => optL (frun As (pe e (n z)) (hu z))) := by
  have cpre : CompF P (fun z => enc (hn z) (enc (hu z) (enc [] []))) :=
    cf_cons2 P _ _ cn (cf_cons2 P _ _ cu (cf_cons2 P _ _ (Found.Owf222.cf_nil P) (Found.Owf222.cf_nil P)))
  have c1 := cf_comp P IsPre _ (F3 (CompN As e) (QN As.length e c)) cpre (cf_F3 (CompN As e) (QN As.length e c))
    (fun z hz => by
      show IsPre (enc (hn z) (enc (hu z) (enc [] [])))
      rw [hnz z hz]
      exact Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))))
  have c2 := cf_comp P (IsTupF 3) _ (pk 2) c1 (cf_proj 2) (fun z _ => tup3_F3 _ _ _)
  refine cf_ext P _ _ c2 (fun z hz => ?_)
  show optL (frun As (pe e (n z)) (hu z)) = pk 2 (F3 (CompN As e) (QN As.length e c) (enc (hn z) (enc (hu z) (enc [] []))))
  rw [hnz z hz, pre_o, compN_eq As e (n z) (hu z) _ (qn_bnd As.length e c (n z) _ (hb z hz))]

end Found.Owf311

#print axioms Found.Owf311.qn_bnd
#print axioms Found.Owf311.pre_o
#print axioms Found.Owf311.cf_runS
