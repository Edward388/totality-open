/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 228. found/Owf228 -- laws from computed maps (T332L, the general generator, P5c 1).

  Every "law" of the counting model has the form: for each distinguisher D there is D2 with
  acc D2 x = acc D (rho x) on the inputs of interest.  In RMN such a D2 is an identity stage,
  a stage list Fs computing x to enc (rho x) (1^n), and CompN of D at the clock of D
  (Owf139.pre_acc).  So any CompF map of that shape with polynomial lengths gives the law
  (law_cf).
    * IdS, id_res: the identity stage;
    * law_cf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf227

namespace Found.Owf228

open Found.Pnp3 (PE pe pe_mono pe_comp)
open Found.Pnp20 (Ins revApp move)
open Found.Pnp21 (Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf125 (frun rev_rev res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf137 (inp_other)
open Found.Owf147 (len_revApp_nil)
open Found.Owf148 (mvR)
open Found.Owf139 (frun_le preB pre_acc)
open Found.Owf155 (RMN)
open Found.Owf219 (CompF)

def IdS : List Ins := (move 13 1).map (shift 0) ++ (move 1 16).map (shift 5)

theorem id_res (z : List Bool) (t : Nat) (ht : (3 * z.length + 1) + (3 * z.length + 1) <= t) :
    resRM IdS t z = some z := by
  have h0 : Sub IdS 0 IdS := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have s1 : Sub IdS 5 ((move 1 16).map (shift 5)) := sub_app_r _ _ _ _ h0
  let x0 := inpR z
  have ⟨y1, hy1⟩ := mvR IdS 0 13 1 (sub_frag _ _ _ s0) rfl z x0 (inpR_13 z) (inp_other z 1 rfl)
  have ⟨y2, hy2⟩ := mvR IdS 5 1 16 (sub_frag _ _ _ s1) rfl (revApp z []) y1 hy1.2.1
    ((hy1.2.2.2 16 rfl rfl).trans (inp_other z 16 rfl))
  have all : Runs IdS _ 0 x0 IdS.length y2 := runs_seq IdS _ _ _ _ _ x0 y1 y2 hy1.1 hy2.1
  rw [res_of_runs IdS _ t _ y2 all ?_, hy2.2.1, rev_rev]
  rw [len_revApp_nil]
  exact ht

theorem law_cf (P : Nat -> List Bool -> Prop) (Q : List Bool -> Prop) (h rho : List Bool -> List Bool)
    (hc : CompF Q h) (c : PE)
    (hP : forall n x, P n x -> Q x /\ h x = enc (rho x) (tr n) /\ x.length <= pe c n /\ (rho x).length <= pe c n)
    (D : RMN.Prog) (b : PE) :
    Exists fun D2 : RMN.Prog => Exists fun b2 : PE =>
      forall n x, P n x -> Found.Owf3.acc RMN D2 (pe b2 n) x = Found.Owf3.acc RMN D (pe b n) (rho x) := by
  have ⟨Fs, cf, hF⟩ := hc
  let r : PE := .add (.add (.mul (.c 6) c) (.c 2)) (Found.Pnp3.comp cf c)
  refine Exists.intro (IdS, Fs ++ [Found.Owf132.CompN (D.1 :: D.2) b])
    (Exists.intro (preB r c b (D.1 :: D.2).length) ?_)
  intro n x hx
  have hR : forall n' x', (n' = n /\ x' = x) -> frun (IdS :: Fs) (pe r n') x' = some (enc (rho x') (tr n')) := by
    intro n' x' e
    have e1 := e.1
    have e2 := e.2
    rw [e1, e2]
    have hq := hP n x hx
    have hT1 : (3 * x.length + 1) + (3 * x.length + 1) <= pe r n := by
      show _ <= 6 * pe c n + 2 + pe (Found.Pnp3.comp cf c) n
      refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      have a := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hq.2.2.1) 2
      refine Nat.le_trans (Nat.le_of_eq ?_) a
      generalize x.length = L
      lib_nat
    show Found.Owf124.pick (resRM IdS (pe r n) x) (frun Fs (pe r n)) none = _
    rw [id_res x (pe r n) hT1]
    show frun Fs (pe r n) x = _
    have hfx := hF x (h x) (And.intro hq.1 rfl)
    rw [<- hq.2.1]
    refine frun_le Fs _ _ x (h x) hfx ?_
    show pe cf x.length <= 6 * pe c n + 2 + pe (Found.Pnp3.comp cf c) n
    rw [pe_comp]
    exact Nat.le_trans (pe_mono _ _ hq.2.2.1 cf) (Nat.le_add_left _ _)
  have hl : forall n' x', (n' = n /\ x' = x) -> (rho x').length <= pe c n' := by
    intro n' x' e
    rw [e.1, e.2]
    exact (hP n x hx).2.2.2
  exact pre_acc (IdS :: Fs) r c rho (fun n' x' => n' = n /\ x' = x) hR hl (D.1 :: D.2) b n x (And.intro rfl rfl)

end Found.Owf228

#print axioms Found.Owf228.id_res
#print axioms Found.Owf228.law_cf
