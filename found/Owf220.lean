/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 220. found/Owf220 -- a stage computing a polynomial in unary (T332L, the general
  generator, P5b 6).

  PolyS Q sends 1^n to 1^(pe Q n): the input is moved onto register 2, Pnp36.comp writes
  1^(pe Q n) on register 3 and that is moved to the output.
    * poly_res: the result within (3 n + 1) + ecost Q n + (3 pe Q n + 1) steps;
    * cf_poly: CompF on unary inputs.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf219

namespace Found.Owf220

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp56 (beq_gt)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf125 (res_of_runs app_nil')
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf137 (inp_other revApp_tr)
open Found.Owf147 (tr_len)
open Found.Owf148 (mvR)
open Found.Owf187 (compR_stage)
open Found.Owf188 (compR_mono)
open Found.Owf219 (CompF)

def PolyS (Q : PE) : List Ins :=
  (move 13 2).map (shift 0) ++ ((Found.Pnp36.comp 6 2 Q 3 20).map (shift 5) ++
    (move 3 16).map (shift (5 + (Found.Pnp36.comp 6 2 Q 3 20).length)))

theorem poly_len (Q : PE) : (PolyS Q).length = 5 + (Found.Pnp36.comp 6 2 Q 3 20).length + 5 := by
  show (List.map (shift 0) (move 13 2) ++ (List.map (shift 5) (Found.Pnp36.comp 6 2 Q 3 20) ++
    List.map (shift (5 + (Found.Pnp36.comp 6 2 Q 3 20).length)) (move 3 16))).length = _
  rw [Found.Owf215.lenI_app, Found.Owf215.lenI_app, Found.Owf130.map_len, Found.Owf130.map_len,
    Found.Owf130.map_len]
  show 5 + ((Found.Pnp36.comp 6 2 Q 3 20).length + 5) = _
  rw [Nat.add_assoc]

theorem poly_res (Q : PE) (n t : Nat) (ht : (3 * n + 1) + Found.Pnp36.ecost Q n + (3 * pe Q n + 1) <= t) :
    resRM (PolyS Q) t (tr n) = some (tr (pe Q n)) := by
  let prog := PolyS Q
  have h0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 : Sub prog 5 ((Found.Pnp36.comp 6 2 Q 3 20).map (shift 5)) := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  rw [Found.Owf130.map_len (shift 5) (Found.Pnp36.comp 6 2 Q 3 20)] at r1
  have s2 : Sub prog (5 + (Found.Pnp36.comp 6 2 Q 3 20).length)
    ((move 3 16).map (shift (5 + (Found.Pnp36.comp 6 2 Q 3 20).length))) := r1
  let x0 := inpR (tr n)
  have ⟨M1, hM1⟩ := mvR prog 0 13 2 (sub_frag _ _ _ s0) rfl (tr n) x0 (inpR_13 _) (inp_other _ 2 rfl)
  have zM : forall i, Nat.beq i 2 = false -> M1 i = [] := by
    intro i a
    cases e : Nat.beq i 13 with
    | true => rw [Found.Pnp2.beq_eq i 13 e]; exact hM1.2.2.1
    | false => exact (hM1.2.2.2 i e a).trans (inp_other _ i e)
  have m2 : M1 2 = tr n := hM1.2.1.trans (revApp_tr n)
  have hpre : Found.Pnp36.Pre 6 2 n 20 M1 :=
    And.intro (zM 6 rfl) (And.intro m2 (fun i hi => zM i (beq_gt i 2 (Nat.lt_of_lt_of_le (Nat.le_add_left 3 17) hi))))
  have c3 := Found.Pnp36.comp_run 6 2 prog n rfl Q 3 20 5 M1 (sub_frag _ _ _ s1) hpre
    (Nat.le_add_right 4 16) (Nat.le_add_right 7 13) (Nat.le_add_right 3 17) rfl rfl
  rw [zM 3 rfl, app_nil'] at c3
  let S := upd M1 3 (tr (pe Q n))
  have ⟨Z, hZ⟩ := mvR prog (5 + (Found.Pnp36.comp 6 2 Q 3 20).length) 3 16 (sub_frag _ _ _ s2) rfl (tr (pe Q n)) S
    (upd_same M1 3 _) ((upd_other M1 3 16 _ rfl).trans (zM 16 rfl))
  have all := runs_seq prog _ _ _ _ _ x0 S Z (runs_seq prog _ _ _ _ _ x0 M1 S hM1.1 c3) hZ.1
  rw [<- poly_len Q] at all
  rw [res_of_runs prog _ t _ Z all ?_, hZ.2.1, revApp_tr]
  rw [tr_len, tr_len]
  exact ht

def cPoly (Q : PE) : PE :=
  .add (.add (.add (.mul (.c 3) .x) (.c 1)) (Found.Pnp42.ecP Q)) (.add (.mul (.c 3) Q) (.c 1))

def IsU (z : List Bool) : Prop := Exists fun n => z = tr n

theorem cf_poly (Q : PE) : CompF IsU (fun z => tr (pe Q z.length)) := by
  refine compR_stage (PolyS Q) (cPoly Q) _ ?_
  intro z y hzy t ht
  have ⟨⟨n, hz⟩, hy0⟩ := hzy
  have hy : y = tr (pe Q z.length) := hy0
  rw [hy, hz, tr_len]
  rw [hz, tr_len] at ht
  refine poly_res Q n t (Nat.le_trans (Nat.le_of_eq ?_) ht)
  show _ = (3 * n + 1) + pe (Found.Pnp42.ecP Q) n + (3 * pe Q n + 1)
  rw [Found.Pnp42.ecP_pe]

end Found.Owf220

#print axioms Found.Owf220.poly_len
#print axioms Found.Owf220.poly_res
#print axioms Found.Owf220.cf_poly
