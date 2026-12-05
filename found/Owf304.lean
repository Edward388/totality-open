/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 304. found/Owf304 -- a stage counting the ones of its input (T332L, Liu--Pass
  backward, 13).

  ones r s pops r and pushes true onto s for each 1 and nothing for each 0, three steps per bit
  either way (the 0 branch jumps through one extra jmp), so it has the shape of MOVE:
    * popc, tr_snoc: the number of ones; 1^k ++ true :: m = true :: (1^k ++ m);
    * frag_ones_run: the fragment at any offset (3 |l| + 1 steps, from o to o + 5);
    * OnesS = ones 13 1, then MOVE 1 16; ones_res: z |-> 1^(popc z);
    * cf_popc: z |-> 1^(popc z) is computed on every string.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf303

namespace Found.Owf304

open Found.Pnp20
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf125 (res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf137 (inp_other)
open Found.Owf148 (mvR)
open Found.Owf219 (CompF)

def popc : List Bool -> Nat
  | [] => 0
  | false :: l => popc l
  | true :: l => popc l + 1

theorem popc_le : forall l : List Bool, popc l <= l.length
  | [] => Nat.le_refl 0
  | false :: l => Nat.le_trans (popc_le l) (Nat.le_succ _)
  | true :: l => Nat.succ_le_succ (popc_le l)

theorem tr_snoc : forall (k : Nat) (m : List Bool), tr k ++ true :: m = true :: (tr k ++ m)
  | 0, _ => rfl
  | k + 1, m => congrArg (List.cons true) (tr_snoc k m)

def ones (r s : Nat) : List Ins :=
  [.pop r 5 1 3, .jmp 2, .jmp 0, .push s true, .jmp 0]

theorem frag_ones_run (prog : List Ins) (o r s : Nat) (hf : Frag prog o (ones r s)) (hrs : Nat.beq r s = false) :
    forall (l m : List Bool) (x : Nat -> List Bool), x r = l -> x s = m ->
    (run prog (3 * l.length + 1) (Cfg.mk o x)).pc = o + 5 /\
    (run prog (3 * l.length + 1) (Cfg.mk o x)).regs r = [] /\
    (run prog (3 * l.length + 1) (Cfg.mk o x)).regs s = tr (popc l) ++ m /\
    (forall i, Nat.beq i r = false -> Nat.beq i s = false ->
      (run prog (3 * l.length + 1) (Cfg.mk o x)).regs i = x i) := by
  have hsr : Nat.beq s r = false :=
    Found.Pnp2.beq_false_of_ne s r (fun e => by rw [e, beq_refl'] at hrs; exact Bool.noConfusion hrs)
  have i0 : nthI prog o = some (.pop r (o + 5) (o + 1) (o + 3)) := hf 0 _ rfl
  have i1 : nthI prog (o + 1) = some (.jmp (o + 2)) := hf 1 _ rfl
  have i2 : nthI prog (o + 2) = some (.jmp (o + 0)) := hf 2 _ rfl
  have i3 : nthI prog (o + 3) = some (.push s true) := hf 3 _ rfl
  have i4 : nthI prog (o + 4) = some (.jmp (o + 0)) := hf 4 _ rfl
  intro l
  induction l with
  | nil =>
    intro m x hr hs
    have e1 : run prog (3 * ([] : List Bool).length + 1) (Cfg.mk o x) = Cfg.mk (o + 5) x := by
      show run prog 0 (exec (Cfg.mk o x) (nthI prog o)) = _
      rw [i0]
      show popTo (Cfg.mk o x) r (o + 5) (o + 1) (o + 3) (x r) = _
      rw [hr]; rfl
    rw [e1]
    exact And.intro rfl (And.intro hr (And.intro hs (fun i _ _ => rfl)))
  | cons b l ih =>
    intro m x hr hs
    have hlen : 3 * (b :: l).length + 1 = 3 + (3 * l.length + 1) := by
      show 3 * (l.length + 1) + 1 = 3 + (3 * l.length + 1)
      rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm (3 * l.length) 3, Nat.add_assoc]
    cases b with
    | false =>
      have e : run prog 3 (Cfg.mk o x) = Cfg.mk o (upd x r l) := by
        show run prog 2 (exec (Cfg.mk o x) (nthI prog o)) = _
        rw [i0]
        show run prog 2 (popTo (Cfg.mk o x) r (o + 5) (o + 1) (o + 3) (x r)) = _
        rw [hr]
        show run prog 1 (exec (Cfg.mk (o + 1) (upd x r l)) (nthI prog (o + 1))) = _
        rw [i1]
        show run prog 0 (exec (Cfg.mk (o + 2) (upd x r l)) (nthI prog (o + 2))) = _
        rw [i2]; rfl
      have hx2r : upd x r l r = l := upd_same x r l
      have hx2s : upd x r l s = m := by rw [upd_other x r s l hsr, hs]
      have hrec := ih m _ hx2r hx2s
      rw [hlen, run_add, e]
      refine And.intro hrec.1 (And.intro hrec.2.1 (And.intro hrec.2.2.1 (fun i hir his => ?_)))
      rw [hrec.2.2.2 i hir his]
      exact upd_other x r i l hir
    | true =>
      have e : run prog 3 (Cfg.mk o x) = Cfg.mk o (upd (upd x r l) s (true :: upd x r l s)) := by
        show run prog 2 (exec (Cfg.mk o x) (nthI prog o)) = _
        rw [i0]
        show run prog 2 (popTo (Cfg.mk o x) r (o + 5) (o + 1) (o + 3) (x r)) = _
        rw [hr]
        show run prog 1 (exec (Cfg.mk (o + 3) (upd x r l)) (nthI prog (o + 3))) = _
        rw [i3]
        show run prog 0 (exec (Cfg.mk (o + 3 + 1) (upd (upd x r l) s (true :: upd x r l s))) (nthI prog (o + 4))) = _
        rw [i4]; rfl
      have hx2r : upd (upd x r l) s (true :: upd x r l s) r = l := by
        rw [upd_other (upd x r l) s r _ hrs]; exact upd_same x r l
      have hx2s : upd (upd x r l) s (true :: upd x r l s) s = true :: m := by
        rw [upd_same, upd_other x r s l hsr, hs]
      have hrec := ih (true :: m) _ hx2r hx2s
      rw [hlen, run_add, e]
      refine And.intro hrec.1 (And.intro hrec.2.1 (And.intro ?_ (fun i hir his => ?_)))
      · rw [hrec.2.2.1, tr_snoc]
        try rfl
      · rw [hrec.2.2.2 i hir his, upd_other (upd x r l) s i _ his]
        exact upd_other x r i l hir

def OnesS : List Ins := (ones 13 1).map (shift 0) ++ (move 1 16).map (shift 5)

theorem ones_res (z : List Bool) (t : Nat) (ht : (3 * z.length + 1) + (3 * z.length + 1) <= t) :
    resRM OnesS t z = some (tr (popc z)) := by
  have h0 : Sub OnesS 0 OnesS := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have s1 : Sub OnesS 5 ((move 1 16).map (shift 5)) := sub_app_r _ _ _ _ h0
  let x0 := inpR z
  have m1 := frag_ones_run OnesS 0 13 1 (sub_frag _ _ _ s0) rfl z [] x0 (inpR_13 z) (inp_other z 1 rfl)
  have r1 : Runs OnesS (3 * z.length + 1) 0 x0 (0 + 5) (fun i => (run OnesS (3 * z.length + 1) (Cfg.mk 0 x0)).regs i) :=
    And.intro m1.1 (fun _ => rfl)
  have hl1 : (run OnesS (3 * z.length + 1) (Cfg.mk 0 x0)).regs 1 = tr (popc z) := by
    rw [m1.2.2.1]
    exact Found.Owf125.app_nil' _
  have h16 : (run OnesS (3 * z.length + 1) (Cfg.mk 0 x0)).regs 16 = [] :=
    (m1.2.2.2 16 rfl rfl).trans (inp_other z 16 rfl)
  have ⟨y2, hy2⟩ := mvR OnesS 5 1 16 (sub_frag _ _ _ s1) rfl (tr (popc z)) _ hl1 h16
  have all : Runs OnesS _ 0 x0 OnesS.length y2 := runs_seq OnesS _ _ _ _ _ x0 _ y2 r1 hy2.1
  have hb : 3 * z.length + 1 + (3 * (tr (popc z)).length + 1) <= t := by
    rw [Found.Owf147.tr_len]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (popc_le z)) 1) _) ht
  rw [res_of_runs OnesS _ t _ y2 all hb, hy2.2.1]
  exact congrArg some (Found.Owf137.revApp_tr (popc z))

theorem cf_popc (P : List Bool -> Prop) : CompF P (fun z => tr (popc z)) := by
  refine Found.Owf188.compR_mono _ _ (Found.Owf187.compR_stage OnesS (.add (.mul (.c 6) .x) (.c 2))
    (fun z y => y = tr (popc z)) ?_) (fun z y h => h.2)
  intro z y hzy t ht
  rw [hzy]
  refine ones_res z t (Nat.le_trans (Nat.le_of_eq ?_) ht)
  show (3 * z.length + 1) + (3 * z.length + 1) = 6 * z.length + 2
  generalize z.length = L
  lib_nat

end Found.Owf304

#print axioms Found.Owf304.popc
#print axioms Found.Owf304.popc_le
#print axioms Found.Owf304.tr_snoc
#print axioms Found.Owf304.frag_ones_run
#print axioms Found.Owf304.ones_res
#print axioms Found.Owf304.cf_popc
