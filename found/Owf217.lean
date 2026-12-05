/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 217. found/Owf217 -- three small stages for tuples: first component, append of the
  first two components, and duplication (T332L, the general generator, P5b 3).

    * Fst: enc a r to a (fst_res, compR_fst);
    * App2: enc a (enc b r) to a ++ b (app_res, compR_app);
    * Dup: z to enc z (enc z []) (dup_res, compR_dup).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf216

namespace Found.Owf217

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf125 (rev_rev res_of_runs revApp_rr)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (pushI pushL loopF costL loop_run pushes_run cost_le revDbl_eq loopF_r loopF_other dup_val)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (D0 D1 TT tt_val tt_other dbl16 inp_other)
open Found.Owf140 (uo_X uo_S uo_o enc_len)
open Found.Owf147 (len_revApp_nil)
open Found.Owf148 (mvR)
open Found.Owf187 (CompR compR_stage)

/-! ## First component -/

def Fst : List Ins := (Found.Pnp71.unencP 13 1).map (shift 0) ++ (move 1 16).map (shift 7)

theorem fst_res (a r : List Bool) (t : Nat) (ht : (4 * a.length + 2) + (3 * a.length + 1) <= t) :
    resRM Fst t (enc a r) = some a := by
  have h0 : Sub Fst 0 Fst := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have s1 : Sub Fst 7 ((move 1 16).map (shift 7)) := sub_app_r _ _ _ _ h0
  let x0 := inpR (enc a r)
  have u1 := Found.Owf148.unR Fst 0 1 (sub_frag _ _ _ s0) rfl a r x0 (inpR_13 _)
  let x1 := Found.Pnp71.unOut 13 1 x0 a r
  have x1_1 : x1 1 = revApp a [] := (uo_X 13 1 x0 a r).trans (congrArg (revApp a) (inp_other _ 1 rfl))
  have x1_16 : x1 16 = [] := (uo_o 13 1 16 rfl rfl x0 a r).trans (inp_other _ 16 rfl)
  have ⟨y, hy⟩ := mvR Fst 7 1 16 (sub_frag _ _ _ s1) rfl (revApp a []) x1 x1_1 x1_16
  have all : Runs Fst _ 0 x0 Fst.length y := runs_seq Fst _ _ _ _ _ x0 x1 y u1 hy.1
  rw [res_of_runs Fst _ t _ y all ?_, hy.2.1, rev_rev]
  rw [len_revApp_nil]
  exact ht

theorem compR_fst : CompR (fun z y => Exists fun r => z = enc y r) := by
  refine compR_stage Fst (.mul (.c 7) .x) _ ?_
  intro z y hzy t ht
  have ⟨r, hr⟩ := hzy
  rw [hr]
  rw [hr, enc_len] at ht
  refine fst_res y r t (Nat.le_trans ?_ ht)
  show _ <= 7 * (y.length + y.length + 2 + r.length)
  exact Nat.le.intro (k := 7 * y.length + 11 + 7 * r.length) (by
    generalize y.length = p
    generalize r.length = q
    lib_nat)

/-! ## Append -/

def App2 : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++ ((Found.Pnp71.unencP 13 2).map (shift 7) ++
    ((move 2 16).map (shift 14) ++ (move 1 16).map (shift 19)))

theorem app_res (a b r : List Bool) (t : Nat)
    (ht : (4 * a.length + 2) + (4 * b.length + 2) + (3 * b.length + 1) + (3 * a.length + 1) <= t) :
    resRM App2 t (enc a (enc b r)) = some (a ++ b) := by
  have h0 : Sub App2 0 App2 := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 : Sub App2 7 ((Found.Pnp71.unencP 13 2).map (shift 7)) := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 : Sub App2 14 ((move 2 16).map (shift 14)) := sub_app_l _ _ _ _ r1
  have s3 : Sub App2 19 ((move 1 16).map (shift 19)) := sub_app_r _ _ _ _ r1
  let x0 := inpR (enc a (enc b r))
  have u1 := Found.Owf148.unR App2 0 1 (sub_frag _ _ _ s0) rfl a (enc b r) x0 (inpR_13 _)
  let x1 := Found.Pnp71.unOut 13 1 x0 a (enc b r)
  have u2 := Found.Owf148.unR App2 7 2 (sub_frag _ _ _ s1) rfl b r x1 (uo_S 13 1 rfl x0 _ _)
  let x2 := Found.Pnp71.unOut 13 2 x1 b r
  have x2_2 : x2 2 = revApp b [] :=
    (uo_X 13 2 x1 b r).trans (congrArg (revApp b) ((uo_o 13 1 2 rfl rfl x0 _ _).trans (inp_other _ 2 rfl)))
  have x2_1 : x2 1 = revApp a [] :=
    (uo_o 13 2 1 rfl rfl x1 b r).trans ((uo_X 13 1 x0 a _).trans (congrArg (revApp a) (inp_other _ 1 rfl)))
  have x2_16 : x2 16 = [] :=
    (uo_o 13 2 16 rfl rfl x1 b r).trans ((uo_o 13 1 16 rfl rfl x0 _ _).trans (inp_other _ 16 rfl))
  have ⟨y1, hy1⟩ := mvR App2 14 2 16 (sub_frag _ _ _ s2) rfl (revApp b []) x2 x2_2 x2_16
  have ⟨y2, hy2⟩ := Found.Owf199.mvG App2 19 1 16 (sub_frag _ _ _ s3) rfl (revApp a []) (revApp (revApp b []) [])
    y1 ((hy1.2.2.2 1 rfl rfl).trans x2_1) hy1.2.1
  have all : Runs App2 _ 0 x0 App2.length y2 :=
    runs_seq App2 _ _ _ _ _ x0 y1 y2 (runs_seq App2 _ _ _ _ _ x0 x2 y1 (runs_seq App2 _ _ _ _ _ x0 x1 x2 u1 u2) hy1.1) hy2.1
  rw [res_of_runs App2 _ t _ y2 all ?_, hy2.2.1, rev_rev, revApp_rr a [] b]
  · rfl
  · rw [len_revApp_nil, len_revApp_nil]
    exact ht

theorem compR_app : CompR (fun z y => Exists fun a => Exists fun b => Exists fun r =>
    z = enc a (enc b r) /\ y = a ++ b) := by
  refine compR_stage App2 (.mul (.c 7) .x) _ ?_
  intro z y hzy t ht
  have ⟨a, b, r, hz, hy⟩ := hzy
  rw [hz, hy]
  rw [hz, enc_len, enc_len] at ht
  refine app_res a b r t (Nat.le_trans ?_ ht)
  show _ <= 7 * (a.length + a.length + 2 + (b.length + b.length + 2 + r.length))
  exact Nat.le.intro (k := 7 * a.length + 7 * b.length + 22 + 7 * r.length) (by
    generalize a.length = p
    generalize b.length = q
    generalize r.length = s
    lib_nat)

/-! ## Duplication -/

def DD0 : List (Nat × Bool) := [(2, false), (3, false)]
def DD1 : List (Nat × Bool) := [(2, true), (3, true)]

def Dup : List Ins :=
  (move 13 1).map (shift 0) ++ ((loopP 1 DD0 DD1).map (shift 5) ++ ((move 2 4).map (shift 12) ++
    (pushI TT ++ ((loopP 4 D0 D1).map (shift 19) ++ ((move 3 5).map (shift 26) ++
    (pushI TT ++ (loopP 5 D0 D1).map (shift 33)))))))

def dupB (L : Nat) : Nat :=
  (3 * L + 1) + (L * (2 + 2) + 1) + (3 * L + 1) + 2 + (L * (2 + 2) + 1) + (3 * L + 1) + 2 + (L * (2 + 2) + 1)

theorem dup_res (z : List Bool) (t : Nat) (ht : dupB z.length <= t) :
    resRM Dup t z = some (enc z (enc z [])) := by
  have h0 : Sub Dup 0 Dup := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 : Sub Dup 5 ((loopP 1 DD0 DD1).map (shift 5)) := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 : Sub Dup 12 ((move 2 4).map (shift 12)) := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 : Sub Dup 17 (pushI TT) := sub_app_l _ _ _ _ r2
  have r3 := sub_app_r _ _ _ _ r2
  have s4 : Sub Dup 19 ((loopP 4 D0 D1).map (shift 19)) := sub_app_l _ _ _ _ r3
  have r4 := sub_app_r _ _ _ _ r3
  have s5 : Sub Dup 26 ((move 3 5).map (shift 26)) := sub_app_l _ _ _ _ r4
  have r5 := sub_app_r _ _ _ _ r4
  have s6 : Sub Dup 31 (pushI TT) := sub_app_l _ _ _ _ r5
  have s7 : Sub Dup 33 ((loopP 5 D0 D1).map (shift 33)) := sub_app_r _ _ _ _ r5
  let x0 := inpR z
  have ⟨m1, hm1⟩ := mvR Dup 0 13 1 (sub_frag _ _ _ s0) rfl z x0 (inpR_13 z) (inp_other z 1 rfl)
  have z1 : forall i, Nat.beq i 1 = false -> Nat.beq i 13 = false -> m1 i = [] :=
    fun i a b => (hm1.2.2.2 i b a).trans (inp_other z i b)
  have lp1 := loop_run Dup 5 1 DD0 DD1 (lpAt_of Dup _ 1 DD0 DD1 s1)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp z []) m1 hm1.2.1
  let m2 := loopF 1 DD0 DD1 (revApp z []) m1
  have dv := dup_val 1 2 3 rfl rfl rfl (revApp z []) m1
  have m2_2 : m2 2 = z := dv.1.trans ((congrArg (revApp (revApp z [])) (z1 2 rfl rfl)).trans (rev_rev z))
  have m2_3 : m2 3 = z := dv.2.trans ((congrArg (revApp (revApp z [])) (z1 3 rfl rfl)).trans (rev_rev z))
  have k2 : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> m2 i = m1 i :=
    fun i a b c => loopF_other 1 DD0 DD1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ m1
  have ⟨m3, hm3⟩ := mvR Dup 12 2 4 (sub_frag _ _ _ s2) rfl z m2 m2_2 ((k2 4 rfl rfl rfl).trans (z1 4 rfl rfl))
  have pp1 := pushes_run Dup TT 17 m3 s3
  let m4 := pushL TT m3
  have lp2 := loop_run Dup 19 4 D0 D1 (lpAt_of Dup _ 4 D0 D1 s4)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp z []) m4
    ((tt_other m3 4 rfl).trans hm3.2.1)
  let m5 := loopF 4 D0 D1 (revApp z []) m4
  have m5_16 : m5 16 = enc z [] := by
    show loopF 4 D0 D1 (revApp z []) (pushL TT m3) 16 = dbl z ++ true :: true :: []
    rw [dbl16 4 rfl, revDbl_eq, tt_val,
      (hm3.2.2.2 16 rfl rfl).trans ((k2 16 rfl rfl rfl).trans (z1 16 rfl rfl))]
  have k5 : forall i, Nat.beq i 4 = false -> Nat.beq i 16 = false -> m5 i = m4 i :=
    fun i a b => loopF_other 4 D0 D1 i a (And.intro b (And.intro b True.intro)) (And.intro b (And.intro b True.intro)) _ m4
  have m5_3 : m5 3 = z := (k5 3 rfl rfl).trans ((tt_other m3 3 rfl).trans ((hm3.2.2.2 3 rfl rfl).trans m2_3))
  have m5_5 : m5 5 = [] := (k5 5 rfl rfl).trans ((tt_other m3 5 rfl).trans ((hm3.2.2.2 5 rfl rfl).trans
    ((k2 5 rfl rfl rfl).trans (z1 5 rfl rfl))))
  have ⟨m6, hm6⟩ := mvR Dup 26 3 5 (sub_frag _ _ _ s5) rfl z m5 m5_3 m5_5
  have pp2 := pushes_run Dup TT 31 m6 s6
  let m7 := pushL TT m6
  have lp3 := loop_run Dup 33 5 D0 D1 (lpAt_of Dup _ 5 D0 D1 s7)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp z []) m7
    ((tt_other m6 5 rfl).trans hm6.2.1)
  let m8 := loopF 5 D0 D1 (revApp z []) m7
  have m8_16 : m8 16 = enc z (enc z []) := by
    show loopF 5 D0 D1 (revApp z []) (pushL TT m6) 16 = dbl z ++ true :: true :: enc z []
    rw [dbl16 5 rfl, revDbl_eq, tt_val, (hm6.2.2.2 16 rfl rfl).trans m5_16]
  have all : Runs Dup _ 0 x0 Dup.length m8 :=
    runs_seq Dup _ _ _ _ _ x0 m7 m8 (runs_seq Dup _ _ _ _ _ x0 m6 m7 (runs_seq Dup _ _ _ _ _ x0 m5 m6
      (runs_seq Dup _ _ _ _ _ x0 m4 m5 (runs_seq Dup _ _ _ _ _ x0 m3 m4 (runs_seq Dup _ _ _ _ _ x0 m2 m3
      (runs_seq Dup _ _ _ _ _ x0 m1 m2 hm1.1 lp1) hm3.1) pp1) lp2) hm6.1) pp2) lp3
  rw [res_of_runs Dup _ t _ m8 all ?_, m8_16]
  refine Nat.le_trans ?_ ht
  have c1 := cost_le DD0 DD1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp z [])
  have c2 := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp z [])
  rw [len_revApp_nil] at c1 c2
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.le_refl _) c1) (Nat.le_refl _)) (Nat.le_refl 2)) c2) (Nat.le_refl _)) (Nat.le_refl 2)) c2

theorem compR_dup : CompR (fun z y => y = enc z (enc z [])) := by
  refine compR_stage Dup (.add (.mul (.c 21) .x) (.c 10)) _ ?_
  intro z y hy t ht
  rw [hy]
  refine dup_res z t (Nat.le_trans (Nat.le_of_eq ?_) ht)
  show dupB z.length = 21 * z.length + 10
  show (3 * z.length + 1) + (z.length * (2 + 2) + 1) + (3 * z.length + 1) + 2 + (z.length * (2 + 2) + 1) +
    (3 * z.length + 1) + 2 + (z.length * (2 + 2) + 1) = _
  generalize z.length = L
  lib_nat

end Found.Owf217

#print axioms Found.Owf217.fst_res
#print axioms Found.Owf217.compR_fst
#print axioms Found.Owf217.app_res
#print axioms Found.Owf217.compR_app
#print axioms Found.Owf217.dup_res
#print axioms Found.Owf217.compR_dup
