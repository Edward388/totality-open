/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece (T330 file series) 85. found/Pnp85 -- the inverter program and its run
  (toward search-to-decision on the register machine, open lemma O5rm).

  invP D = MOVE 13 19; loop1P D (Pnp82); loop2P D (Pnp83, 84); MOVE 18 16.
  On input z = f x it finds a least-ish length bound k* <= |x| with a preimage of length at
  most k*, then extends a prefix to a preimage p' with f p' = z, and writes p' on register 16.
  Proved:
    * loop1_len, loop2_len: |loop1P D| = C + 3, |loop2P D| = C + C + 17;
    * le_dest, nthI_len, run_stay: a run that has reached the end stays there;
    * out_len: |f x| <= pe eF |x| when F computes f (Owf4.CompRM);
    * inv_run: if D decides L_f (Pnp76) and F computes f, then for every x the inverter
      reaches its end from inpR (f x) within an explicit bound in |x| and pe eF |x|, with
      register 16 holding some p' with f p' = f x.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp84

namespace Found.Pnp85

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp20 (Ins Cfg upd upd_same upd_other nthI revApp move run)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp23 (appI mapI tr app_nil'')
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13 inpR_other frag_self)
open Found.Pnp74 (seqI seqI_len fragHT move_spec lt32 hi_lt appI_len mapI_len revApp_len inpR_nil)
open Found.Pnp75 (revApp_nil2)
open Found.Pnp76 (Lf lf_yes lf_sound)
open Found.Pnp80 (callP)
open Found.Pnp81 (callB)
open Found.Pnp82 (loop1P glue1 St1 loop1_run)
open Found.Pnp83 (loop2P glueA glueB St2 Fr lp_frags)
open Found.Pnp84 (It loop2_run)
open Found.Owf1 (beqL)
open Found.Owf2 (beqL_refl beqL_eq)
open Found.Owf4 (DecRM CompRM)

def invP (D : List Ins) : List Ins := seqI (move 13 19) (seqI (loop1P D) (seqI (loop2P D) (move 18 16)))

theorem loop1_len (D : List Ins) : (loop1P D).length = (callP D).length + 3 := by
  show (appI (callP D) (glue1 (callP D).length)).length = _
  rw [appI_len]; rfl

theorem ar2 (n : Nat) : 5 + (n + (5 + (3 + (n + 4)))) = n + n + 17 := by
  have h1 : 3 + (n + 4) = n + 7 := Nat.add_comm 3 (n + 4)
  rw [h1]
  have h2 : 5 + (n + 7) = n + 12 := Nat.add_comm 5 (n + 7)
  rw [h2, Nat.add_comm 5 (n + (n + 12))]
  rfl

theorem loop2_len (D : List Ins) : (loop2P D).length = (callP D).length + (callP D).length + 17 := by
  unfold loop2P
  rw [appI_len, appI_len, appI_len, appI_len, appI_len, mapI_len, mapI_len, mapI_len]
  exact ar2 (callP D).length

theorem le_dest {n m : Nat} (h : n <= m) : Exists fun d => n + d = m := by
  induction h with
  | refl => exact Exists.intro 0 rfl
  | step _ ih => cases ih with | intro d hd => exact Exists.intro (d + 1) (congrArg Nat.succ hd)

theorem nthI_len : forall p : List Ins, nthI p p.length = none
  | [] => rfl
  | _ :: p => nthI_len p

theorem run_stay (I : List Ins) (N t : Nat) (h : N <= t) (x y : Nat -> List Bool) (hr : Runs I N 0 x I.length y) :
    (run I t (Cfg.mk 0 x)).pc = I.length /\ forall i, (run I t (Cfg.mk 0 x)).regs i = y i := by
  cases le_dest h with
  | intro d hd =>
    rw [hd.symm, Found.Pnp20.run_add]
    have e : nthI I (run I N (Cfg.mk 0 x)).pc = none := by rw [hr.1]; exact nthI_len I
    rw [Found.Pnp72.run_halt I _ e d]
    exact hr

theorem out_len (F : List Ins) (eF : PE) (f : List Bool -> List Bool) (hF : CompRM F eF f) (x : List Bool) :
    (f x).length <= pe eF x.length := by
  cases hF x with
  | intro N hN =>
    cases hN with
    | intro y hy =>
      have e : (run F N (Cfg.mk 0 (inpR x))).regs 16 = f x := (hy.2.1.2 16).trans hy.2.2.2
      rw [e.symm]
      exact Nat.le_trans (Found.Pnp77.len_run F 16 N _)
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_eq (congrArg List.length (inpR_other x 16 rfl))) N)
          (Nat.le_trans (Nat.le_of_eq (Nat.zero_add N)) hy.1))

/-- The bound, with n = |x| and Z = pe eF |x|. -/
def invB (D : List Ins) (eD : PE) (n Z : Nat) : Nat :=
  (3 * Z + 1) + (n + 1) * (callB D eD (n + Z) + 3) + (n + 1) * It D eD n (n + Z) + (3 * n + 1)

theorem inv_run (D : List Ins) (eD : PE) (F : List Ins) (eF : PE) (f : List Bool -> List Bool)
    (hD : DecRM D eD (Lf f)) (hF : CompRM F eF f) (x : List Bool) :
    Exists fun N => Exists fun y => Exists fun p' : List Bool =>
      N <= invB D eD x.length (pe eF x.length) /\ Runs (invP D) N 0 (inpR (f x)) (invP D).length y /\
      y 16 = p' /\ beqL (f x) (f p') = true := by
  have hf0 := frag_self (invP D)
  have g1 := fragHT (invP D) 0 (move 13 19) _ hf0
  have g2 := fragHT (invP D) 5 (loop1P D) _ g1.2
  have g3 := fragHT (invP D) (5 + (loop1P D).length) (loop2P D) _ g2.2
  have hz := out_len F eF f hF x
  -- MOVE 13 19
  cases move_spec (invP D) 0 13 19 g1.1 rfl (f x) [] (inpR (f x)) (inpR_13 (f x)) rfl with
  | intro y0 h0 =>
  have st1 : St1 y0 0 (f x) := by
    refine St1.mk ((h0.2.2.2 17 rfl rfl)) ((h0.2.2.2 18 rfl rfl)) h0.2.2.1 ((h0.2.2.2 21 rfl rfl))
      ((h0.2.2.2 22 rfl rfl)) ?_
    intro i
    rw [h0.2.2.2 (i + 32) (hi_lt 13 i (lt32 13 rfl)) (hi_lt 19 i (lt32 19 rfl))]
    exact inpR_other _ _ (hi_lt 13 i (lt32 13 rfl))
  have hn : Lf f (enc (f x) (enc [] (tr x.length))) = true :=
    lf_yes f (f x) [] x x.length (Nat.le_refl _) (beqL_refl (f x))
  have hS : x.length + (f x).length <= x.length + pe eF x.length := Nat.add_le_add_left hz _
  cases loop1_run (invP D) 5 D eD (Lf f) hD g2.1 (f x) x.length _ hS hn x.length 0 y0 (Nat.zero_add _) st1 with
  | intro N1 h1 =>
  cases h1 with
  | intro y1 h1 =>
  cases h1 with
  | intro ks hk =>
  -- the second loop
  have st2 : St2 y1 ks [] (f x) := by
    refine St2.mk hk.2.2.2.1.r17 hk.2.2.2.1.r18 hk.2.2.2.1.r19 hk.2.2.2.1.r21 hk.2.2.2.1.r22 ?_ hk.2.2.2.1.blk
    rw [hk.2.2.2.2.2.2 23 (lt32 23 rfl) rfl rfl rfl rfl rfl, h0.2.2.2 23 rfl rfl]
    rfl
  have lp := lp_frags (invP D) (5 + (loop1P D).length) D g3.1
  have hG := lf_sound f (f x) [] ks hk.2.2.1
  cases loop2_run (invP D) (5 + (loop1P D).length) D eD (Lf f) hD lp f (f x) x.length _ hS
    (fun p k h => match h with
      | Exists.intro s hs => lf_yes f (f x) p s k hs.1 hs.2)
    (fun p k h => lf_sound f (f x) p k h) ks [] y1 (Nat.le_trans (Nat.le_of_eq (Nat.zero_add ks)) hk.2.1) st2 hG with
  | intro N2 h2 =>
  cases h2 with
  | intro y2 h2 =>
  cases h2 with
  | intro p' hp =>
  -- MOVE 18 16
  have o4 : 5 + (loop1P D).length + (loop2P D).length = 5 + (loop1P D).length + ((callP D).length + (callP D).length + 17) := by
    rw [loop2_len]
  have g4 := g3.2
  rw [o4] at g4
  have y16 : y2 16 = [] := by
    rw [hp.2.2.2.2.2.2.2 16 (lt32 16 rfl) rfl rfl rfl rfl rfl rfl,
      hk.2.2.2.2.2.2 16 (lt32 16 rfl) rfl rfl rfl rfl rfl, h0.2.2.2 16 rfl rfl]
    rfl
  cases move_spec (invP D) _ 18 16 g4 rfl _ _ y2 hp.2.2.2.1 y16 with
  | intro y3 h3 =>
  have s1 : Runs (invP D) N1 5 y0 (5 + (loop1P D).length) y1 := by
    rw [loop1_len]; exact hk.2.2.2.2.2.1
  have s := runs_seq (invP D) _ _ 0 _ _ (inpR (f x)) y2 y3
    (runs_seq (invP D) _ N2 0 _ _ (inpR (f x)) y1 y2
      (runs_seq (invP D) _ N1 0 5 _ (inpR (f x)) y0 y1 h0.1 s1) hp.2.1) h3.1
  have hlen : (invP D).length = 5 + (loop1P D).length + ((callP D).length + (callP D).length + 17) + 5 := by
    show (seqI (move 13 19) (seqI (loop1P D) (seqI (loop2P D) (move 18 16)))).length = _
    rw [seqI_len, seqI_len, seqI_len, loop2_len]
    show 5 + ((loop1P D).length + ((callP D).length + (callP D).length + 17 + 5)) = _
    rw [Nat.add_assoc 5 (loop1P D).length]
    rfl
  rw [hlen.symm] at s
  refine Exists.intro _ (Exists.intro y3 (Exists.intro p' (And.intro ?_ (And.intro s (And.intro ?_ ?_)))))
  · have m2 : N2 <= (x.length + 1) * It D eD x.length (x.length + pe eF x.length) :=
      Nat.le_trans hp.1 (Nat.mul_le_mul_right _ (Nat.succ_le_succ hk.2.1))
    have m4 : 3 * (revApp p' []).length + 1 <= 3 * x.length + 1 := by
      rw [revApp_len]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 hp.2.2.2.2.1) 1
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hz) 1)
      (hk.2.2.2.2.1)) m2) m4
  · rw [h3.2.2.1]; exact revApp_nil2 p'
  · have e := beqL_eq _ _ hp.2.2.1
    rw [e]
    exact beqL_refl _

end Found.Pnp85

#print axioms Found.Pnp85.loop1_len
#print axioms Found.Pnp85.ar2
#print axioms Found.Pnp85.loop2_len
#print axioms Found.Pnp85.le_dest
#print axioms Found.Pnp85.nthI_len
#print axioms Found.Pnp85.run_stay
#print axioms Found.Pnp85.out_len
#print axioms Found.Pnp85.inv_run
