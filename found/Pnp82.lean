/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece (T330 file series) 82. found/Pnp82 -- the first search loop: the least length
  bound (toward search-to-decision on the register machine, open lemma O5rm).

  loop1P D = callP D followed by the glue
    C: pop 22 (empty -> C + 3, 0 -> C + 1, 1 -> C + 3)   C + 1: push 17 true   C + 2: jmp 0
  (C = |callP D|; targets relative to the loop start). With p = [] in register 18 it asks the
  decider about q k = enc z (enc [] (tr k)) for k, k + 1, ... and leaves at the first k with a
  yes. Proved:
    * loop1_run: if D decides L, L (q n) holds and the loop starts at k with k + d = n, then
      it leaves at o + (C + 3) with register 17 = tr k*, k <= k* <= n, L (q k*), the block
      >= 32 empty, registers 18, 19, 21, 22 as at the start and the other registers below 32
      kept, within (d + 1) (callB D eD S + 3) steps whenever n + |z| <= S.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp81

namespace Found.Pnp82

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd upd_same upd_other nthI revApp)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp23 (appI tr)
open Found.Pnp4 (enc)
open Found.Pnp70 (run1_push run1_jmp run1_pop_cons)
open Found.Pnp74 (lt32)
open Found.Pnp80 (callP nB calld_run)
open Found.Pnp81 (FragAbs fa_frag fa_app_l fa_app_r fa_ins callP_len callB calld_bnd)
open Found.Owf4 (DecRM)

def glue1 (C : Nat) : List Ins := [.pop 22 (C + 3) (C + 1) (C + 3), .push 17 true, .jmp 0]

def loop1P (D : List Ins) : List Ins := appI (callP D) (glue1 (callP D).length)

/-- The loop state at k. -/
structure St1 (x : Nat -> List Bool) (k : Nat) (z : List Bool) : Prop where
  r17 : x 17 = tr k
  r18 : x 18 = revApp [] []
  r19 : x 19 = revApp z []
  r21 : x 21 = []
  r22 : x 22 = []
  blk : forall i, x (i + 32) = []

theorem exit_eq (o : Nat) (D : List Ins) : o + 44 + D.length + 4 + nB D = o + (callP D).length := by
  rw [callP_len, ← Nat.add_assoc o (44 + D.length + 4) (nB D), ← Nat.add_assoc o (44 + D.length) 4,
    ← Nat.add_assoc o 44 D.length]

theorem le_mulS (d X : Nat) : X <= (d + 1) * X := by
  rw [Nat.succ_mul]; exact Nat.le_add_left X _

theorem loop1_run (prog : List Ins) (o : Nat) (D : List Ins) (eD : PE) (L : List Bool -> Bool)
    (hD : DecRM D eD L) (hf : Frag prog o (loop1P D)) (z : List Bool) (n S : Nat) (hS : n + z.length <= S)
    (hn : L (enc z (enc [] (tr n))) = true) :
    forall d k (x : Nat -> List Bool), k + d = n -> St1 x k z ->
      Exists fun N => Exists fun y => Exists fun ks =>
        k <= ks /\ ks <= n /\ L (enc z (enc [] (tr ks))) = true /\ St1 y ks z /\
        N <= (d + 1) * (callB D eD S + 3) /\ Runs prog N o x (o + ((callP D).length + 3)) y /\
        (forall i, i < 32 -> Nat.beq i 17 = false -> Nat.beq i 18 = false -> Nat.beq i 19 = false ->
          Nat.beq i 21 = false -> Nat.beq i 22 = false -> y i = x i) := by
  have fa := fa_frag prog o _ hf
  have fc : Frag prog o (callP D) := fa_app_l prog o o _ _ fa
  have fg := fa_app_r prog o o _ _ fa
  have i0 : nthI prog (o + (callP D).length) =
      some (.pop 22 (o + ((callP D).length + 3)) (o + ((callP D).length + 1)) (o + ((callP D).length + 3))) :=
    fa_ins prog o _ _ fg 0 _ rfl
  have i1 : nthI prog (o + (callP D).length + 1) = some (.push 17 true) := fa_ins prog o _ _ fg 1 _ rfl
  have i2 : nthI prog (o + (callP D).length + 2) = some (.jmp o) := fa_ins prog o _ _ fg 2 _ rfl
  intro d
  induction d with
  | zero =>
    intro k x hk st
    have ek : k = n := hk
    cases calld_run prog o D eD L hD fc k [] z x st.r17 st.r18 st.r19 st.r21 st.blk with
    | intro Nc hc =>
    cases hc with
    | intro y1 h1 =>
    have hb := calld_bnd D eD k [] z S (by rw [ek]; exact hS) Nc h1.1
    have r22 : y1 22 = true :: [] := by rw [h1.2.2.1, st.r22, ek, hn]
    have s1 := run1_pop_cons prog (o + (callP D).length) 22 _ _ _ i0 y1 true [] r22
    have s := runs_seq prog Nc 1 o (o + (callP D).length) _ x y1 _ (by rw [(exit_eq o D).symm]; exact h1.2.1) s1
    refine Exists.intro _ (Exists.intro _ (Exists.intro k (And.intro (Nat.le_refl k) (And.intro (Nat.le_of_eq ek)
      (And.intro (by rw [ek]; exact hn) (And.intro ?_ (And.intro ?_ (And.intro s ?_))))))))
    · exact St1.mk ((upd_other y1 22 17 [] rfl).trans h1.2.2.2.1) ((upd_other y1 22 18 [] rfl).trans h1.2.2.2.2.1)
        ((upd_other y1 22 19 [] rfl).trans h1.2.2.2.2.2.1) ((upd_other y1 22 21 [] rfl).trans h1.2.2.2.2.2.2.1)
        (upd_same y1 22 []) (fun i => (upd_other y1 22 (i + 32) [] (Found.Pnp74.hi_lt 22 i (lt32 22 rfl))).trans
          (h1.2.2.2.2.2.2.2.1 i))
    · exact Nat.le_trans (Nat.add_le_add hb (Nat.le_add_left 1 2)) (le_mulS 0 _)
    · intro i hi a b c e g
      rw [upd_other y1 22 i [] g]
      exact h1.2.2.2.2.2.2.2.2 i hi a b c e g
  | succ d ih =>
    intro k x hk st
    have hkS : k + ([] : List Bool).length + z.length <= S :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right k (d + 1)) (Nat.le_of_eq hk)) _) hS
    cases calld_run prog o D eD L hD fc k [] z x st.r17 st.r18 st.r19 st.r21 st.blk with
    | intro Nc hc =>
    cases hc with
    | intro y1 h1 =>
    have hb := calld_bnd D eD k [] z S hkS Nc h1.1
    have sc : Runs prog Nc o x (o + (callP D).length) y1 := by rw [(exit_eq o D).symm]; exact h1.2.1
    cases hq : L (enc z (enc [] (tr k))) with
    | true =>
      have r22 : y1 22 = true :: [] := by rw [h1.2.2.1, st.r22, hq]
      have s1 := run1_pop_cons prog (o + (callP D).length) 22 _ _ _ i0 y1 true [] r22
      have s := runs_seq prog Nc 1 o (o + (callP D).length) _ x y1 _ sc s1
      refine Exists.intro _ (Exists.intro _ (Exists.intro k (And.intro (Nat.le_refl k)
        (And.intro (Nat.le_trans (Nat.le_add_right k (d + 1)) (Nat.le_of_eq hk))
        (And.intro hq (And.intro ?_ (And.intro ?_ (And.intro s ?_))))))))
      · exact St1.mk ((upd_other y1 22 17 [] rfl).trans h1.2.2.2.1) ((upd_other y1 22 18 [] rfl).trans h1.2.2.2.2.1)
          ((upd_other y1 22 19 [] rfl).trans h1.2.2.2.2.2.1) ((upd_other y1 22 21 [] rfl).trans h1.2.2.2.2.2.2.1)
          (upd_same y1 22 []) (fun i => (upd_other y1 22 (i + 32) [] (Found.Pnp74.hi_lt 22 i (lt32 22 rfl))).trans
            (h1.2.2.2.2.2.2.2.1 i))
      · exact Nat.le_trans (Nat.add_le_add hb (Nat.le_add_left 1 2)) (le_mulS (d + 1) _)
      · intro i hi a b c e g
        rw [upd_other y1 22 i [] g]
        exact h1.2.2.2.2.2.2.2.2 i hi a b c e g
    | false =>
      have r22 : y1 22 = false :: [] := by rw [h1.2.2.1, st.r22, hq]
      have s1 := run1_pop_cons prog (o + (callP D).length) 22 _ _ _ i0 y1 false [] r22
      have s2 := run1_push prog (o + (callP D).length + 1) 17 true i1 (upd y1 22 [])
      have s3 := run1_jmp prog (o + (callP D).length + 2) o i2 (upd (upd y1 22 []) 17 (true :: upd y1 22 [] 17))
      have s := runs_seq prog (Nc + 1 + 1) 1 o _ o x _ _
        (runs_seq prog (Nc + 1) 1 o (o + (callP D).length + 1) _ x _ _
          (runs_seq prog Nc 1 o (o + (callP D).length) _ x y1 _ sc s1) s2) s3
      have st2 : St1 (upd (upd y1 22 []) 17 (true :: upd y1 22 [] 17)) (k + 1) z := by
        refine St1.mk ?_ ?_ ?_ ?_ ?_ ?_
        · rw [upd_same, upd_other y1 22 17 [] rfl, h1.2.2.2.1]; rfl
        · rw [upd_other _ 17 18 _ rfl, upd_other y1 22 18 [] rfl]; exact h1.2.2.2.2.1
        · rw [upd_other _ 17 19 _ rfl, upd_other y1 22 19 [] rfl]; exact h1.2.2.2.2.2.1
        · rw [upd_other _ 17 21 _ rfl, upd_other y1 22 21 [] rfl]; exact h1.2.2.2.2.2.2.1
        · rw [upd_other _ 17 22 _ rfl, upd_same]
        · intro i
          rw [upd_other _ 17 (i + 32) _ (Found.Pnp74.hi_lt 17 i (lt32 17 rfl)),
            upd_other y1 22 (i + 32) [] (Found.Pnp74.hi_lt 22 i (lt32 22 rfl))]
          exact h1.2.2.2.2.2.2.2.1 i
      have hk' : k + 1 + d = n := by rw [Nat.add_right_comm, Nat.add_assoc]; exact hk
      cases ih (k + 1) _ hk' st2 with
      | intro N hN =>
      cases hN with
      | intro y hy =>
      cases hy with
      | intro ks hks =>
      have s' := runs_seq prog _ N o o _ x _ y s hks.2.2.2.2.2.1
      refine Exists.intro _ (Exists.intro y (Exists.intro ks (And.intro (Nat.le_of_succ_le hks.1)
        (And.intro hks.2.1 (And.intro hks.2.2.1 (And.intro hks.2.2.2.1 (And.intro ?_ (And.intro s' ?_))))))))
      · rw [Nat.succ_mul (d + 1), Nat.add_comm ((d + 1) * (callB D eD S + 3)) (callB D eD S + 3)]
        exact Nat.add_le_add (Nat.add_le_add_right hb 3) hks.2.2.2.2.1
      · intro i hi a b c e g
        rw [hks.2.2.2.2.2.2 i hi a b c e g, upd_other _ 17 i _ a, upd_other y1 22 i [] g]
        exact h1.2.2.2.2.2.2.2.2 i hi a b c e g

end Found.Pnp82

#print axioms Found.Pnp82.exit_eq
#print axioms Found.Pnp82.le_mulS
#print axioms Found.Pnp82.loop1_run
