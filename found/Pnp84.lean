/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece (T330 file series) 84. found/Pnp84 -- the second search loop: extending the
  prefix one bit at a time (toward search-to-decision on the register machine, open lemma
  O5rm).

  G p k: some s with |s| <= k has f (p ++ s) = z. When the decider answers L (q p k) = G p k
  (Pnp76 lf_yes, lf_sound), loop2P (Pnp83) keeps G as an invariant: if (p, 0) is a yes, p is
  a preimage and the loop leaves; otherwise k > 0 and the bit b of p ++ [b] is chosen by
  asking (p ++ [false], k - 1). Proved:
    * app_snoc_assoc, len_snoc, it_le, it_le1: list and step arithmetic;
    * loop2_run: from St2 at (k, p) with |p| + k <= m and G p k, the loop leaves at
      o + (C + C + 17) with register 18 = revApp p' [] for some p' with f p' = z (beqL),
      |p'| <= m, register 19 kept, the block >= 32 empty and the frame kept, within
      (k + 1) It steps, It = (3 m + 1) + callB S + (3 m + 1) + (callB S + 8), m + |z| <= S.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp83

namespace Found.Pnp84

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd upd_same upd_other nthI revApp)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp23 (tr app_nil'')
open Found.Pnp4 (enc)
open Found.Pnp70 (run1_push run1_jmp run1_pop_cons)
open Found.Pnp74 (lt32 hi_lt)
open Found.Pnp76 (app_len)
open Found.Pnp80 (callP calld_run)
open Found.Pnp81 (callB calld_bnd)
open Found.Pnp82 (exit_eq)
open Found.Pnp83 (LpAt St2 Fr head_run revApp_snoc)
open Found.Owf1 (beqL)
open Found.Owf4 (DecRM)

theorem app_snoc_assoc : forall (p : List Bool) (b : Bool) (s : List Bool), (p ++ [b]) ++ s = p ++ (b :: s)
  | [], _, _ => rfl
  | c :: p, b, s => congrArg (fun t => c :: t) (app_snoc_assoc p b s)

theorem len_snoc (p : List Bool) (b : Bool) : (p ++ [b]).length = p.length + 1 := by
  rw [app_len]; rfl

def It (D : List Ins) (eD : PE) (m S : Nat) : Nat :=
  (3 * m + 1) + callB D eD S + (3 * m + 1) + (callB D eD S + 8)

theorem it_le (A B H CB : Nat) (hA : A <= H) (hB : B <= CB) : A + 1 + 1 + 1 + B + 1 + 1 + 1 + 1 <= H + (CB + 8) := by
  show (A + 3 + B) + 4 <= (H + CB) + 8
  rw [Nat.add_right_comm A 3 B]
  exact Nat.le_succ_of_le (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hA hB) 3) 4)

theorem it_le1 (A B H CB : Nat) (hA : A <= H) (hB : B <= CB) : A + 1 + 1 + 1 + B + 1 <= H + (CB + 8) :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ 3) _) (it_le A B H CB hA hB)

theorem it_le0 (A H CB : Nat) (hA : A <= H) : A + 1 <= H + (CB + 8) :=
  Nat.add_le_add hA (Nat.le_trans (Nat.le_add_left 1 7) (Nat.le_add_left 8 CB))

theorem k_le (m k : Nat) (p : List Bool) (h : p.length + k <= m) : k <= m := Nat.le_trans (Nat.le_add_left k _) h

theorem head_le (D : List Ins) (eD : PE) (m S k : Nat) (hk : k <= m) :
    (3 * k + 1) + callB D eD S + (3 * k + 1) <= (3 * m + 1) + callB D eD S + (3 * m + 1) :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hk) 1) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hk) 1)

theorem loop2_run (prog : List Ins) (o : Nat) (D : List Ins) (eD : PE) (L : List Bool -> Bool)
    (hD : DecRM D eD L) (lp : LpAt prog o D) (f : List Bool -> List Bool) (z : List Bool) (m S : Nat)
    (hS : m + z.length <= S)
    (hL1 : forall p k, (Exists fun s => s.length <= k /\ beqL z (f (p ++ s)) = true) ->
      L (enc z (enc p (tr k))) = true)
    (hL2 : forall p k, L (enc z (enc p (tr k))) = true ->
      Exists fun s => s.length <= k /\ beqL z (f (p ++ s)) = true) :
    forall k (p : List Bool) (x : Nat -> List Bool), p.length + k <= m -> St2 x k p z ->
      (Exists fun s => s.length <= k /\ beqL z (f (p ++ s)) = true) ->
      Exists fun N => Exists fun y => Exists fun p' : List Bool =>
        N <= (k + 1) * It D eD m S /\ Runs prog N o x (o + ((callP D).length + (callP D).length + 17)) y /\
        beqL z (f p') = true /\ y 18 = revApp p' [] /\ p'.length <= m /\ y 19 = revApp z [] /\
        (forall i, y (i + 32) = []) /\ Fr y x := by
  intro k
  induction k with
  | zero =>
    intro p x hm st hG
    have hpS : p.length + z.length <= S := Nat.le_trans (Nat.add_le_add_right hm _) hS
    cases head_run prog o D eD L hD lp z S 0 p hpS x st with
    | intro Nh hh =>
    cases hh with
    | intro y3 h3 =>
    have hyes : L (enc z (enc p (tr 0))) = true := hL1 p 0 hG
    rw [hyes] at h3
    have s1 := run1_pop_cons prog _ 22 _ _ _ lp.a0 y3 true [] h3.2.2.1
    have s := runs_seq prog Nh 1 o _ _ x y3 _ h3.2.1 s1
    cases hG with
    | intro s0 hs0 =>
    have e0 : s0 = [] := by
      cases s0 with
      | nil => rfl
      | cons b t => exact absurd hs0.1 (Nat.not_succ_le_zero _)
    rw [e0, app_nil''] at hs0
    refine Exists.intro _ (Exists.intro _ (Exists.intro p (And.intro ?_ (And.intro s (And.intro hs0.2
      (And.intro ?_ (And.intro (Nat.le_trans (Nat.le_add_right _ 0) hm) (And.intro ?_ (And.intro ?_ ?_)))))))))
    · rw [Nat.zero_add, Nat.one_mul]
      exact it_le0 _ _ _ (head_le D eD m S 0 (Nat.zero_le m) |> Nat.le_trans h3.1)
    · rw [upd_other y3 22 18 [] rfl]; exact h3.2.2.2.2.1
    · rw [upd_other y3 22 19 [] rfl]; exact h3.2.2.2.2.2.1
    · intro i; rw [upd_other y3 22 (i + 32) [] (hi_lt 22 i (lt32 22 rfl))]; exact h3.2.2.2.2.2.2.2.2.1 i
    · intro i hi a b c d e g; rw [upd_other y3 22 i [] e]; exact h3.2.2.2.2.2.2.2.2.2 i hi a b c d e g
  | succ k ih =>
    intro p x hm st hG
    have hk : k + 1 <= m := k_le m (k + 1) p hm
    have hpS : p.length + z.length <= S :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) hm) _) hS
    cases head_run prog o D eD L hD lp z S (k + 1) p hpS x st with
    | intro Nh hh =>
    cases hh with
    | intro y3 h3 =>
    have hNh := Nat.le_trans h3.1 (head_le D eD m S (k + 1) hk)
    cases hq0 : L (enc z (enc p (tr 0))) with
    | true =>
      rw [hq0] at h3
      have s1 := run1_pop_cons prog _ 22 _ _ _ lp.a0 y3 true [] h3.2.2.1
      have s := runs_seq prog Nh 1 o _ _ x y3 _ h3.2.1 s1
      cases hL2 p 0 hq0 with
      | intro s0 hs0 =>
      have e0 : s0 = [] := by
        cases s0 with
        | nil => rfl
        | cons b t => exact absurd hs0.1 (Nat.not_succ_le_zero _)
      rw [e0, app_nil''] at hs0
      refine Exists.intro _ (Exists.intro _ (Exists.intro p (And.intro ?_ (And.intro s (And.intro hs0.2
        (And.intro ?_ (And.intro (Nat.le_trans (Nat.le_add_right _ _) hm) (And.intro ?_ (And.intro ?_ ?_)))))))))
      · exact Nat.le_trans (it_le0 _ _ _ hNh) (Found.Pnp82.le_mulS (k + 1) _)
      · rw [upd_other y3 22 18 [] rfl]; exact h3.2.2.2.2.1
      · rw [upd_other y3 22 19 [] rfl]; exact h3.2.2.2.2.2.1
      · intro i; rw [upd_other y3 22 (i + 32) [] (hi_lt 22 i (lt32 22 rfl))]; exact h3.2.2.2.2.2.2.2.2.1 i
      · intro i hi a b c d e g; rw [upd_other y3 22 i [] e]; exact h3.2.2.2.2.2.2.2.2.2 i hi a b c d e g
    | false =>
      rw [hq0] at h3
      -- pop 22, pop 17, push 18 false
      have s1 := run1_pop_cons prog _ 22 _ _ _ lp.a0 y3 false [] h3.2.2.1
      have w17 : upd y3 22 [] 17 = true :: tr k := by rw [upd_other y3 22 17 [] rfl]; exact h3.2.2.2.1
      have s2 := run1_pop_cons prog _ 17 _ _ _ lp.a1 (upd y3 22 []) true (tr k) w17
      have s3 := run1_push prog _ 18 false lp.a2 (upd (upd y3 22 []) 17 (tr k))
      -- the state before the second call
      have v17 : upd (upd (upd y3 22 []) 17 (tr k)) 18 (false :: upd (upd y3 22 []) 17 (tr k) 18) 17 = tr k := by
        rw [upd_other _ 18 17 _ rfl, upd_same]
      have v18 : upd (upd (upd y3 22 []) 17 (tr k)) 18 (false :: upd (upd y3 22 []) 17 (tr k) 18) 18 =
          revApp (p ++ [false]) [] := by
        rw [upd_same, upd_other _ 17 18 _ rfl, upd_other y3 22 18 [] rfl, h3.2.2.2.2.1, revApp_snoc]
      have v19 : upd (upd (upd y3 22 []) 17 (tr k)) 18 (false :: upd (upd y3 22 []) 17 (tr k) 18) 19 = revApp z [] := by
        rw [upd_other _ 18 19 _ rfl, upd_other _ 17 19 _ rfl, upd_other y3 22 19 [] rfl]; exact h3.2.2.2.2.2.1
      have v21 : upd (upd (upd y3 22 []) 17 (tr k)) 18 (false :: upd (upd y3 22 []) 17 (tr k) 18) 21 = [] := by
        rw [upd_other _ 18 21 _ rfl, upd_other _ 17 21 _ rfl, upd_other y3 22 21 [] rfl]; exact h3.2.2.2.2.2.2.1
      have vb : forall i, upd (upd (upd y3 22 []) 17 (tr k)) 18 (false :: upd (upd y3 22 []) 17 (tr k) 18) (i + 32) = [] := by
        intro i
        rw [upd_other _ 18 _ _ (hi_lt 18 i (lt32 18 rfl)), upd_other _ 17 _ _ (hi_lt 17 i (lt32 17 rfl)),
          upd_other y3 22 _ [] (hi_lt 22 i (lt32 22 rfl))]
        exact h3.2.2.2.2.2.2.2.2.1 i
      cases calld_run prog _ D eD L hD lp.c2 k (p ++ [false]) z _ v17 v18 v19 v21 vb with
      | intro Nc hc =>
      cases hc with
      | intro y4 h4 =>
      have hmS : k + (p ++ [false]).length + z.length <= S := by
        rw [len_snoc]
        refine Nat.le_trans (Nat.add_le_add_right (Nat.le_of_eq ?_) _) (Nat.le_trans (Nat.add_le_add_right hm _) hS)
        rw [Nat.add_comm k, Nat.add_assoc, Nat.add_comm 1 k]
      have hNc := calld_bnd D eD k (p ++ [false]) z S hmS Nc h4.1
      have sc : Runs prog Nc (o + ((callP D).length + 13))
          (upd (upd (upd y3 22 []) 17 (tr k)) 18 (false :: upd (upd y3 22 []) 17 (tr k) 18)) (o + ((callP D).length + (callP D).length + 13)) y4 := by
        have e := h4.2.1
        rw [exit_eq, Nat.add_assoc, Nat.add_right_comm (callP D).length 13 (callP D).length] at e
        exact e
      have s4 := runs_seq prog (Nh + 1 + 1 + 1) Nc o _ _ x _ y4
        (runs_seq prog (Nh + 1 + 1) 1 o _ _ x _ _ (runs_seq prog (Nh + 1) 1 o _ _ x _ _
          (runs_seq prog Nh 1 o _ _ x y3 _ h3.2.1 s1) s2) s3) sc
      have q22 : y4 22 = L (enc z (enc (p ++ [false]) (tr k))) :: [] := by
        rw [h4.2.2.1, upd_other _ 18 22 _ rfl, upd_other _ 17 22 _ rfl, upd_same]
      -- registers of y4 that the next round needs
      have y23 : y4 23 = [] := by
        rw [h4.2.2.2.2.2.2.2.2 23 (lt32 23 rfl) rfl rfl rfl rfl rfl, upd_other _ 18 23 _ rfl,
          upd_other _ 17 23 _ rfl, upd_other y3 22 23 [] rfl]
        exact h3.2.2.2.2.2.2.2.1
      have frY4 : Fr y4 x := by
        intro i hi a b c d e g
        rw [h4.2.2.2.2.2.2.2.2 i hi a b c d e, upd_other _ 18 i _ b, upd_other _ 17 i _ a, upd_other y3 22 i [] e]
        exact h3.2.2.2.2.2.2.2.2.2 i hi a b c d e g
      -- the invariant gives a nonempty extension
      cases hG with
      | intro s0 hs0 =>
      cases s0 with
      | nil =>
        rw [app_nil''] at hs0
        have hy : L (enc z (enc p (tr 0))) = true :=
          hL1 p 0 (Exists.intro [] (And.intro (Nat.le_refl 0) (by rw [app_nil'']; exact hs0.2)))
        rw [hq0] at hy
        exact Bool.noConfusion hy
      | cons b s' =>
      have hs' : s'.length <= k := Nat.le_of_succ_le_succ hs0.1
      have hlen : (p ++ [false]).length + k <= m := by
        rw [len_snoc, Nat.add_assoc, Nat.add_comm 1 k]; exact hm
      have hlen' : (p ++ [true]).length + k <= m := by
        rw [len_snoc, Nat.add_assoc, Nat.add_comm 1 k]; exact hm
      cases hq1 : L (enc z (enc (p ++ [false]) (tr k))) with
      | true =>
        rw [hq1] at q22
        have s5 := run1_pop_cons prog _ 22 _ _ _ lp.b0 y4 true [] q22
        have s := runs_seq prog _ 1 o _ (o + 0) x y4 _ s4 s5
        have st' : St2 (upd y4 22 []) k (p ++ [false]) z := by
          refine St2.mk ?_ ?_ ?_ ?_ (upd_same y4 22 []) ?_ ?_
          · rw [upd_other y4 22 17 [] rfl]; exact h4.2.2.2.1
          · rw [upd_other y4 22 18 [] rfl]; exact h4.2.2.2.2.1
          · rw [upd_other y4 22 19 [] rfl]; exact h4.2.2.2.2.2.1
          · rw [upd_other y4 22 21 [] rfl]; exact h4.2.2.2.2.2.2.1
          · rw [upd_other y4 22 23 [] rfl]; exact y23
          · intro i; rw [upd_other y4 22 (i + 32) [] (hi_lt 22 i (lt32 22 rfl))]; exact h4.2.2.2.2.2.2.2.1 i
        cases ih (p ++ [false]) (upd y4 22 []) hlen st' (hL2 _ _ hq1) with
        | intro N hN =>
        cases hN with
        | intro y hy =>
        cases hy with
        | intro p' hp' =>
        have s' := runs_seq prog _ N o o _ x _ y s hp'.2.1
        refine Exists.intro _ (Exists.intro y (Exists.intro p' (And.intro ?_ (And.intro s' (And.intro hp'.2.2.1
          (And.intro hp'.2.2.2.1 (And.intro hp'.2.2.2.2.1 (And.intro hp'.2.2.2.2.2.1 (And.intro hp'.2.2.2.2.2.2.1 ?_)))))))))
        · rw [Nat.succ_mul (k + 1), Nat.add_comm ((k + 1) * It D eD m S) (It D eD m S)]
          exact Nat.add_le_add (it_le1 _ _ _ _ hNh hNc) hp'.1
        · intro i hi a b c d e g
          rw [hp'.2.2.2.2.2.2.2 i hi a b c d e g, upd_other y4 22 i [] e]
          exact frY4 i hi a b c d e g
      | false =>
        rw [hq1] at q22
        have s5 := run1_pop_cons prog _ 22 _ _ _ lp.b0 y4 false [] q22
        have r18 : upd y4 22 [] 18 = false :: revApp p [] := by
          rw [upd_other y4 22 18 [] rfl, h4.2.2.2.2.1, revApp_snoc]
        have s6 := run1_pop_cons prog _ 18 _ _ _ lp.b1 (upd y4 22 []) false (revApp p []) r18
        have s7 := run1_push prog _ 18 true lp.b2 (upd (upd y4 22 []) 18 (revApp p []))
        have s8 := run1_jmp prog _ (o + 0) lp.b3
          (upd (upd (upd y4 22 []) 18 (revApp p [])) 18 (true :: upd (upd y4 22 []) 18 (revApp p []) 18))
        have s := runs_seq prog _ 1 o _ (o + 0) x _ _ (runs_seq prog _ 1 o _ _ x _ _
          (runs_seq prog _ 1 o _ _ x _ _ (runs_seq prog _ 1 o _ _ x y4 _ s4 s5) s6) s7) s8
        -- the bit is true
        have hb : b = true := by
          cases b with
          | true => rfl
          | false =>
            have hy := hL1 (p ++ [false]) k (Exists.intro s' (And.intro hs' (by rw [app_snoc_assoc]; exact hs0.2)))
            rw [hq1] at hy
            exact Bool.noConfusion hy
        rw [hb] at hs0
        have w : forall i, Nat.beq i 18 = false -> Nat.beq i 22 = false ->
            upd (upd (upd y4 22 []) 18 (revApp p [])) 18 (true :: upd (upd y4 22 []) 18 (revApp p []) 18) i = y4 i := by
          intro i a e
          rw [upd_other _ 18 i _ a, upd_other _ 18 i _ a, upd_other y4 22 i [] e]
        have st' : St2 (upd (upd (upd y4 22 []) 18 (revApp p [])) 18 (true :: upd (upd y4 22 []) 18 (revApp p []) 18))
            k (p ++ [true]) z := by
          refine St2.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [w 17 rfl rfl]; exact h4.2.2.2.1
          · rw [upd_same, upd_same, revApp_snoc]
          · rw [w 19 rfl rfl]; exact h4.2.2.2.2.2.1
          · rw [w 21 rfl rfl]; exact h4.2.2.2.2.2.2.1
          · rw [upd_other _ 18 22 _ rfl, upd_other _ 18 22 _ rfl, upd_same]
          · rw [w 23 rfl rfl]; exact y23
          · intro i
            rw [w (i + 32) (hi_lt 18 i (lt32 18 rfl)) (hi_lt 22 i (lt32 22 rfl))]
            exact h4.2.2.2.2.2.2.2.1 i
        cases ih (p ++ [true]) _ hlen' st'
          (Exists.intro s' (And.intro hs' (by rw [app_snoc_assoc]; exact hs0.2))) with
        | intro N hN =>
        cases hN with
        | intro y hy =>
        cases hy with
        | intro p' hp' =>
        have s' := runs_seq prog _ N o o _ x _ y s hp'.2.1
        refine Exists.intro _ (Exists.intro y (Exists.intro p' (And.intro ?_ (And.intro s' (And.intro hp'.2.2.1
          (And.intro hp'.2.2.2.1 (And.intro hp'.2.2.2.2.1 (And.intro hp'.2.2.2.2.2.1 (And.intro hp'.2.2.2.2.2.2.1 ?_)))))))))
        · rw [Nat.succ_mul (k + 1), Nat.add_comm ((k + 1) * It D eD m S) (It D eD m S)]
          exact Nat.add_le_add (it_le _ _ _ _ hNh hNc) hp'.1
        · intro i hi a b c d e g
          rw [hp'.2.2.2.2.2.2.2 i hi a b c d e g, w i b e]
          exact frY4 i hi a b c d e g

end Found.Pnp84

#print axioms Found.Pnp84.app_snoc_assoc
#print axioms Found.Pnp84.len_snoc
#print axioms Found.Pnp84.it_le
#print axioms Found.Pnp84.it_le1
#print axioms Found.Pnp84.it_le0
#print axioms Found.Pnp84.k_le
#print axioms Found.Pnp84.head_le
#print axioms Found.Pnp84.loop2_run
