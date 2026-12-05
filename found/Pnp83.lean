/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece (T330 file series) 83. found/Pnp83 -- the second search loop: its layout and
  its first half (toward search-to-decision on the register machine, open lemma O5rm).

  With C = |callP D|, loop2P D is (offsets from the loop start):
    0: MOVE 17 23 (5)   5: callP D   C + 5: MOVE 23 17 (5)
    C + 10: pop 22 (empty -> E, 0 -> C + 11, 1 -> E)   C + 11: pop 17 (empty -> E, else C + 12)
    C + 12: push 18 false   C + 13: callP D
    C + C + 13: pop 22 (empty -> 0, 0 -> C + C + 14, 1 -> 0)   C + C + 14: pop 18 (-> C + C + 15)
    C + C + 15: push 18 true   C + C + 16: jmp 0          exit E = C + C + 17.
  Register 17 holds k, 18 holds p reversed, 23 is a save register for k. The first half asks
  the decider about (p, 0) with k saved in 23. Proved:
    * lp_frags: where the fragments and glue instructions of loop2P stand;
    * revApp_snoc: revApp (p ++ [b]) [] = b :: revApp p [];
    * head_run: from the loop state St2 at (k, p), the first half ends at o + (C + 10) with
      22 = [L (q p 0)], 17 = tr k again, the rest of the state kept, within
      (3 k + 1) + callB S + (3 k + 1) steps (|p| + |z| <= S).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp82

namespace Found.Pnp83

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd upd_same upd_other nthI revApp move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (appI mapI tr tr_len revApp_tr app_nil'')
open Found.Pnp4 (enc)
open Found.Pnp74 (move_spec lt32 hi_lt mapI_len revApp_len)
open Found.Pnp75 (revApp_nil2)
open Found.Pnp80 (callP nB calld_run)
open Found.Pnp81 (FragAbs fa_frag fa_app_l fa_app_r fa_map fa_ins callB calld_bnd)
open Found.Pnp82 (exit_eq)
open Found.Owf4 (DecRM)

def glueA (C : Nat) : List Ins :=
  [.pop 22 (C + C + 17) (C + 11) (C + C + 17), .pop 17 (C + C + 17) (C + 12) (C + 12), .push 18 false]

def glueB (C : Nat) : List Ins :=
  [.pop 22 0 (C + C + 14) 0, .pop 18 (C + C + 15) (C + C + 15) (C + C + 15), .push 18 true, .jmp 0]

def loop2P (D : List Ins) : List Ins :=
  appI (move 17 23) (appI (mapI (shift 5) (callP D)) (appI (mapI (shift ((callP D).length + 5)) (move 23 17))
    (appI (glueA (callP D).length) (appI (mapI (shift ((callP D).length + 13)) (callP D)) (glueB (callP D).length)))))

/-- Where everything stands, C = |callP D|. -/
structure LpAt (prog : List Ins) (o : Nat) (D : List Ins) : Prop where
  m1 : Frag prog o (move 17 23)
  c1 : Frag prog (o + 5) (callP D)
  m2 : Frag prog (o + ((callP D).length + 5)) (move 23 17)
  a0 : nthI prog (o + ((callP D).length + 10)) =
    some (.pop 22 (o + ((callP D).length + (callP D).length + 17)) (o + ((callP D).length + 11))
      (o + ((callP D).length + (callP D).length + 17)))
  a1 : nthI prog (o + ((callP D).length + 11)) =
    some (.pop 17 (o + ((callP D).length + (callP D).length + 17)) (o + ((callP D).length + 12))
      (o + ((callP D).length + 12)))
  a2 : nthI prog (o + ((callP D).length + 12)) = some (.push 18 false)
  c2 : Frag prog (o + ((callP D).length + 13)) (callP D)
  b0 : nthI prog (o + ((callP D).length + (callP D).length + 13)) =
    some (.pop 22 (o + 0) (o + ((callP D).length + (callP D).length + 14)) (o + 0))
  b1 : nthI prog (o + ((callP D).length + (callP D).length + 14)) =
    some (.pop 18 (o + ((callP D).length + (callP D).length + 15)) (o + ((callP D).length + (callP D).length + 15))
      (o + ((callP D).length + (callP D).length + 15)))
  b2 : nthI prog (o + ((callP D).length + (callP D).length + 15)) = some (.push 18 true)
  b3 : nthI prog (o + ((callP D).length + (callP D).length + 16)) = some (.jmp (o + 0))

theorem fa_base (prog : List Ins) (o b b' : Nat) (R : List Ins) (h : FragAbs prog o b R) (e : b = b') :
    FragAbs prog o b' R := by
  rw [e.symm]; exact h

theorem lp_frags (prog : List Ins) (o : Nat) (D : List Ins) (hf : Frag prog o (loop2P D)) : LpAt prog o D := by
  have fa := fa_frag prog o _ hf
  have r1 := fa_app_r prog o o _ _ fa
  have r2 := fa_app_r prog o _ _ _ r1
  have r2' := fa_base prog o _ (o + ((callP D).length + 5)) _ r2 (by
    show o + 5 + (mapI (shift 5) (callP D)).length = o + ((callP D).length + 5)
    rw [mapI_len, Nat.add_assoc, Nat.add_comm 5 (callP D).length])
  have r3 := fa_app_r prog o _ _ _ r2'
  have r4 := fa_app_r prog o _ _ _ r3
  have r5 := fa_app_r prog o _ _ _ r4
  have r5' := fa_base prog o _ (o + ((callP D).length + (callP D).length + 13)) _ r5 (by
    show o + ((callP D).length + 13) + (mapI (shift ((callP D).length + 13)) (callP D)).length =
      o + ((callP D).length + (callP D).length + 13)
    rw [mapI_len, Nat.add_assoc, Nat.add_right_comm (callP D).length 13 (callP D).length])
  have ga := fa_app_l prog o _ _ _ r4
  exact LpAt.mk
    (fa_app_l prog o o _ _ fa)
    (fa_map prog o (o + 5) 5 _ (fa_app_l prog o _ _ _ r1) rfl)
    (fa_map prog o _ _ _ (fa_app_l prog o _ _ _ r2') rfl)
    (fa_ins prog o _ _ (fa_app_l prog o _ _ _ r3) 0 _ rfl)
    (fa_ins prog o _ _ (fa_app_l prog o _ _ _ r3) 1 _ rfl)
    (fa_ins prog o _ _ (fa_app_l prog o _ _ _ r3) 2 _ rfl)
    (fa_map prog o _ _ _ ga rfl)
    (fa_ins prog o _ _ r5' 0 _ rfl)
    (fa_ins prog o _ _ r5' 1 _ rfl)
    (fa_ins prog o _ _ r5' 2 _ rfl)
    (fa_ins prog o _ _ r5' 3 _ rfl)

theorem revApp_snoc : forall (p : List Bool) (b : Bool) (m : List Bool), revApp (p ++ [b]) m = b :: revApp p m
  | [], _, _ => rfl
  | c :: p, b, m => revApp_snoc p b (c :: m)

/-- The state of the second loop at (k, p). -/
structure St2 (x : Nat -> List Bool) (k : Nat) (p z : List Bool) : Prop where
  r17 : x 17 = tr k
  r18 : x 18 = revApp p []
  r19 : x 19 = revApp z []
  r21 : x 21 = []
  r22 : x 22 = []
  r23 : x 23 = []
  blk : forall i, x (i + 32) = []

/-- The frame: registers below 32 other than 17, 18, 19, 21, 22, 23. -/
def Fr (y x : Nat -> List Bool) : Prop :=
  forall i, i < 32 -> Nat.beq i 17 = false -> Nat.beq i 18 = false -> Nat.beq i 19 = false ->
    Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 23 = false -> y i = x i

theorem head_run (prog : List Ins) (o : Nat) (D : List Ins) (eD : PE) (L : List Bool -> Bool)
    (hD : DecRM D eD L) (lp : LpAt prog o D) (z : List Bool) (S : Nat) (k : Nat) (p : List Bool)
    (hS : p.length + z.length <= S) (x : Nat -> List Bool) (st : St2 x k p z) :
    Exists fun N => Exists fun y => N <= (3 * k + 1) + callB D eD S + (3 * k + 1) /\
      Runs prog N o x (o + ((callP D).length + 10)) y /\ y 22 = L (enc z (enc p (tr 0))) :: [] /\
      y 17 = tr k /\ y 18 = revApp p [] /\ y 19 = revApp z [] /\ y 21 = [] /\ y 23 = [] /\
      (forall i, y (i + 32) = []) /\ Fr y x := by
  cases move_spec prog o 17 23 lp.m1 rfl (tr k) [] x st.r17 st.r23 with
  | intro y1 h1 =>
  have q17 : y1 17 = tr 0 := h1.2.1
  have q18 : y1 18 = revApp p [] := (h1.2.2.2 18 rfl rfl).trans st.r18
  have q19 : y1 19 = revApp z [] := (h1.2.2.2 19 rfl rfl).trans st.r19
  have q21 : y1 21 = [] := (h1.2.2.2 21 rfl rfl).trans st.r21
  have qb : forall i, y1 (i + 32) = [] := fun i =>
    (h1.2.2.2 (i + 32) (hi_lt 17 i (lt32 17 rfl)) (hi_lt 23 i (lt32 23 rfl))).trans (st.blk i)
  cases calld_run prog (o + 5) D eD L hD lp.c1 0 p z y1 q17 q18 q19 q21 qb with
  | intro Nc hc =>
  cases hc with
  | intro y2 h2 =>
  have sc : Runs prog Nc (o + 5) y1 (o + ((callP D).length + 5)) y2 := by
    have e := h2.2.1
    rw [exit_eq, Nat.add_assoc, Nat.add_comm 5 (callP D).length] at e
    exact e
  have q23 : y2 23 = revApp (tr k) [] := (h2.2.2.2.2.2.2.2.2 23 (lt32 23 rfl) rfl rfl rfl rfl rfl).trans h1.2.2.1
  cases move_spec prog (o + ((callP D).length + 5)) 23 17 lp.m2 rfl _ _ y2 q23 h2.2.2.2.1 with
  | intro y3 h3 =>
  have s := runs_seq prog _ _ o (o + ((callP D).length + 5)) (o + ((callP D).length + 10)) x y2 y3
    (runs_seq prog _ Nc o (o + 5) _ x y1 y2 h1.1 sc) h3.1
  have hb := calld_bnd D eD 0 p z S (by rw [Nat.zero_add]; exact hS) Nc h2.1
  refine Exists.intro _ (Exists.intro y3 (And.intro ?_ (And.intro s ?_)))
  · have l1 : (revApp (tr k) []).length = k := by rw [revApp_len, tr_len]; rfl
    rw [tr_len, l1]
    exact Nat.add_le_add (Nat.add_le_add_left hb _) (Nat.le_refl _)
  · refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro h3.2.1 (And.intro ?_ ?_))))))
    · rw [h3.2.2.2 22 rfl rfl, h2.2.2.1, (h1.2.2.2 22 rfl rfl).trans st.r22]
    · rw [h3.2.2.1]; exact revApp_nil2 (tr k)
    · rw [h3.2.2.2 18 rfl rfl]; exact h2.2.2.2.2.1
    · rw [h3.2.2.2 19 rfl rfl]; exact h2.2.2.2.2.2.1
    · rw [h3.2.2.2 21 rfl rfl]; exact h2.2.2.2.2.2.2.1
    · intro i
      rw [h3.2.2.2 (i + 32) (hi_lt 23 i (lt32 23 rfl)) (hi_lt 17 i (lt32 17 rfl))]
      exact h2.2.2.2.2.2.2.2.1 i
    · intro i hi a b c d e g
      rw [h3.2.2.2 i g a, h2.2.2.2.2.2.2.2.2 i hi a b c d e, h1.2.2.2 i a g]

end Found.Pnp83

#print axioms Found.Pnp83.fa_base
#print axioms Found.Pnp83.lp_frags
#print axioms Found.Pnp83.revApp_snoc
#print axioms Found.Pnp83.head_run
