/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 214. found/Pnp214 -- Subbotovskaya's one-variable inequality for clean formulas
  (O1 route).

    * rst_lit_self, cnt_lit_self: restricting a literal of the same variable;
    * kill lemmas: a gate with a literal child of variable i loses everything for one value of
      x_i and keeps at most the other child for the other value;
    * lv_pos: a clean non-constant formula has a leaf;
    * shrink1: for a clean formula F and every variable i,
        lv (F|x_i=0) + lv (F|x_i=1) + 3 cnt_i F <= 2 lv F + [F is a literal of x_i].
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp213

namespace Found.Pnp214

open Found.Owf2 (bv)
open Found.Pnp212 (G evG lv isC mkAnd mkOr rst men cnt lv_mkAnd lv_mkOr lv_rst_le cnt_zero add4)
open Found.Pnp213 (lvarL Sib Cl beq_self)

def litI (i : Nat) : G -> Bool
  | .lit j _ => Nat.beq j i
  | .cst _ => false
  | .and _ _ => false
  | .or _ _ => false

def tri (c : Nat) : Nat := c + c + c

theorem rst_lit_self (i : Nat) (c b : Bool) : rst i c (.lit i b) = .cst (cond b c (!c)) := by
  show cond (Nat.beq i i) (G.cst (cond b c (!c))) (G.lit i b) = _
  rw [beq_self]
  rfl

theorem cnt_lit_self (i : Nat) (b : Bool) : cnt i (.lit i b) = 1 := by
  show bv (Nat.beq i i) = 1
  rw [beq_self]
  rfl

theorem mkAnd_false_r (X : G) : lv (mkAnd X (.cst false)) = 0 := by
  unfold mkAnd
  cases isC X with
  | some y => cases y <;> rfl
  | none => rfl

theorem mkOr_true_r (X : G) : lv (mkOr X (.cst true)) = 0 := by
  unfold mkOr
  cases isC X with
  | some y => cases y <;> rfl
  | none => rfl

theorem cond_nb (b : Bool) : cond b (!b) (!!b) = false := by cases b <;> rfl
theorem cond_bb (b : Bool) : cond b b (!b) = true := by cases b <;> rfl

theorem andL_kill (i : Nat) (b : Bool) (B : G) : lv (rst i (!b) (.and (.lit i b) B)) = 0 := by
  show lv (mkAnd (rst i (!b) (.lit i b)) (rst i (!b) B)) = 0
  rw [rst_lit_self, cond_nb]
  rfl

theorem andL_keep (i : Nat) (b : Bool) (B : G) : lv (rst i b (.and (.lit i b) B)) <= lv B := by
  show lv (mkAnd (rst i b (.lit i b)) (rst i b B)) <= lv B
  rw [rst_lit_self]
  exact Nat.le_trans (lv_mkAnd _ _) (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (lv_rst_le i b B))

theorem andR_kill (i : Nat) (b : Bool) (A : G) : lv (rst i (!b) (.and A (.lit i b))) = 0 := by
  show lv (mkAnd (rst i (!b) A) (rst i (!b) (.lit i b))) = 0
  rw [rst_lit_self, cond_nb]
  exact mkAnd_false_r _

theorem andR_keep (i : Nat) (b : Bool) (A : G) : lv (rst i b (.and A (.lit i b))) <= lv A := by
  show lv (mkAnd (rst i b A) (rst i b (.lit i b))) <= lv A
  rw [rst_lit_self]
  exact Nat.le_trans (lv_mkAnd _ _) (lv_rst_le i b A)

theorem orL_kill (i : Nat) (b : Bool) (B : G) : lv (rst i b (.or (.lit i b) B)) = 0 := by
  show lv (mkOr (rst i b (.lit i b)) (rst i b B)) = 0
  rw [rst_lit_self, cond_bb]
  rfl

theorem orL_keep (i : Nat) (b : Bool) (B : G) : lv (rst i (!b) (.or (.lit i b) B)) <= lv B := by
  show lv (mkOr (rst i (!b) (.lit i b)) (rst i (!b) B)) <= lv B
  rw [rst_lit_self]
  exact Nat.le_trans (lv_mkOr _ _) (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (lv_rst_le i (!b) B))

theorem orR_kill (i : Nat) (b : Bool) (A : G) : lv (rst i b (.or A (.lit i b))) = 0 := by
  show lv (mkOr (rst i b A) (rst i b (.lit i b))) = 0
  rw [rst_lit_self, cond_bb]
  exact mkOr_true_r _

theorem orR_keep (i : Nat) (b : Bool) (A : G) : lv (rst i (!b) (.or A (.lit i b))) <= lv A := by
  show lv (mkOr (rst i (!b) A) (rst i (!b) (.lit i b))) <= lv A
  rw [rst_lit_self]
  exact Nat.le_trans (lv_mkOr _ _) (lv_rst_le i (!b) A)

theorem sum_kill_nb (b : Bool) (f : Bool -> Nat) (L : Nat) (h0 : f (!b) = 0) (h1 : f b <= L) :
    f false + f true <= L := by
  cases b with
  | false =>
    have h0' : f true = 0 := h0
    rw [h0']
    exact h1
  | true =>
    have h0' : f false = 0 := h0
    rw [h0']
    exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) h1

theorem sum_kill_b (b : Bool) (f : Bool -> Nat) (L : Nat) (h0 : f b = 0) (h1 : f (!b) <= L) :
    f false + f true <= L := by
  cases b with
  | false =>
    rw [h0]
    exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) h1
  | true =>
    rw [h0]
    exact h1

theorem litI_some (i : Nat) : forall A : G, litI i A = true -> Exists fun b => A = .lit i b
  | .lit j b, h => Exists.intro b (by rw [Found.Pnp2.beq_eq j i h])
  | .cst _, h => Bool.noConfusion h
  | .and _ _, h => Bool.noConfusion h
  | .or _ _, h => Bool.noConfusion h

theorem lv_pos : forall X : G, Cl X -> isC X = none -> 1 <= lv X
  | .lit _ _, _, _ => Nat.le_refl 1
  | .cst _, _, h => by cases h
  | .and A B, hC, _ => by
    have h' : isC A = none /\ isC B = none /\ Cl A /\ Cl B /\ Sib A B /\ Sib B A := hC
    exact Nat.le_trans (lv_pos A h'.2.2.1 h'.1) (Nat.le_add_right _ _)
  | .or A B, hC, _ => by
    have h' : isC A = none /\ isC B = none /\ Cl A /\ Cl B /\ Sib A B /\ Sib B A := hC
    exact Nat.le_trans (lv_pos A h'.2.2.1 h'.1) (Nat.le_add_right _ _)

theorem tri_add (x y : Nat) : tri (x + y) = tri x + tri y := by
  show (x + y) + (x + y) + (x + y) = (x + x + x) + (y + y + y)
  rw [add4 x y x y, add4 (x + x) (y + y) x y]

theorem comb3 (x0 x1 y0 y1 cx cy lx ly : Nat) (hx : x0 + x1 + tri cx <= lx + lx)
    (hy : y0 + y1 + tri cy <= ly + ly) : (x0 + y0) + (x1 + y1) + tri (cx + cy) <= (lx + ly) + (lx + ly) := by
  rw [tri_add, add4 x0 y0 x1 y1, add4 (x0 + x1) (y0 + y1) (tri cx) (tri cy), add4 lx ly lx ly]
  exact Nat.add_le_add hx hy

theorem caseA (S L : Nat) (hS : S <= L) (hL : 1 <= L) : S + 3 <= (1 + L) + (1 + L) := by
  cases L with
  | zero => exact absurd hL (Nat.not_succ_le_zero 0)
  | succ l =>
    rw [Nat.add_comm 1 (l + 1)]
    exact Nat.le_trans (Nat.add_le_add_right hS 3) (Nat.add_le_add_right (Nat.le_add_right (l + 1 + 1) l) 2)

theorem caseB (S L : Nat) (hS : S <= L) (hL : 1 <= L) : S + 3 <= (L + 1) + (L + 1) := by
  cases L with
  | zero => exact absurd hL (Nat.not_succ_le_zero 0)
  | succ l =>
    exact Nat.le_trans (Nat.add_le_add_right hS 3) (Nat.add_le_add_right (Nat.le_add_right (l + 1 + 1) l) 2)

theorem men_lit (A B : G) (i : Nat) (b : Bool) (hA : A = .lit i b) (s : Sib A B) : men i B = false := by
  apply s i b
  rw [hA]
  rfl

/-- Subbotovskaya's inequality for one variable. -/
theorem shrink1 (i : Nat) : forall F : G, Cl F ->
    lv (rst i false F) + lv (rst i true F) + tri (cnt i F) <= (lv F + lv F) + bv (litI i F)
  | .lit j b, _ => by
    show lv (cond (Nat.beq j i) (G.cst (cond b false (!false))) (G.lit j b)) +
      lv (cond (Nat.beq j i) (G.cst (cond b true (!true))) (G.lit j b)) + tri (bv (Nat.beq j i)) <=
      (1 + 1) + bv (Nat.beq j i)
    cases Nat.beq j i <;> exact Nat.le_refl _
  | .cst _, _ => Nat.le_refl 0
  | .and A B, hC => by
    have h' : isC A = none /\ isC B = none /\ Cl A /\ Cl B /\ Sib A B /\ Sib B A := hC
    cases hA : litI i A with
    | true =>
      cases litI_some i A hA with
      | intro b hb =>
        have hm : men i B = false := men_lit A B i b hb h'.2.2.2.2.1
        have hS := sum_kill_nb b (fun c => lv (rst i c (G.and A B))) (lv B)
          (by rw [hb]; exact andL_kill i b B) (by rw [hb]; exact andL_keep i b B)
        show lv (rst i false (G.and A B)) + lv (rst i true (G.and A B)) + tri (cnt i A + cnt i B) <=
          (lv A + lv B) + (lv A + lv B)
        rw [cnt_zero i B hm, hb, cnt_lit_self]
        exact caseA _ _ (by rw [← hb]; exact hS) (lv_pos B h'.2.2.2.1 h'.2.1)
    | false =>
      cases hB : litI i B with
      | true =>
        cases litI_some i B hB with
        | intro b hb =>
          have hm : men i A = false := men_lit B A i b hb h'.2.2.2.2.2
          have hS := sum_kill_nb b (fun c => lv (rst i c (G.and A B))) (lv A)
            (by rw [hb]; exact andR_kill i b A) (by rw [hb]; exact andR_keep i b A)
          show lv (rst i false (G.and A B)) + lv (rst i true (G.and A B)) + tri (cnt i A + cnt i B) <=
            (lv A + lv B) + (lv A + lv B)
          rw [cnt_zero i A hm, hb, cnt_lit_self]
          exact caseB _ _ (by rw [← hb]; exact hS) (lv_pos A h'.2.2.1 h'.1)
      | false =>
        have ihA := shrink1 i A h'.2.2.1
        have ihB := shrink1 i B h'.2.2.2.1
        rw [hA] at ihA
        rw [hB] at ihB
        show lv (mkAnd (rst i false A) (rst i false B)) + lv (mkAnd (rst i true A) (rst i true B)) +
          tri (cnt i A + cnt i B) <= (lv A + lv B) + (lv A + lv B)
        exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (lv_mkAnd _ _) (lv_mkAnd _ _)) _)
          (comb3 _ _ _ _ _ _ _ _ ihA ihB)
  | .or A B, hC => by
    have h' : isC A = none /\ isC B = none /\ Cl A /\ Cl B /\ Sib A B /\ Sib B A := hC
    cases hA : litI i A with
    | true =>
      cases litI_some i A hA with
      | intro b hb =>
        have hm : men i B = false := men_lit A B i b hb h'.2.2.2.2.1
        have hS := sum_kill_b b (fun c => lv (rst i c (G.or A B))) (lv B)
          (by rw [hb]; exact orL_kill i b B) (by rw [hb]; exact orL_keep i b B)
        show lv (rst i false (G.or A B)) + lv (rst i true (G.or A B)) + tri (cnt i A + cnt i B) <=
          (lv A + lv B) + (lv A + lv B)
        rw [cnt_zero i B hm, hb, cnt_lit_self]
        exact caseA _ _ (by rw [← hb]; exact hS) (lv_pos B h'.2.2.2.1 h'.2.1)
    | false =>
      cases hB : litI i B with
      | true =>
        cases litI_some i B hB with
        | intro b hb =>
          have hm : men i A = false := men_lit B A i b hb h'.2.2.2.2.2
          have hS := sum_kill_b b (fun c => lv (rst i c (G.or A B))) (lv A)
            (by rw [hb]; exact orR_kill i b A) (by rw [hb]; exact orR_keep i b A)
          show lv (rst i false (G.or A B)) + lv (rst i true (G.or A B)) + tri (cnt i A + cnt i B) <=
            (lv A + lv B) + (lv A + lv B)
          rw [cnt_zero i A hm, hb, cnt_lit_self]
          exact caseB _ _ (by rw [← hb]; exact hS) (lv_pos A h'.2.2.1 h'.1)
      | false =>
        have ihA := shrink1 i A h'.2.2.1
        have ihB := shrink1 i B h'.2.2.2.1
        rw [hA] at ihA
        rw [hB] at ihB
        show lv (mkOr (rst i false A) (rst i false B)) + lv (mkOr (rst i true A) (rst i true B)) +
          tri (cnt i A + cnt i B) <= (lv A + lv B) + (lv A + lv B)
        exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (lv_mkOr _ _) (lv_mkOr _ _)) _)
          (comb3 _ _ _ _ _ _ _ _ ihA ihB)

end Found.Pnp214

#print axioms Found.Pnp214.rst_lit_self
#print axioms Found.Pnp214.andL_kill
#print axioms Found.Pnp214.andR_kill
#print axioms Found.Pnp214.orL_kill
#print axioms Found.Pnp214.orR_kill
#print axioms Found.Pnp214.lv_pos
#print axioms Found.Pnp214.comb3
#print axioms Found.Pnp214.shrink1
