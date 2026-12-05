/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 235. found/Pnp235 -- Spira's balancing, part 2 (O1 route; formula size and depth).

    * negG, dG, mx: De Morgan negation, depth;
    * clean_small: a clean form with at most one leaf has depth 0;
    * balance: if 2^j L <= 3^j for the leaf count L of F, some form of depth at most 2 j computes
      the same function (F = (G and F[G:=1]) or (not G and F[G:=0]) at the middle subformula G);
    * spira: every formula of Pnp1 with gates F + 1 <= (3/2)^j has an equivalent of depth 2 j,
      i.e. depth O(log size).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp234

namespace Found.Pnp235

open Found.Pnp1 (Fm ev gates)
open Found.Pnp212 (G evG lv isC nnf ev_nnf lv_nnf)
open Found.Pnp213 (Cl cl sz cl_ev cl_lv cl_clean)
open Found.Pnp215 (add_cancel_r)
open Found.Pnp234 (subAt rep ev_rep lv_rep middle)

def negG : G -> G
  | .lit j b => .lit j (!b)
  | .cst c => .cst (!c)
  | .and A B => .or (negG A) (negG B)
  | .or A B => .and (negG A) (negG B)

def mx (a b : Nat) : Nat := cond (Nat.ble a b) b a

def dG : G -> Nat
  | .lit _ _ => 0
  | .cst _ => 0
  | .and A B => mx (dG A) (dG B) + 1
  | .or A B => mx (dG A) (dG B) + 1

theorem ev_negG (a : Nat -> Bool) : forall F : G, evG a (negG F) = !(evG a F)
  | .lit j b => by
    show cond (!b) (a j) (!(a j)) = !(cond b (a j) (!(a j)))
    cases b <;> cases a j <;> rfl
  | .cst _ => rfl
  | .and A B => by
    show (evG a (negG A) || evG a (negG B)) = !(evG a A && evG a B)
    rw [ev_negG a A, ev_negG a B]
    cases evG a A <;> cases evG a B <;> rfl
  | .or A B => by
    show (evG a (negG A) && evG a (negG B)) = !(evG a A || evG a B)
    rw [ev_negG a A, ev_negG a B]
    cases evG a A <;> cases evG a B <;> rfl

theorem dG_neg : forall F : G, dG (negG F) = dG F
  | .lit _ _ => rfl
  | .cst _ => rfl
  | .and A B => by
    show mx (dG (negG A)) (dG (negG B)) + 1 = mx (dG A) (dG B) + 1
    rw [dG_neg A, dG_neg B]
  | .or A B => by
    show mx (dG (negG A)) (dG (negG B)) + 1 = mx (dG A) (dG B) + 1
    rw [dG_neg A, dG_neg B]

theorem mx_le (a b c : Nat) (ha : a <= c) (hb : b <= c) : mx a b <= c := by
  show cond (Nat.ble a b) b a <= c
  cases Nat.ble a b
  · exact ha
  · exact hb

theorem nc_pos : forall F : G, Cl F -> isC F = none -> 1 <= lv F
  | .lit _ _, _, _ => Nat.le_refl 1
  | .cst _, _, h => by cases h
  | .and A B, h, _ => by
    have h0 : isC A = none /\ isC B = none /\ Cl A /\ Cl B /\ Found.Pnp213.Sib A B /\ Found.Pnp213.Sib B A := h
    exact Nat.le_trans (nc_pos A h0.2.2.1 h0.1) (Nat.le_add_right _ _)
  | .or A B, h, _ => by
    have h0 : isC A = none /\ isC B = none /\ Cl A /\ Cl B /\ Found.Pnp213.Sib A B /\ Found.Pnp213.Sib B A := h
    exact Nat.le_trans (nc_pos A h0.2.2.1 h0.1) (Nat.le_add_right _ _)

theorem clean_small (F : G) (h : Cl F) (hl : lv F <= 1) : dG F = 0 := by
  cases F with
  | lit _ _ => rfl
  | cst _ => rfl
  | and A B =>
    have h0 : isC A = none /\ isC B = none /\ Cl A /\ Cl B /\ Found.Pnp213.Sib A B /\ Found.Pnp213.Sib B A := h
    have t := Nat.add_le_add (nc_pos A h0.2.2.1 h0.1) (nc_pos B h0.2.2.2.1 h0.2.1)
    exact absurd (Nat.le_trans t hl) (Nat.lt_irrefl 1)
  | or A B =>
    have h0 : isC A = none /\ isC B = none /\ Cl A /\ Cl B /\ Found.Pnp213.Sib A B /\ Found.Pnp213.Sib B A := h
    have t := Nat.add_le_add (nc_pos A h0.2.2.1 h0.1) (nc_pos B h0.2.2.2.1 h0.2.1)
    exact absurd (Nat.le_trans t hl) (Nat.lt_irrefl 1)

theorem small (F : G) (hl : lv F <= 1) (d : Nat) :
    Exists fun F' => (forall a, evG a F' = evG a F) /\ dG F' <= d :=
  Exists.intro (cl (sz F) F) (And.intro (fun a => cl_ev a _ F)
    (by rw [clean_small _ (cl_clean _ F (Nat.le_refl _)) (Nat.le_trans (cl_lv _ F) hl)]; exact Nat.zero_le d))

theorem shrink3 (j s L : Nat) (h3 : 3 * s <= 2 * L) (hj : 2 ^ (j + 1) * L <= 3 ^ (j + 1)) : 2 ^ j * s <= 3 ^ j := by
  have t : 3 * (2 ^ j * s) <= 3 * 3 ^ j := by
    have t1 : 3 * (2 ^ j * s) <= 2 ^ j * (2 * L) := by
      have e : 3 * (2 ^ j * s) = 2 ^ j * (3 * s) := by
        generalize 2 ^ j = P
        lib_nat
      rw [e]
      exact Nat.mul_le_mul_left _ h3
    have e2 : 2 ^ j * (2 * L) = 2 ^ (j + 1) * L := by
      show 2 ^ j * (2 * L) = 2 ^ j * 2 * L
      generalize 2 ^ j = P
      lib_nat
    have e3 : 3 ^ (j + 1) = 3 * 3 ^ j := Nat.mul_comm _ _
    rw [e2] at t1
    rw [e3] at hj
    exact Nat.le_trans t1 hj
  exact Found.Owf10.mul_cancel_le 3 _ _ (Nat.le_of_ble_eq_true rfl) t

/-- Spira's balancing for De Morgan forms. -/
theorem balance : forall (j : Nat) (F : G), 2 ^ j * lv F <= 3 ^ j ->
    Exists fun F' => (forall a, evG a F' = evG a F) /\ dG F' <= 2 * j
  | 0, F, h => small F (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) h) 0
  | j + 1, F, h => by
    cases Nat.lt_or_ge (lv F) 2 with
    | inl l => exact small F (Nat.le_of_lt_succ l) _
    | inr g =>
      cases middle F g with
      | intro p hp =>
        have l1 := lv_rep (.cst true) F p
        have l0 := lv_rep (.cst false) F p
        have hrest : forall c : Bool, 3 * lv (rep F p (.cst c)) <= 2 * lv F := fun c => by
          have l := lv_rep (.cst c) F p
          have e : lv (rep F p (.cst c)) + lv (subAt F p) = lv F := l
          have t : 3 * lv (rep F p (.cst c)) + lv F <= 2 * lv F + lv F := by
            have t1 : 3 * lv (rep F p (.cst c)) + lv F <= 3 * lv (rep F p (.cst c)) + 3 * lv (subAt F p) :=
              Nat.add_le_add_left hp.2 _
            have e2 : 3 * lv (rep F p (.cst c)) + 3 * lv (subAt F p) = 2 * lv F + lv F := by
              rw [← Nat.mul_add, e]
              lib_nat
            exact Nat.le_trans t1 (Nat.le_of_eq e2)
          exact add_cancel_r _ _ _ t
        cases balance j (subAt F p) (shrink3 j _ _ hp.1 h) with
        | intro G1 hG =>
          cases balance j (rep F p (.cst true)) (shrink3 j _ _ (hrest true) h) with
          | intro T1 hT =>
            cases balance j (rep F p (.cst false)) (shrink3 j _ _ (hrest false) h) with
            | intro T0 hT0 =>
              refine Exists.intro (.or (.and G1 T1) (.and (negG G1) T0)) (And.intro (fun a => ?_) ?_)
              · show ((evG a G1 && evG a T1) || (evG a (negG G1) && evG a T0)) = evG a F
                rw [ev_negG, hG.1, hT.1, hT0.1]
                cases e : evG a (subAt F p) with
                | true =>
                  rw [← ev_rep a (.cst true) F p e.symm]
                  cases evG a (rep F p (.cst true)) <;> rfl
                | false =>
                  rw [← ev_rep a (.cst false) F p e.symm]
                  cases evG a (rep F p (.cst false)) <;> rfl
              · show mx (mx (dG G1) (dG T1) + 1) (mx (dG (negG G1)) (dG T0) + 1) + 1 <= 2 * (j + 1)
                rw [dG_neg]
                have b1 : mx (dG G1) (dG T1) + 1 <= 2 * j + 1 := Nat.succ_le_succ (mx_le _ _ _ hG.2 hT.2)
                have b2 : mx (dG G1) (dG T0) + 1 <= 2 * j + 1 := Nat.succ_le_succ (mx_le _ _ _ hG.2 hT0.2)
                exact Nat.succ_le_succ (mx_le _ _ _ b1 b2)

/-- Spira: formulas of size L have equivalent forms of depth 2 log_{3/2} L. -/
theorem spira (F : Fm) (j : Nat) (h : 2 ^ j * (gates F + 1) <= 3 ^ j) :
    Exists fun F' => (forall a, evG a F' = ev a F) /\ dG F' <= 2 * j := by
  cases balance j (nnf true F) (Nat.le_trans (Nat.mul_le_mul_left _ (lv_nnf F true)) h) with
  | intro F' hF => exact Exists.intro F' (And.intro (fun a => (hF.1 a).trans (ev_nnf a F true)) hF.2)

end Found.Pnp235

#print axioms Found.Pnp235.ev_negG
#print axioms Found.Pnp235.clean_small
#print axioms Found.Pnp235.shrink3
#print axioms Found.Pnp235.balance
#print axioms Found.Pnp235.spira
