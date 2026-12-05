/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 212. found/Pnp212 -- formulas in negation normal form and restrictions with
  constant propagation (tools for Subbotovskaya's shrinkage, O1 route).

    * G: literals, constants, and, or; evG, lv (number of literal leaves);
    * nnf: De Morgan formulas (Pnp1.Fm) to G, with ev_nnf and lv_nnf (lv <= gates + 1);
    * mkAnd, mkOr: the gates that absorb constants (ev_mkAnd, ev_mkOr, lv_mkAnd, lv_mkOr);
    * rst i c: set variable i to c and propagate constants (ev_rst, lv_rst: the leaves of
      variable i disappear, lv (rst i c F) + cnt i F <= lv F);
    * men: the variables that occur; men_rst: rst i c F has no i and no new variable.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp211

namespace Found.Pnp212

open Found.Pnp1 (Fm ev gates)
open Found.Owf2 (bv)
open Found.Pnp211 (gates_two)

inductive G where
  | lit : Nat -> Bool -> G
  | cst : Bool -> G
  | and : G -> G -> G
  | or : G -> G -> G

def litv (a : Nat -> Bool) (j : Nat) (b : Bool) : Bool := cond b (a j) (!(a j))

def evG (a : Nat -> Bool) : G -> Bool
  | .lit j b => litv a j b
  | .cst b => b
  | .and A B => evG a A && evG a B
  | .or A B => evG a A || evG a B

def lv : G -> Nat
  | .lit _ _ => 1
  | .cst _ => 0
  | .and A B => lv A + lv B
  | .or A B => lv A + lv B

/-! ## Negation normal form -/

def nnf : Bool -> Fm -> G
  | p, .var i => .lit i p
  | p, .cst c => .cst (cond p c (!c))
  | p, .neg f => nnf (!p) f
  | p, .and f g => cond p (.and (nnf true f) (nnf true g)) (.or (nnf false f) (nnf false g))
  | p, .or f g => cond p (.or (nnf true f) (nnf true g)) (.and (nnf false f) (nnf false g))

theorem ev_nnf (a : Nat -> Bool) : forall (F : Fm) (p : Bool), evG a (nnf p F) = cond p (ev a F) (!(ev a F))
  | .var i, p => rfl
  | .cst c, p => rfl
  | .neg f, p => by
    show evG a (nnf (!p) f) = cond p (!(ev a f)) (!!(ev a f))
    rw [ev_nnf a f (!p)]
    cases p <;> cases ev a f <;> rfl
  | .and f g, p => by
    cases p with
    | true =>
      show (evG a (nnf true f) && evG a (nnf true g)) = (ev a f && ev a g)
      rw [ev_nnf a f true, ev_nnf a g true]; rfl
    | false =>
      show (evG a (nnf false f) || evG a (nnf false g)) = !(ev a f && ev a g)
      rw [ev_nnf a f false, ev_nnf a g false]
      cases ev a f <;> cases ev a g <;> rfl
  | .or f g, p => by
    cases p with
    | true =>
      show (evG a (nnf true f) || evG a (nnf true g)) = (ev a f || ev a g)
      rw [ev_nnf a f true, ev_nnf a g true]; rfl
    | false =>
      show (evG a (nnf false f) && evG a (nnf false g)) = !(ev a f || ev a g)
      rw [ev_nnf a f false, ev_nnf a g false]
      cases ev a f <;> cases ev a g <;> rfl

theorem lv_nnf : forall (F : Fm) (p : Bool), lv (nnf p F) <= gates F + 1
  | .var _, _ => Nat.le_refl 1
  | .cst _, _ => Nat.zero_le 1
  | .neg f, p => lv_nnf f (!p)
  | .and f g, p => by
    show _ <= gates f + gates g + 1 + 1
    rw [gates_two, Nat.add_comm (gates g + 1)]
    cases p with
    | true => exact Nat.add_le_add (lv_nnf f true) (lv_nnf g true)
    | false => exact Nat.add_le_add (lv_nnf f false) (lv_nnf g false)
  | .or f g, p => by
    show _ <= gates f + gates g + 1 + 1
    rw [gates_two, Nat.add_comm (gates g + 1)]
    cases p with
    | true => exact Nat.add_le_add (lv_nnf f true) (lv_nnf g true)
    | false => exact Nat.add_le_add (lv_nnf f false) (lv_nnf g false)

/-! ## Gates that absorb constants -/

def isC : G -> Option Bool
  | .lit _ _ => none
  | .cst b => some b
  | .and _ _ => none
  | .or _ _ => none

def mkAnd (A B : G) : G :=
  match isC A with
  | some b => cond b B (.cst false)
  | none =>
    match isC B with
    | some b => cond b A (.cst false)
    | none => .and A B

def mkOr (A B : G) : G :=
  match isC A with
  | some b => cond b (.cst true) B
  | none =>
    match isC B with
    | some b => cond b (.cst true) A
    | none => .or A B

theorem isC_some : forall (A : G) (b : Bool), isC A = some b -> A = .cst b
  | .lit _ _, _, h => by cases h
  | .cst c, b, h => by
    have e : c = b := Option.some.inj h
    rw [e]
  | .and _ _, _, h => by cases h
  | .or _ _, _, h => by cases h

theorem ev_mkAnd (a : Nat -> Bool) (A B : G) : evG a (mkAnd A B) = (evG a A && evG a B) := by
  unfold mkAnd
  cases hA : isC A with
  | some b =>
    rw [isC_some A b hA]
    cases b <;> rfl
  | none =>
    cases hB : isC B with
    | some b =>
      rw [isC_some B b hB]
      cases b with
      | false => show false = (evG a A && false); cases evG a A <;> rfl
      | true => show evG a A = (evG a A && true); cases evG a A <;> rfl
    | none => rfl

theorem ev_mkOr (a : Nat -> Bool) (A B : G) : evG a (mkOr A B) = (evG a A || evG a B) := by
  unfold mkOr
  cases hA : isC A with
  | some b =>
    rw [isC_some A b hA]
    cases b <;> rfl
  | none =>
    cases hB : isC B with
    | some b =>
      rw [isC_some B b hB]
      cases b with
      | false => show evG a A = (evG a A || false); cases evG a A <;> rfl
      | true => show true = (evG a A || true); cases evG a A <;> rfl
    | none => rfl

theorem lv_cond (b : Bool) (X Y : G) (k : Nat) (hX : lv X <= k) (hY : lv Y <= k) : lv (cond b X Y) <= k := by
  cases b
  · exact hY
  · exact hX

theorem lv_mkAnd (A B : G) : lv (mkAnd A B) <= lv A + lv B := by
  unfold mkAnd
  cases hA : isC A with
  | some b =>
    rw [isC_some A b hA]
    exact lv_cond b B (.cst false) _ (Nat.le_of_eq (Nat.zero_add _).symm) (Nat.zero_le _)
  | none =>
    cases hB : isC B with
    | some b =>
      rw [isC_some B b hB]
      exact lv_cond b A (.cst false) _ (Nat.le_refl _) (Nat.zero_le _)
    | none => exact Nat.le_refl _

theorem lv_mkOr (A B : G) : lv (mkOr A B) <= lv A + lv B := by
  unfold mkOr
  cases hA : isC A with
  | some b =>
    rw [isC_some A b hA]
    exact lv_cond b (.cst true) B _ (Nat.zero_le _) (Nat.le_of_eq (Nat.zero_add _).symm)
  | none =>
    cases hB : isC B with
    | some b =>
      rw [isC_some B b hB]
      exact lv_cond b (.cst true) A _ (Nat.zero_le _) (Nat.le_refl _)
    | none => exact Nat.le_refl _

/-! ## Restrictions -/

def rst (i : Nat) (c : Bool) : G -> G
  | .lit j b => cond (Nat.beq j i) (.cst (cond b c (!c))) (.lit j b)
  | .cst b => .cst b
  | .and A B => mkAnd (rst i c A) (rst i c B)
  | .or A B => mkOr (rst i c A) (rst i c B)

def cnt (i : Nat) : G -> Nat
  | .lit j _ => bv (Nat.beq j i)
  | .cst _ => 0
  | .and A B => cnt i A + cnt i B
  | .or A B => cnt i A + cnt i B

def men (i : Nat) : G -> Bool
  | .lit j _ => Nat.beq j i
  | .cst _ => false
  | .and A B => men i A || men i B
  | .or A B => men i A || men i B

theorem ev_rst (a : Nat -> Bool) (i : Nat) (c : Bool) (h : a i = c) : forall F : G, evG a (rst i c F) = evG a F
  | .lit j b => by
    show evG a (cond (Nat.beq j i) (.cst (cond b c (!c))) (.lit j b)) = litv a j b
    cases e : Nat.beq j i with
    | false => rfl
    | true =>
      rw [Found.Pnp2.beq_eq j i e]
      show cond b c (!c) = cond b (a i) (!(a i))
      rw [h]
  | .cst _ => rfl
  | .and A B => by
    show evG a (mkAnd _ _) = _
    rw [ev_mkAnd, ev_rst a i c h A, ev_rst a i c h B]; rfl
  | .or A B => by
    show evG a (mkOr _ _) = _
    rw [ev_mkOr, ev_rst a i c h A, ev_rst a i c h B]; rfl

theorem add4 (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [Nat.add_assoc a b (c + d), Nat.add_assoc a c (b + d), Nat.add_left_comm b c d]

theorem lv_rst (i : Nat) (c : Bool) : forall F : G, lv (rst i c F) + cnt i F <= lv F
  | .lit j b => by
    show lv (cond (Nat.beq j i) (.cst (cond b c (!c))) (.lit j b)) + bv (Nat.beq j i) <= 1
    cases Nat.beq j i <;> exact Nat.le_refl _
  | .cst _ => Nat.le_refl 0
  | .and A B => by
    show lv (mkAnd _ _) + (cnt i A + cnt i B) <= lv A + lv B
    refine Nat.le_trans (Nat.add_le_add_right (lv_mkAnd _ _) _) ?_
    rw [add4]
    exact Nat.add_le_add (lv_rst i c A) (lv_rst i c B)
  | .or A B => by
    show lv (mkOr _ _) + (cnt i A + cnt i B) <= lv A + lv B
    refine Nat.le_trans (Nat.add_le_add_right (lv_mkOr _ _) _) ?_
    rw [add4]
    exact Nat.add_le_add (lv_rst i c A) (lv_rst i c B)

theorem lv_rst_le (i : Nat) (c : Bool) (F : G) : lv (rst i c F) <= lv F :=
  Nat.le_trans (Nat.le_add_right _ _) (lv_rst i c F)

theorem or_true_cases (a b : Bool) (h : (a || b) = true) : a = true \/ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

theorem men_cond (j : Nat) (b : Bool) (X Y : G) (P : Prop) (hX : men j X = true -> P) (hY : men j Y = true -> P) :
    men j (cond b X Y) = true -> P := by
  cases b
  · exact hY
  · exact hX

theorem men_mkAnd (j : Nat) (A B : G) (h : men j (mkAnd A B) = true) : men j A = true \/ men j B = true := by
  unfold mkAnd at h
  cases hA : isC A with
  | some b =>
    rw [hA] at h
    exact men_cond j b B (.cst false) _ (fun t => Or.inr t) (fun t => Bool.noConfusion t) h
  | none =>
    rw [hA] at h
    cases hB : isC B with
    | some b =>
      rw [hB] at h
      exact men_cond j b A (.cst false) _ (fun t => Or.inl t) (fun t => Bool.noConfusion t) h
    | none =>
      rw [hB] at h
      exact or_true_cases _ _ h

theorem men_mkOr (j : Nat) (A B : G) (h : men j (mkOr A B) = true) : men j A = true \/ men j B = true := by
  unfold mkOr at h
  cases hA : isC A with
  | some b =>
    rw [hA] at h
    exact men_cond j b (.cst true) B _ (fun t => Bool.noConfusion t) (fun t => Or.inr t) h
  | none =>
    rw [hA] at h
    cases hB : isC B with
    | some b =>
      rw [hB] at h
      exact men_cond j b (.cst true) A _ (fun t => Bool.noConfusion t) (fun t => Or.inl t) h
    | none =>
      rw [hB] at h
      exact or_true_cases _ _ h

theorem or_intro_l (a b : Bool) (h : a = true) : (a || b) = true := by rw [h]; rfl

theorem or_intro_r (a b : Bool) (h : b = true) : (a || b) = true := by
  cases a
  · exact h
  · rfl

/-- After rst i c, the variable j occurs only if it occurred before and differs from i. -/
theorem men_rst (i j : Nat) (c : Bool) : forall F : G, men j (rst i c F) = true ->
    men j F = true /\ (j = i -> False)
  | .lit k b, h => by
    have h' : men j (cond (Nat.beq k i) (.cst (cond b c (!c))) (.lit k b)) = true := h
    cases e : Nat.beq k i with
    | true => rw [e] at h'; exact Bool.noConfusion h'
    | false =>
      rw [e] at h'
      refine And.intro h' (fun ji => ?_)
      have kj : k = j := Found.Pnp2.beq_eq k j h'
      rw [kj, ji, beq_self i] at e
      exact Bool.noConfusion e
  | .cst _, h => Bool.noConfusion h
  | .and A B, h => by
    cases men_mkAnd j _ _ h with
    | inl hA =>
      have r := men_rst i j c A hA
      exact And.intro (or_intro_l _ _ r.1) r.2
    | inr hB =>
      have r := men_rst i j c B hB
      exact And.intro (or_intro_r _ _ r.1) r.2
  | .or A B, h => by
    cases men_mkOr j _ _ h with
    | inl hA =>
      have r := men_rst i j c A hA
      exact And.intro (or_intro_l _ _ r.1) r.2
    | inr hB =>
      have r := men_rst i j c B hB
      exact And.intro (or_intro_r _ _ r.1) r.2
where
  beq_self : forall n : Nat, Nat.beq n n = true
    | 0 => rfl
    | n + 1 => beq_self n

/-- A formula without the variable i: cnt i F = 0. -/
theorem cnt_zero (i : Nat) : forall F : G, men i F = false -> cnt i F = 0
  | .lit j _, h => by
    show bv (Nat.beq j i) = 0
    rw [show Nat.beq j i = false from h]; rfl
  | .cst _, _ => rfl
  | .and A B, h => by
    show cnt i A + cnt i B = 0
    cases hA : men i A with
    | true => rw [show men i (.and A B) = (men i A || men i B) from rfl, hA] at h; exact Bool.noConfusion h
    | false =>
      have hB : men i B = false := by rw [show men i (.and A B) = (men i A || men i B) from rfl, hA] at h; exact h
      rw [cnt_zero i A hA, cnt_zero i B hB]
  | .or A B, h => by
    show cnt i A + cnt i B = 0
    cases hA : men i A with
    | true => rw [show men i (.or A B) = (men i A || men i B) from rfl, hA] at h; exact Bool.noConfusion h
    | false =>
      have hB : men i B = false := by rw [show men i (.or A B) = (men i A || men i B) from rfl, hA] at h; exact h
      rw [cnt_zero i A hA, cnt_zero i B hB]

end Found.Pnp212

#print axioms Found.Pnp212.ev_nnf
#print axioms Found.Pnp212.lv_nnf
#print axioms Found.Pnp212.ev_mkAnd
#print axioms Found.Pnp212.ev_mkOr
#print axioms Found.Pnp212.lv_mkAnd
#print axioms Found.Pnp212.lv_mkOr
#print axioms Found.Pnp212.ev_rst
#print axioms Found.Pnp212.lv_rst
#print axioms Found.Pnp212.lv_rst_le
#print axioms Found.Pnp212.men_mkAnd
#print axioms Found.Pnp212.men_mkOr
#print axioms Found.Pnp212.men_rst
#print axioms Found.Pnp212.cnt_zero
