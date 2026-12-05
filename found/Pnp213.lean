/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 213. found/Pnp213 -- clean formulas (Subbotovskaya's normal form, O1 route).

    * lvarL, sz, Sib, Cl: a formula is clean if no gate has a constant child and no gate has
      a literal child whose variable occurs in the other child;
    * gC mk s f A B: assemble a gate; if a child is a literal of variable j, set j in the other
      child to the value s b that leaves the gate depending on that child, and clean it with f;
    * cl k: cleaning with fuel k (cl_ev: same function; cl_lv: no more leaves; cl_men: no new
      variables; cl_sz: no more nodes; cl_clean: clean when the fuel covers the size);
    * clean_exists: every formula has a clean formula with the same function, no more leaves
      and no new variables.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp212

namespace Found.Pnp213

open Found.Pnp212 (G evG lv litv isC mkAnd mkOr rst men isC_some ev_mkAnd ev_mkOr lv_mkAnd lv_mkOr
  ev_rst lv_rst_le men_mkAnd men_mkOr men_rst or_intro_l or_intro_r)

def lvarL : G -> Option (Nat × Bool)
  | .lit j b => some (j, b)
  | .cst _ => none
  | .and _ _ => none
  | .or _ _ => none

def sz : G -> Nat
  | .lit _ _ => 1
  | .cst _ => 1
  | .and A B => sz A + sz B + 1
  | .or A B => sz A + sz B + 1

/-- No literal child of a gate shares its variable with the other child. -/
def Sib (A B : G) : Prop := forall j b, lvarL A = some (j, b) -> men j B = false

def Cl : G -> Prop
  | .lit _ _ => True
  | .cst _ => True
  | .and A B => isC A = none /\ isC B = none /\ Cl A /\ Cl B /\ Sib A B /\ Sib B A
  | .or A B => isC A = none /\ isC B = none /\ Cl A /\ Cl B /\ Sib A B /\ Sib B A

def gC (mk : G -> G -> G) (s : Bool -> Bool) (f : G -> G) (A B : G) : G :=
  match lvarL A with
  | some (j, b) => mk A (f (rst j (s b) B))
  | none =>
    match lvarL B with
    | some (j, b) => mk (f (rst j (s b) A)) B
    | none => mk A B

def cl : Nat -> G -> G
  | 0, F => F
  | _ + 1, .lit j b => .lit j b
  | _ + 1, .cst b => .cst b
  | k + 1, .and A B => gC mkAnd (fun b => b) (cl k) (cl k A) (cl k B)
  | k + 1, .or A B => gC mkOr (fun b => !b) (cl k) (cl k A) (cl k B)

theorem lvarL_some : forall (F : G) (j : Nat) (b : Bool), lvarL F = some (j, b) -> F = .lit j b
  | .lit j' b', j, b, h => by
    have e := Prod.mk.inj (Option.some.inj h)
    rw [e.1, e.2]
  | .cst _, _, _, h => by cases h
  | .and _ _, _, _, h => by cases h
  | .or _ _, _, _, h => by cases h

/-! ## Evaluation -/

theorem and_rst (a : Nat -> Bool) (j : Nat) (b : Bool) (B : G) :
    (evG a (.lit j b) && evG a (rst j b B)) = (evG a (.lit j b) && evG a B) := by
  cases b with
  | true =>
    show (a j && evG a (rst j true B)) = (a j && evG a B)
    cases e : a j with
    | true => rw [ev_rst a j true e]
    | false => rfl
  | false =>
    show (!(a j) && evG a (rst j false B)) = (!(a j) && evG a B)
    cases e : a j with
    | false => rw [ev_rst a j false e]
    | true => rfl

theorem or_rst (a : Nat -> Bool) (j : Nat) (b : Bool) (B : G) :
    (evG a (.lit j b) || evG a (rst j (!b) B)) = (evG a (.lit j b) || evG a B) := by
  cases b with
  | true =>
    show (a j || evG a (rst j false B)) = (a j || evG a B)
    cases e : a j with
    | false => rw [ev_rst a j false e]
    | true => rfl
  | false =>
    show (!(a j) || evG a (rst j true B)) = (!(a j) || evG a B)
    cases e : a j with
    | true => rw [ev_rst a j true e]
    | false => rfl

theorem andc (x y : Bool) : (x && y) = (y && x) := by cases x <;> cases y <;> rfl
theorem orc (x y : Bool) : (x || y) = (y || x) := by cases x <;> cases y <;> rfl

theorem ev_gC_and (a : Nat -> Bool) (f : G -> G) (hf : forall X, evG a (f X) = evG a X) (A B : G) :
    evG a (gC mkAnd (fun b => b) f A B) = (evG a A && evG a B) := by
  unfold gC
  cases h : lvarL A with
  | some p =>
    cases p with
    | mk j b =>
      show evG a (mkAnd A (f (rst j b B))) = _
      rw [ev_mkAnd, hf, lvarL_some A j b h]
      exact and_rst a j b B
  | none =>
    cases h2 : lvarL B with
    | some p =>
      cases p with
      | mk j b =>
        show evG a (mkAnd (f (rst j b A)) B) = _
        rw [ev_mkAnd, hf, lvarL_some B j b h2, andc (evG a (rst j b A)), andc (evG a A)]
        exact and_rst a j b A
    | none => exact ev_mkAnd a A B

theorem ev_gC_or (a : Nat -> Bool) (f : G -> G) (hf : forall X, evG a (f X) = evG a X) (A B : G) :
    evG a (gC mkOr (fun b => !b) f A B) = (evG a A || evG a B) := by
  unfold gC
  cases h : lvarL A with
  | some p =>
    cases p with
    | mk j b =>
      show evG a (mkOr A (f (rst j (!b) B))) = _
      rw [ev_mkOr, hf, lvarL_some A j b h]
      exact or_rst a j b B
  | none =>
    cases h2 : lvarL B with
    | some p =>
      cases p with
      | mk j b =>
        show evG a (mkOr (f (rst j (!b) A)) B) = _
        rw [ev_mkOr, hf, lvarL_some B j b h2, orc (evG a (rst j (!b) A)), orc (evG a A)]
        exact or_rst a j b A
    | none => exact ev_mkOr a A B

theorem cl_ev (a : Nat -> Bool) : forall (k : Nat) (F : G), evG a (cl k F) = evG a F
  | 0, _ => rfl
  | _ + 1, .lit _ _ => rfl
  | _ + 1, .cst _ => rfl
  | k + 1, .and A B => by
    show evG a (gC mkAnd (fun b => b) (cl k) (cl k A) (cl k B)) = (evG a A && evG a B)
    rw [ev_gC_and a (cl k) (cl_ev a k), cl_ev a k A, cl_ev a k B]
  | k + 1, .or A B => by
    show evG a (gC mkOr (fun b => !b) (cl k) (cl k A) (cl k B)) = (evG a A || evG a B)
    rw [ev_gC_or a (cl k) (cl_ev a k), cl_ev a k A, cl_ev a k B]

/-! ## Leaves, variables, size -/

theorem lv_gC (mk : G -> G -> G) (s : Bool -> Bool) (f : G -> G)
    (hmk : forall X Y, lv (mk X Y) <= lv X + lv Y) (hf : forall X, lv (f X) <= lv X) (A B : G) :
    lv (gC mk s f A B) <= lv A + lv B := by
  unfold gC
  cases h : lvarL A with
  | some p =>
    cases p with
    | mk j b =>
      show lv (mk A (f (rst j (s b) B))) <= _
      exact Nat.le_trans (hmk _ _) (Nat.add_le_add_left (Nat.le_trans (hf _) (lv_rst_le _ _ _)) _)
  | none =>
    cases h2 : lvarL B with
    | some p =>
      cases p with
      | mk j b =>
        show lv (mk (f (rst j (s b) A)) B) <= _
        exact Nat.le_trans (hmk _ _) (Nat.add_le_add_right (Nat.le_trans (hf _) (lv_rst_le _ _ _)) _)
    | none => exact hmk A B

theorem cl_lv : forall (k : Nat) (F : G), lv (cl k F) <= lv F
  | 0, _ => Nat.le_refl _
  | _ + 1, .lit _ _ => Nat.le_refl _
  | _ + 1, .cst _ => Nat.le_refl _
  | k + 1, .and A B =>
    Nat.le_trans (lv_gC mkAnd (fun b => b) (cl k) lv_mkAnd (cl_lv k) (cl k A) (cl k B))
      (Nat.add_le_add (cl_lv k A) (cl_lv k B))
  | k + 1, .or A B =>
    Nat.le_trans (lv_gC mkOr (fun b => !b) (cl k) lv_mkOr (cl_lv k) (cl k A) (cl k B))
      (Nat.add_le_add (cl_lv k A) (cl_lv k B))

theorem men_gC (mk : G -> G -> G) (s : Bool -> Bool) (f : G -> G)
    (hmk : forall j X Y, men j (mk X Y) = true -> men j X = true \/ men j Y = true)
    (hf : forall j X, men j (f X) = true -> men j X = true) (A B : G) (j : Nat)
    (h0 : men j (gC mk s f A B) = true) : men j A = true \/ men j B = true := by
  unfold gC at h0
  cases h : lvarL A with
  | some p =>
    cases p with
    | mk i b =>
      rw [h] at h0
      cases hmk j _ _ h0 with
      | inl t => exact Or.inl t
      | inr t => exact Or.inr (men_rst i j (s b) B (hf j _ t)).1
  | none =>
    rw [h] at h0
    cases h2 : lvarL B with
    | some p =>
      cases p with
      | mk i b =>
        rw [h2] at h0
        cases hmk j _ _ h0 with
        | inl t => exact Or.inl (men_rst i j (s b) A (hf j _ t)).1
        | inr t => exact Or.inr t
    | none =>
      rw [h2] at h0
      exact hmk j A B h0

theorem cl_men : forall (k : Nat) (F : G) (j : Nat), men j (cl k F) = true -> men j F = true
  | 0, _, _, h => h
  | _ + 1, .lit _ _, _, h => h
  | _ + 1, .cst _, _, h => h
  | k + 1, .and A B, j, h => by
    cases men_gC mkAnd (fun b => b) (cl k) men_mkAnd (fun j X => cl_men k X j) (cl k A) (cl k B) j h with
    | inl t => exact or_intro_l _ _ (cl_men k A j t)
    | inr t => exact or_intro_r _ _ (cl_men k B j t)
  | k + 1, .or A B, j, h => by
    cases men_gC mkOr (fun b => !b) (cl k) men_mkOr (fun j X => cl_men k X j) (cl k A) (cl k B) j h with
    | inl t => exact or_intro_l _ _ (cl_men k A j t)
    | inr t => exact or_intro_r _ _ (cl_men k B j t)

theorem sz_pos : forall F : G, 1 <= sz F
  | .lit _ _ => Nat.le_refl 1
  | .cst _ => Nat.le_refl 1
  | .and _ _ => Nat.le_add_left 1 _
  | .or _ _ => Nat.le_add_left 1 _

theorem sz_cond (b : Bool) (X Y : G) (k : Nat) (hX : sz X <= k) (hY : sz Y <= k) : sz (cond b X Y) <= k := by
  cases b
  · exact hY
  · exact hX

theorem one_le3 (x y : Nat) : 1 <= x + y + 1 := Nat.le_add_left 1 _

theorem sz_mkAnd (A B : G) : sz (mkAnd A B) <= sz A + sz B + 1 := by
  unfold mkAnd
  cases hA : isC A with
  | some b =>
    exact sz_cond b B (.cst false) _ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1)) (one_le3 _ _)
  | none =>
    cases hB : isC B with
    | some b =>
      exact sz_cond b A (.cst false) _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1)) (one_le3 _ _)
    | none => exact Nat.le_refl _

theorem sz_mkOr (A B : G) : sz (mkOr A B) <= sz A + sz B + 1 := by
  unfold mkOr
  cases hA : isC A with
  | some b =>
    exact sz_cond b (.cst true) B _ (one_le3 _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1))
  | none =>
    cases hB : isC B with
    | some b =>
      exact sz_cond b (.cst true) A _ (one_le3 _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1))
    | none => exact Nat.le_refl _

theorem sz_rst (i : Nat) (c : Bool) : forall F : G, sz (rst i c F) <= sz F
  | .lit j b => by
    show sz (cond (Nat.beq j i) (.cst (cond b c (!c))) (.lit j b)) <= 1
    exact sz_cond _ _ _ 1 (Nat.le_refl 1) (Nat.le_refl 1)
  | .cst _ => Nat.le_refl 1
  | .and A B => Nat.le_trans (sz_mkAnd _ _) (Nat.add_le_add_right (Nat.add_le_add (sz_rst i c A) (sz_rst i c B)) 1)
  | .or A B => Nat.le_trans (sz_mkOr _ _) (Nat.add_le_add_right (Nat.add_le_add (sz_rst i c A) (sz_rst i c B)) 1)

theorem sz_gC (mk : G -> G -> G) (s : Bool -> Bool) (f : G -> G)
    (hmk : forall X Y, sz (mk X Y) <= sz X + sz Y + 1) (hf : forall X, sz (f X) <= sz X) (A B : G) :
    sz (gC mk s f A B) <= sz A + sz B + 1 := by
  unfold gC
  cases h : lvarL A with
  | some p =>
    cases p with
    | mk j b =>
      show sz (mk A (f (rst j (s b) B))) <= _
      exact Nat.le_trans (hmk _ _)
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_trans (hf _) (sz_rst _ _ _)) _) 1)
  | none =>
    cases h2 : lvarL B with
    | some p =>
      cases p with
      | mk j b =>
        show sz (mk (f (rst j (s b) A)) B) <= _
        exact Nat.le_trans (hmk _ _)
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans (hf _) (sz_rst _ _ _)) _) 1)
    | none => exact hmk A B

theorem cl_sz : forall (k : Nat) (F : G), sz (cl k F) <= sz F
  | 0, _ => Nat.le_refl _
  | _ + 1, .lit _ _ => Nat.le_refl _
  | _ + 1, .cst _ => Nat.le_refl _
  | k + 1, .and A B =>
    Nat.le_trans (sz_gC mkAnd (fun b => b) (cl k) sz_mkAnd (cl_sz k) (cl k A) (cl k B))
      (Nat.add_le_add_right (Nat.add_le_add (cl_sz k A) (cl_sz k B)) 1)
  | k + 1, .or A B =>
    Nat.le_trans (sz_gC mkOr (fun b => !b) (cl k) sz_mkOr (cl_sz k) (cl k A) (cl k B))
      (Nat.add_le_add_right (Nat.add_le_add (cl_sz k A) (cl_sz k B)) 1)

/-! ## Cleanliness -/

theorem mkAnd_clean (A B : G) (hA : Cl A) (hB : Cl B) (s1 : Sib A B) (s2 : Sib B A) : Cl (mkAnd A B) := by
  unfold mkAnd
  cases e1 : isC A with
  | some b =>
    show Cl (cond b B (.cst false))
    cases b
    · exact True.intro
    · exact hB
  | none =>
    cases e2 : isC B with
    | some b =>
      show Cl (cond b A (.cst false))
      cases b
      · exact True.intro
      · exact hA
    | none => exact And.intro e1 (And.intro e2 (And.intro hA (And.intro hB (And.intro s1 s2))))

theorem mkOr_clean (A B : G) (hA : Cl A) (hB : Cl B) (s1 : Sib A B) (s2 : Sib B A) : Cl (mkOr A B) := by
  unfold mkOr
  cases e1 : isC A with
  | some b =>
    show Cl (cond b (.cst true) B)
    cases b
    · exact hB
    · exact True.intro
  | none =>
    cases e2 : isC B with
    | some b =>
      show Cl (cond b (.cst true) A)
      cases b
      · exact hA
      · exact True.intro
    | none => exact And.intro e1 (And.intro e2 (And.intro hA (And.intro hB (And.intro s1 s2))))

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem false_of_not_true (x : Bool) (h : x = true -> False) : x = false := by
  cases x
  · rfl
  · exact False.elim (h rfl)

/-- The literal side: X is the literal of j, Y has no j. -/
theorem sib_pair (X Y : G) (j : Nat) (b : Bool) (hX : X = .lit j b) (hY : men j Y = false) :
    Sib X Y /\ Sib Y X := by
  refine And.intro (fun j' b' h => ?_) (fun m b' h => ?_)
  · rw [hX] at h
    have e := Prod.mk.inj (Option.some.inj h)
    rw [← e.1]
    exact hY
  · rw [lvarL_some Y m b' h] at hY
    rw [hX]
    show Nat.beq j m = false
    exact Found.Pnp2.beq_false_of_ne j m (fun jm => by
      rw [jm] at hY
      have t : men m (G.lit m b') = true := beq_self m
      rw [hY] at t
      exact Bool.noConfusion t)

theorem sib_none (X Y : G) (h : lvarL X = none) : Sib X Y := fun j b e => by
  rw [h] at e
  cases e

theorem clean_gC (mk : G -> G -> G) (s : Bool -> Bool) (f : G -> G) (k : Nat)
    (hmk : forall X Y, Cl X -> Cl Y -> Sib X Y -> Sib Y X -> Cl (mk X Y))
    (hfC : forall X, sz X <= k -> Cl (f X))
    (hfM : forall j X, men j (f X) = true -> men j X = true)
    (A B : G) (hA : Cl A) (hB : Cl B) (sA : sz A <= k) (sB : sz B <= k) :
    Cl (gC mk s f A B) := by
  unfold gC
  cases h : lvarL A with
  | some p =>
    cases p with
    | mk j b =>
      show Cl (mk A (f (rst j (s b) B)))
      have hno : men j (f (rst j (s b) B)) = false := false_of_not_true _ (fun t =>
        (men_rst j j (s b) B (hfM j _ t)).2 rfl)
      have sp := sib_pair A (f (rst j (s b) B)) j b (lvarL_some A j b h) hno
      exact hmk _ _ hA (hfC _ (Nat.le_trans (sz_rst _ _ _) sB)) sp.1 sp.2
  | none =>
    cases h2 : lvarL B with
    | some p =>
      cases p with
      | mk j b =>
        show Cl (mk (f (rst j (s b) A)) B)
        have hno : men j (f (rst j (s b) A)) = false := false_of_not_true _ (fun t =>
          (men_rst j j (s b) A (hfM j _ t)).2 rfl)
        have sp := sib_pair B (f (rst j (s b) A)) j b (lvarL_some B j b h2) hno
        exact hmk _ _ (hfC _ (Nat.le_trans (sz_rst _ _ _) sA)) hB sp.2 sp.1
    | none => exact hmk A B hA hB (sib_none A B h) (sib_none B A h2)

theorem cl_clean : forall (k : Nat) (F : G), sz F <= k -> Cl (cl k F)
  | 0, F, h => absurd (Nat.le_trans (sz_pos F) h) (Nat.not_succ_le_zero 0)
  | _ + 1, .lit _ _, _ => True.intro
  | _ + 1, .cst _, _ => True.intro
  | k + 1, .and A B, h => by
    have h' : sz A + sz B <= k := Nat.le_of_succ_le_succ h
    have sA : sz A <= k := Nat.le_trans (Nat.le_add_right _ _) h'
    have sB : sz B <= k := Nat.le_trans (Nat.le_add_left _ _) h'
    exact clean_gC mkAnd (fun b => b) (cl k) k mkAnd_clean (fun X hX => cl_clean k X hX)
      (fun j X t => cl_men k X j t) (cl k A) (cl k B) (cl_clean k A sA) (cl_clean k B sB)
      (Nat.le_trans (cl_sz k A) sA) (Nat.le_trans (cl_sz k B) sB)
  | k + 1, .or A B, h => by
    have h' : sz A + sz B <= k := Nat.le_of_succ_le_succ h
    have sA : sz A <= k := Nat.le_trans (Nat.le_add_right _ _) h'
    have sB : sz B <= k := Nat.le_trans (Nat.le_add_left _ _) h'
    exact clean_gC mkOr (fun b => !b) (cl k) k mkOr_clean (fun X hX => cl_clean k X hX)
      (fun j X t => cl_men k X j t) (cl k A) (cl k B) (cl_clean k A sA) (cl_clean k B sB)
      (Nat.le_trans (cl_sz k A) sA) (Nat.le_trans (cl_sz k B) sB)

/-- Every formula has a clean formula with the same function, no more leaves and no new
variables. -/
theorem clean_exists (F : G) : Exists fun F' : G => Cl F' /\ (forall a, evG a F' = evG a F) /\
    lv F' <= lv F /\ (forall j, men j F' = true -> men j F = true) :=
  Exists.intro (cl (sz F) F) (And.intro (cl_clean (sz F) F (Nat.le_refl _))
    (And.intro (fun a => cl_ev a (sz F) F) (And.intro (cl_lv (sz F) F) (fun j => cl_men (sz F) F j))))

end Found.Pnp213

#print axioms Found.Pnp213.lvarL_some
#print axioms Found.Pnp213.ev_gC_and
#print axioms Found.Pnp213.ev_gC_or
#print axioms Found.Pnp213.cl_ev
#print axioms Found.Pnp213.cl_lv
#print axioms Found.Pnp213.cl_men
#print axioms Found.Pnp213.cl_sz
#print axioms Found.Pnp213.mkAnd_clean
#print axioms Found.Pnp213.mkOr_clean
#print axioms Found.Pnp213.clean_gC
#print axioms Found.Pnp213.cl_clean
#print axioms Found.Pnp213.clean_exists
