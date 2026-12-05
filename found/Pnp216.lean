/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 216. found/Pnp216 -- Subbotovskaya's shrinkage, iterated (O1 route).

    * evG_congr_men, evG_congr: evaluation depends only on the variables that occur;
    * upd, ev_rst_gen: evG a (F|x_i=c) = evG (a[i:=c]) F;
    * del i V: V without i, with its counts (cntL_del_ne, cntL_del_self, len_del);
    * mix V b0 a: a on the free variables V, b0 elsewhere; mix_upd;
    * compose: chaining two shrinkage bounds;
    * shrink: starting from F whose variables occur once in V (|V| = q + t), after t fixings
      there is a formula F' on q free variables V' (inside V) with
        evG a F' = evG (mix V' b0 a) F,  lv F' <= lv F,  lv F'^2 (q+t)^3 <= lv F^2 q^3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp215

namespace Found.Pnp216

open Found.Owf2 (bv)
open Found.Owf10 (mul_cancel_le)
open Found.Pnp212 (G evG lv rst men ev_rst lv_rst_le men_rst or_intro_l or_intro_r)
open Found.Pnp213 (Cl beq_self clean_exists)
open Found.Pnp215 (sumV cntL step1)

theorem or_cases (a b : Bool) (h : (a || b) = true) : a = true \/ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

theorem evG_congr_men (a a' : Nat -> Bool) : forall F : G, (forall k, men k F = true -> a k = a' k) ->
    evG a F = evG a' F
  | .lit j b, h => by
    show cond b (a j) (!(a j)) = cond b (a' j) (!(a' j))
    rw [h j (beq_self j)]
  | .cst _, _ => rfl
  | .and A B, h => by
    show (evG a A && evG a B) = (evG a' A && evG a' B)
    rw [evG_congr_men a a' A (fun k t => h k (or_intro_l _ _ t)), evG_congr_men a a' B (fun k t => h k (or_intro_r _ _ t))]
  | .or A B, h => by
    show (evG a A || evG a B) = (evG a' A || evG a' B)
    rw [evG_congr_men a a' A (fun k t => h k (or_intro_l _ _ t)), evG_congr_men a a' B (fun k t => h k (or_intro_r _ _ t))]

theorem evG_congr (a a' : Nat -> Bool) (h : forall k, a k = a' k) (F : G) : evG a F = evG a' F :=
  evG_congr_men a a' F (fun k _ => h k)

def upd (a : Nat -> Bool) (i : Nat) (c : Bool) (k : Nat) : Bool := cond (Nat.beq k i) c (a k)

theorem ne_of_beq_false (j i : Nat) (h : Nat.beq j i = false) (e : j = i) : False := by
  rw [e, beq_self] at h
  exact Bool.noConfusion h

theorem ev_rst_gen (a : Nat -> Bool) (i : Nat) (c : Bool) (F : G) : evG a (rst i c F) = evG (upd a i c) F := by
  have e1 : evG a (rst i c F) = evG (upd a i c) (rst i c F) := evG_congr_men _ _ _ (fun k t => by
    have hk := (men_rst i k c F t).2
    show a k = cond (Nat.beq k i) c (a k)
    cases e : Nat.beq k i with
    | false => rfl
    | true => exact False.elim (hk (Found.Pnp2.beq_eq k i e)))
  rw [e1]
  exact ev_rst (upd a i c) i c (by show cond (Nat.beq i i) c (a i) = c; rw [beq_self]; rfl) F

/-! ## Deleting a variable -/

def del (i : Nat) : List Nat -> List Nat
  | [] => []
  | x :: V => cond (Nat.beq x i) (del i V) (x :: del i V)

theorem beq_symm (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  cases e : Nat.beq a b with
  | true => rw [Found.Pnp2.beq_eq a b e, beq_self]
  | false =>
    cases e2 : Nat.beq b a with
    | false => rfl
    | true => exact False.elim (ne_of_beq_false a b e (Found.Pnp2.beq_eq b a e2).symm)

theorem cntL_cons (j x : Nat) (V : List Nat) : cntL j (x :: V) = bv (Nat.beq j x) + cntL j V := rfl

theorem cntL_del_ne (i j : Nat) (hj : j = i -> False) : forall V : List Nat, cntL j (del i V) = cntL j V
  | [] => rfl
  | x :: V => by
    show cntL j (cond (Nat.beq x i) (del i V) (x :: del i V)) = bv (Nat.beq j x) + cntL j V
    cases e : Nat.beq x i with
    | true =>
      have xi : x = i := Found.Pnp2.beq_eq x i e
      have hb : Nat.beq j x = false := by
        rw [xi]
        cases e2 : Nat.beq j i with
        | false => rfl
        | true => exact False.elim (hj (Found.Pnp2.beq_eq j i e2))
      show cntL j (del i V) = _
      rw [hb, cntL_del_ne i j hj V]
      exact (Nat.zero_add _).symm
    | false =>
      show bv (Nat.beq j x) + cntL j (del i V) = _
      rw [cntL_del_ne i j hj V]

theorem cntL_del_self (i : Nat) : forall V : List Nat, cntL i (del i V) = 0
  | [] => rfl
  | x :: V => by
    show cntL i (cond (Nat.beq x i) (del i V) (x :: del i V)) = 0
    cases e : Nat.beq x i with
    | true => exact cntL_del_self i V
    | false =>
      show bv (Nat.beq i x) + cntL i (del i V) = 0
      rw [beq_symm i x, e, cntL_del_self i V]
      rfl

theorem cntL_del_le (i j : Nat) (V : List Nat) : cntL j (del i V) <= cntL j V := by
  cases e : Nat.beq j i with
  | true =>
    rw [Found.Pnp2.beq_eq j i e, cntL_del_self]
    exact Nat.zero_le _
  | false => exact Nat.le_of_eq (cntL_del_ne i j (ne_of_beq_false j i e) V)

theorem len_del (i : Nat) : forall V : List Nat, (del i V).length + cntL i V = V.length
  | [] => rfl
  | x :: V => by
    show (cond (Nat.beq x i) (del i V) (x :: del i V)).length + (bv (Nat.beq i x) + cntL i V) = V.length + 1
    rw [beq_symm i x]
    cases e : Nat.beq x i with
    | true =>
      show (del i V).length + (1 + cntL i V) = V.length + 1
      rw [Nat.add_comm 1, ← Nat.add_assoc, len_del i V]
    | false =>
      show (del i V).length + 1 + (0 + cntL i V) = V.length + 1
      rw [Nat.zero_add, Nat.add_right_comm, len_del i V]

theorem cnt_of_mem (i : Nat) : forall V : List Nat, i ∈ V -> 1 <= cntL i V
  | [], h => by cases h
  | x :: V, h => by
    rw [cntL_cons]
    cases h with
    | head => rw [beq_self]; exact Nat.le_add_right 1 _
    | tail _ h2 => exact Nat.le_trans (cnt_of_mem i V h2) (Nat.le_add_left _ _)

/-! ## Mixed assignments -/

def mix (V : List Nat) (b0 a : Nat -> Bool) (k : Nat) : Bool := cond (Nat.beq (cntL k V) 0) (b0 k) (a k)

theorem mix_upd (V : List Nat) (b0 a : Nat -> Bool) (i : Nat) (c : Bool) (hi : cntL i V = 0) (k : Nat) :
    upd (mix V b0 a) i c k = mix V (upd b0 i c) a k := by
  show cond (Nat.beq k i) c (mix V b0 a k) = cond (Nat.beq (cntL k V) 0) (cond (Nat.beq k i) c (b0 k)) (a k)
  cases e : Nat.beq k i with
  | true =>
    rw [Found.Pnp2.beq_eq k i e, hi]
    rfl
  | false => rfl

theorem mix_free (V : List Nat) (b0 a : Nat -> Bool) (k : Nat) (h : cntL k V = 1) : mix V b0 a k = a k := by
  show cond (Nat.beq (cntL k V) 0) (b0 k) (a k) = a k
  rw [h]
  rfl

/-! ## Chaining bounds -/

theorem compose (a b c M N Q : Nat) (hab : a <= b) (h1 : a * M <= b * Q) (h2 : b * N <= c * M) : a * N <= c * Q := by
  cases M with
  | zero => exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right N hab) h2) (Nat.zero_le _)
  | succ m =>
    have e1 : (m + 1) * (a * N) = a * (m + 1) * N := by lib_nat
    have e2 : b * Q * N = b * N * Q := by lib_nat
    have e3 : c * (m + 1) * Q = (m + 1) * (c * Q) := by lib_nat
    have h : (m + 1) * (a * N) <= (m + 1) * (c * Q) := by
      rw [e1, ← e3]
      exact Nat.le_trans (Nat.mul_le_mul_right N h1) (Nat.le_trans (Nat.le_of_eq e2) (Nat.mul_le_mul_right Q h2))
    exact mul_cancel_le (m + 1) _ _ (Nat.succ_le_succ (Nat.zero_le m)) h

def cb (x : Nat) : Nat := x * x * x

/-! ## Iterated shrinkage -/

theorem shrink (q : Nat) : forall (t : Nat) (F : G) (V : List Nat), V.length = q + t ->
    (forall j, cntL j V <= 1) -> (forall j, men j F = true -> cntL j V = 1) ->
    Exists fun b0 : Nat -> Bool => Exists fun F' : G => Exists fun V' : List Nat =>
      V'.length = q /\ (forall j, cntL j V' <= 1) /\ (forall j, cntL j V' <= cntL j V) /\
      (forall j, men j F' = true -> cntL j V' = 1) /\ (forall a, evG a F' = evG (mix V' b0 a) F) /\
      lv F' <= lv F /\ lv F' * lv F' * cb (q + t) <= lv F * lv F * cb q
  | 0, F, V, hl, hn, hv =>
    Exists.intro (fun _ => false) (Exists.intro F (Exists.intro V (And.intro hl (And.intro hn
      (And.intro (fun _ => Nat.le_refl _) (And.intro hv (And.intro
        (fun a => evG_congr_men _ _ F (fun k t => (mix_free V _ a k (hv k t)).symm))
        (And.intro (Nat.le_refl _) (Nat.le_refl _)))))))))
  | t + 1, F, V, hl, hn, hv => by
    cases clean_exists F with
    | intro F1 h1 =>
      have hv1 : forall j, men j F1 = true -> cntL j V = 1 := fun j t => hv j (h1.2.2.2 j t)
      cases step1 F1 h1.1 V (q + t) hl hv1 with
      | intro i hi =>
        cases hi with
        | intro c hc =>
          have hiV : cntL i V = 1 := Nat.le_antisymm (hn i) (cnt_of_mem i V hc.1)
          have hl2 : (del i V).length = q + t := by
            have e := len_del i V
            rw [hiV, hl] at e
            exact Nat.succ.inj e
          have hn2 : forall j, cntL j (del i V) <= 1 := fun j => Nat.le_trans (cntL_del_le i j V) (hn j)
          have hv2 : forall j, men j (rst i c F1) = true -> cntL j (del i V) = 1 := fun j t => by
            have r := men_rst i j c F1 t
            rw [cntL_del_ne i j r.2 V]
            exact hv1 j r.1
          cases shrink q t (rst i c F1) (del i V) hl2 hn2 hv2 with
          | intro b0 hb =>
            cases hb with
            | intro F' hF =>
              cases hF with
              | intro V' hV =>
                have hi0 : cntL i V' = 0 := Nat.le_antisymm
                  (Nat.le_trans (hV.2.2.1 i) (Nat.le_of_eq (cntL_del_self i V))) (Nat.zero_le _)
                refine Exists.intro (upd b0 i c) (Exists.intro F' (Exists.intro V' (And.intro hV.1 (And.intro hV.2.1
                  (And.intro (fun j => Nat.le_trans (hV.2.2.1 j) (cntL_del_le i j V)) (And.intro hV.2.2.2.1
                  (And.intro (fun a => ?_) (And.intro ?_ ?_))))))))
                · rw [hV.2.2.2.2.1 a, ev_rst_gen, h1.2.1]
                  exact evG_congr _ _ (mix_upd V' b0 a i c hi0) F
                · exact Nat.le_trans hV.2.2.2.2.2.1 (Nat.le_trans (lv_rst_le i c F1) h1.2.2.1)
                · have hF1 : lv F1 * lv F1 <= lv F * lv F := Nat.mul_le_mul h1.2.2.1 h1.2.2.1
                  have hstep : lv (rst i c F1) * lv (rst i c F1) * cb (q + t + 1) <= lv F * lv F * cb (q + t) :=
                    Nat.le_trans hc.2 (Nat.mul_le_mul_right _ hF1)
                  exact compose _ _ _ _ _ _ (Nat.mul_le_mul hV.2.2.2.2.2.1 hV.2.2.2.2.2.1) hV.2.2.2.2.2.2 hstep

end Found.Pnp216

#print axioms Found.Pnp216.evG_congr_men
#print axioms Found.Pnp216.ev_rst_gen
#print axioms Found.Pnp216.cntL_del_ne
#print axioms Found.Pnp216.cntL_del_self
#print axioms Found.Pnp216.len_del
#print axioms Found.Pnp216.mix_upd
#print axioms Found.Pnp216.compose
#print axioms Found.Pnp216.shrink
