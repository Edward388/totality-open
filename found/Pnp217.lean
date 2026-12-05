/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 217. found/Pnp217 -- Subbotovskaya's bound for parity: a De Morgan formula for
  parity on n+1 variables has (n+1)^3 <= (gates + 1)^2 (O1 route; a second path to a parity
  bound besides Khrapchenko's Pnp211).

    * rstP p: set every variable with p j to false (ev_rstP, lv_rstP, men_rstP);
    * lv0_const: a formula without leaves is constant;
    * parN, parN_congr, parN_flip: parity of a 0 .. a n-1, flipping one bit flips it;
    * rng n, cnt_rng_lt, cnt_rng_ge: the list n-1, ..., 0 and its counts;
    * parity_shrink: from Pnp216.shrink with one free variable left.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp216

namespace Found.Pnp217

open Found.Owf2 (bv)
open Found.Pnp1 (Fm ev gates)
open Found.Pnp211 (px one_mul1)
open Found.Pnp212 (G evG lv mkAnd mkOr men ev_mkAnd ev_mkOr lv_mkAnd lv_mkOr men_mkAnd men_mkOr
  or_intro_l or_intro_r nnf ev_nnf lv_nnf)
open Found.Pnp213 (beq_self)
open Found.Pnp215 (sumV cntL)
open Found.Pnp216 (upd cntL_cons shrink mix cb ne_of_beq_false)

/-! ## Fixing a set of variables to false -/

def rstP (p : Nat -> Bool) : G -> G
  | .lit j b => cond (p j) (.cst (cond b false true)) (.lit j b)
  | .cst b => .cst b
  | .and A B => mkAnd (rstP p A) (rstP p B)
  | .or A B => mkOr (rstP p A) (rstP p B)

def cutA (p : Nat -> Bool) (a : Nat -> Bool) (j : Nat) : Bool := cond (p j) false (a j)

theorem ev_rstP (p : Nat -> Bool) (a : Nat -> Bool) : forall F : G, evG a (rstP p F) = evG (cutA p a) F
  | .lit j b => by
    show evG a (cond (p j) (G.cst (cond b false true)) (G.lit j b)) =
      cond b (cond (p j) false (a j)) (!(cond (p j) false (a j)))
    cases p j <;> rfl
  | .cst _ => rfl
  | .and A B => by
    show evG a (mkAnd _ _) = _
    rw [ev_mkAnd, ev_rstP p a A, ev_rstP p a B]; rfl
  | .or A B => by
    show evG a (mkOr _ _) = _
    rw [ev_mkOr, ev_rstP p a A, ev_rstP p a B]; rfl

theorem lv_rstP (p : Nat -> Bool) : forall F : G, lv (rstP p F) <= lv F
  | .lit j b => by
    show lv (cond (p j) (G.cst (cond b false true)) (G.lit j b)) <= 1
    cases p j
    · exact Nat.le_refl 1
    · exact Nat.zero_le 1
  | .cst _ => Nat.le_refl 0
  | .and A B => Nat.le_trans (lv_mkAnd _ _) (Nat.add_le_add (lv_rstP p A) (lv_rstP p B))
  | .or A B => Nat.le_trans (lv_mkOr _ _) (Nat.add_le_add (lv_rstP p A) (lv_rstP p B))

theorem men_rstP (p : Nat -> Bool) (j : Nat) : forall F : G, men j (rstP p F) = true -> p j = false
  | .lit k b, h => by
    have h' : men j (cond (p k) (G.cst (cond b false true)) (G.lit k b)) = true := h
    cases e : p k with
    | true => rw [e] at h'; exact Bool.noConfusion h'
    | false =>
      rw [e] at h'
      have kj : k = j := Found.Pnp2.beq_eq k j h'
      rw [← kj]
      exact e
  | .cst _, h => Bool.noConfusion h
  | .and A B, h => by
    cases men_mkAnd j _ _ h with
    | inl t => exact men_rstP p j A t
    | inr t => exact men_rstP p j B t
  | .or A B, h => by
    cases men_mkOr j _ _ h with
    | inl t => exact men_rstP p j A t
    | inr t => exact men_rstP p j B t

theorem add_eq_zero (x y : Nat) (h : x + y = 0) : x = 0 /\ y = 0 := by
  cases y with
  | zero => exact And.intro h rfl
  | succ k => exact Nat.noConfusion h

theorem lv0_const (a a' : Nat -> Bool) : forall X : G, lv X = 0 -> evG a X = evG a' X
  | .lit _ _, h => Nat.noConfusion h
  | .cst _, _ => rfl
  | .and A B, h => by
    have z := add_eq_zero _ _ h
    show (evG a A && evG a B) = (evG a' A && evG a' B)
    rw [lv0_const a a' A z.1, lv0_const a a' B z.2]
  | .or A B, h => by
    have z := add_eq_zero _ _ h
    show (evG a A || evG a B) = (evG a' A || evG a' B)
    rw [lv0_const a a' A z.1, lv0_const a a' B z.2]

/-! ## Parity of the first n bits -/

def parN (a : Nat -> Bool) : Nat -> Bool
  | 0 => false
  | n + 1 => px (a n) (parN a n)

theorem parN_congr (a a' : Nat -> Bool) : forall n, (forall j, j < n -> a j = a' j) -> parN a n = parN a' n
  | 0, _ => rfl
  | n + 1, h => by
    show px (a n) (parN a n) = px (a' n) (parN a' n)
    rw [h n (Nat.lt_succ_self n), parN_congr a a' n (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))]

theorem px_not_r (x y : Bool) : px x (!y) = !(px x y) := by cases x <;> cases y <;> rfl
theorem px_not_l (x y : Bool) : px (!x) y = !(px x y) := by cases x <;> cases y <;> rfl

theorem beq_lt (j n : Nat) (h : j < n) : Nat.beq n j = false :=
  Found.Pnp2.beq_false_of_ne n j (fun e => by rw [e] at h; exact Nat.lt_irrefl j h)

theorem parN_flip (a : Nat -> Bool) : forall n j, j < n -> parN (upd a j (!(a j))) n = !(parN a n)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, h => by
    show px (upd a j (!(a j)) n) (parN (upd a j (!(a j))) n) = !(px (a n) (parN a n))
    cases Nat.lt_or_ge j n with
    | inl hl =>
      have e : upd a j (!(a j)) n = a n := by
        show cond (Nat.beq n j) (!(a j)) (a n) = a n
        rw [beq_lt j n hl]
        rfl
      rw [e, parN_flip a n j hl, px_not_r]
    | inr hg =>
      have jn : j = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [jn]
      have e : upd a n (!(a n)) n = !(a n) := by
        show cond (Nat.beq n n) (!(a n)) (a n) = !(a n)
        rw [beq_self]
        rfl
      have e2 : parN (upd a n (!(a n))) n = parN a n := parN_congr _ _ n (fun k hk => by
        show cond (Nat.beq k n) (!(a n)) (a k) = a k
        rw [Found.Pnp2.beq_false_of_ne k n (fun t => by rw [t] at hk; exact Nat.lt_irrefl n hk)]
        rfl)
      rw [e, e2, px_not_l]

/-! ## The list n-1, ..., 0 -/

def rng : Nat -> List Nat
  | 0 => []
  | n + 1 => n :: rng n

theorem len_rng : forall n, (rng n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_rng n)

theorem cnt_rng_ge (j : Nat) : forall n, n <= j -> cntL j (rng n) = 0
  | 0, _ => rfl
  | n + 1, h => by
    rw [show rng (n + 1) = n :: rng n from rfl, cntL_cons, beq_lt n j h, cnt_rng_ge j n (Nat.le_of_succ_le h)]
    rfl

theorem cnt_rng_lt (j : Nat) : forall n, j < n -> cntL j (rng n) = 1
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [show rng (n + 1) = n :: rng n from rfl, cntL_cons]
    cases Nat.lt_or_ge j n with
    | inl hl =>
      rw [Found.Pnp2.beq_false_of_ne j n (fun t => by rw [t] at hl; exact Nat.lt_irrefl n hl), cnt_rng_lt j n hl]
      rfl
    | inr hg =>
      have jn : j = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [jn, beq_self, cnt_rng_ge n n (Nat.le_refl n)]
      rfl

theorem cnt_rng_le1 (n j : Nat) : cntL j (rng n) <= 1 := by
  cases Nat.lt_or_ge j n with
  | inl h => exact Nat.le_of_eq (cnt_rng_lt j n h)
  | inr h => rw [cnt_rng_ge j n h]; exact Nat.zero_le 1

/-! ## Subbotovskaya's bound for parity -/

theorem cnt_eq_one (n j : Nat) (h : Nat.beq (cntL j (rng n)) 0 = false) : cntL j (rng n) = 1 := by
  cases Nat.lt_or_ge j n with
  | inl hl => exact cnt_rng_lt j n hl
  | inr hg => rw [cnt_rng_ge j n hg] at h; exact Bool.noConfusion h

theorem parity_shrink (n : Nat) (F : Fm) (hF : forall a, ev a F = parN a (n + 1)) :
    (n + 1) * (n + 1) * (n + 1) <= (gates F + 1) * (gates F + 1) := by
  let p : Nat -> Bool := fun j => Nat.beq (cntL j (rng (n + 1))) 0
  have hv : forall j, men j (rstP p (nnf true F)) = true -> cntL j (rng (n + 1)) = 1 :=
    fun j t => cnt_eq_one (n + 1) j (men_rstP p j _ t)
  have hl : (rng (n + 1)).length = 1 + n := by rw [len_rng, Nat.add_comm]
  have hev : forall a, evG a (rstP p (nnf true F)) = parN (cutA p a) (n + 1) := fun a => by
    rw [ev_rstP, ev_nnf, hF]
    rfl
  cases shrink 1 n (rstP p (nnf true F)) (rng (n + 1)) hl (fun j => cnt_rng_le1 _ j) hv with
  | intro b0 hb =>
    cases hb with
    | intro F' hF' =>
      cases hF' with
      | intro V' hV =>
        cases V' with
        | nil => exact absurd hV.1 (fun e => Nat.noConfusion e)
        | cons v W =>
          cases W with
          | cons w W' => exact absurd hV.1 (fun e => Nat.noConfusion (Nat.succ.inj e))
          | nil =>
            have hvv : cntL v [v] = 1 := by
              show bv (Nat.beq v v) + 0 = 1
              rw [beq_self]
              rfl
            have hvlt : v < n + 1 := by
              cases Nat.lt_or_ge v (n + 1) with
              | inl h => exact h
              | inr h =>
                have t := hV.2.2.1 v
                rw [hvv, cnt_rng_ge v (n + 1) h] at t
                exact absurd t (Nat.not_succ_le_zero 0)
            have hpos : 1 <= lv F' := by
              cases e : lv F' with
              | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
              | zero =>
                exfalso
                let a1 : Nat -> Bool := fun _ => false
                let a2 : Nat -> Bool := upd a1 v true
                have c := lv0_const a1 a2 F' e
                rw [hV.2.2.2.2.1 a1, hV.2.2.2.2.1 a2, hev, hev] at c
                have pw : forall k, k < n + 1 ->
                    cutA p (mix [v] b0 a2) k = upd (cutA p (mix [v] b0 a1)) v (!(cutA p (mix [v] b0 a1) v)) k := by
                  intro k hk
                  have pk : p k = false := by
                    show Nat.beq (cntL k (rng (n + 1))) 0 = false
                    rw [cnt_rng_lt k (n + 1) hk]
                    rfl
                  have pv : p v = false := by
                    show Nat.beq (cntL v (rng (n + 1))) 0 = false
                    rw [cnt_rng_lt v (n + 1) hvlt]
                    rfl
                  show cond (p k) false (cond (Nat.beq (bv (Nat.beq k v) + 0) 0) (b0 k) (cond (Nat.beq k v) true false)) =
                    cond (Nat.beq k v) (!(cond (p v) false (cond (Nat.beq (bv (Nat.beq v v) + 0) 0) (b0 v) false)))
                      (cond (p k) false (cond (Nat.beq (bv (Nat.beq k v) + 0) 0) (b0 k) false))
                  rw [pk, pv, beq_self]
                  cases Nat.beq k v <;> rfl
                rw [parN_congr _ _ (n + 1) pw, parN_flip _ (n + 1) v hvlt] at c
                revert c
                cases parN (cutA p (mix [v] b0 a1)) (n + 1) <;> intro c <;> exact Bool.noConfusion c
            have hb := hV.2.2.2.2.2.2
            have hG : lv (rstP p (nnf true F)) <= gates F + 1 :=
              Nat.le_trans (lv_rstP p _) (lv_nnf F true)
            have e1 : cb (1 + n) = (n + 1) * (n + 1) * (n + 1) := by
              show (1 + n) * (1 + n) * (1 + n) = _
              rw [Nat.add_comm 1 n]
            have e2 : lv (rstP p (nnf true F)) * lv (rstP p (nnf true F)) * cb 1 =
                lv (rstP p (nnf true F)) * lv (rstP p (nnf true F)) := by
              show _ * (1 * 1 * 1) = _
              lib_nat
            rw [e1, e2] at hb
            have h1 : (n + 1) * (n + 1) * (n + 1) <= lv F' * lv F' * ((n + 1) * (n + 1) * (n + 1)) := by
              have t := Nat.mul_le_mul_right ((n + 1) * (n + 1) * (n + 1)) (Nat.mul_le_mul hpos hpos)
              rw [one_mul1] at t
              exact t
            exact Nat.le_trans h1 (Nat.le_trans hb (Nat.mul_le_mul hG hG))

end Found.Pnp217

#print axioms Found.Pnp217.ev_rstP
#print axioms Found.Pnp217.lv_rstP
#print axioms Found.Pnp217.men_rstP
#print axioms Found.Pnp217.lv0_const
#print axioms Found.Pnp217.parN_flip
#print axioms Found.Pnp217.cnt_rng_lt
#print axioms Found.Pnp217.parity_shrink
