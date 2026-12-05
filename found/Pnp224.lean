/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 224. found/Pnp224 -- renaming literals, back to formulas, block parities (O1 route,
  towards Andreev's bound).

    * Tg, sub: every variable is sent to a literal of a new variable (with a polarity) or to a
      constant; ev_sub, lv_sub (the leaf count does not grow);
    * toFm: a negation normal form as a formula of Pnp1; ev_toFm, gates_toFm (for clean forms
      the gate count is at most the leaf count);
    * xr, parL, parL_change: the parity of a block when one variable of it changes.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp223

namespace Found.Pnp224

open Found.Pnp1 (Fm ev gates)
open Found.Pnp212 (G evG lv litv isC)
open Found.Pnp213 (Cl)
open Found.Pnp215 (cntL)
open Found.Owf2 (bv)

/-! ## Renaming literals -/

inductive Tg where
  | v : Nat -> Bool -> Tg
  | c : Bool -> Tg

def sbL : Tg -> Bool -> G
  | .v j f, b => .lit j (cond f b (!b))
  | .c x, b => .cst (cond b x (!x))

def sub (tau : Nat -> Tg) : G -> G
  | .lit j b => sbL (tau j) b
  | .cst x => .cst x
  | .and A B => .and (sub tau A) (sub tau B)
  | .or A B => .or (sub tau A) (sub tau B)

def val (tau : Nat -> Tg) (z : Nat -> Bool) (s : Nat) : Bool :=
  match tau s with
  | .v j f => cond f (z j) (!(z j))
  | .c x => x

theorem ev_sbL (z : Nat -> Bool) : forall (t : Tg) (b : Bool),
    evG z (sbL t b) = cond b (match t with | .v j f => cond f (z j) (!(z j)) | .c x => x)
      (!(match t with | .v j f => cond f (z j) (!(z j)) | .c x => x))
  | .v j f, b => by
    show cond (cond f b (!b)) (z j) (!(z j)) = cond b (cond f (z j) (!(z j))) (!(cond f (z j) (!(z j))))
    cases f <;> cases b <;> cases z j <;> rfl
  | .c x, b => by
    show cond b x (!x) = cond b x (!x)
    rfl

theorem ev_sub (tau : Nat -> Tg) (z : Nat -> Bool) : forall X : G, evG z (sub tau X) = evG (val tau z) X
  | .lit j b => by
    show evG z (sbL (tau j) b) = cond b (val tau z j) (!(val tau z j))
    rw [ev_sbL]
    rfl
  | .cst _ => rfl
  | .and A B => by
    show (evG z (sub tau A) && evG z (sub tau B)) = (evG (val tau z) A && evG (val tau z) B)
    rw [ev_sub tau z A, ev_sub tau z B]
  | .or A B => by
    show (evG z (sub tau A) || evG z (sub tau B)) = (evG (val tau z) A || evG (val tau z) B)
    rw [ev_sub tau z A, ev_sub tau z B]

theorem lv_sbL : forall (t : Tg) (b : Bool), lv (sbL t b) <= 1
  | .v _ _, _ => Nat.le_refl 1
  | .c _, _ => Nat.zero_le 1

theorem lv_sub (tau : Nat -> Tg) : forall X : G, lv (sub tau X) <= lv X
  | .lit j b => lv_sbL (tau j) b
  | .cst _ => Nat.le_refl 0
  | .and A B => Nat.add_le_add (lv_sub tau A) (lv_sub tau B)
  | .or A B => Nat.add_le_add (lv_sub tau A) (lv_sub tau B)

/-! ## Back to formulas -/

def toFm : G -> Fm
  | .lit j b => cond b (.var j) (.neg (.var j))
  | .cst x => .cst x
  | .and A B => .and (toFm A) (toFm B)
  | .or A B => .or (toFm A) (toFm B)

theorem ev_toFm (a : Nat -> Bool) : forall X : G, ev a (toFm X) = evG a X
  | .lit j b => by
    show ev a (cond b (.var j) (.neg (.var j))) = cond b (a j) (!(a j))
    cases b <;> rfl
  | .cst _ => rfl
  | .and A B => by
    show (ev a (toFm A) && ev a (toFm B)) = (evG a A && evG a B)
    rw [ev_toFm a A, ev_toFm a B]
  | .or A B => by
    show (ev a (toFm A) || ev a (toFm B)) = (evG a A || evG a B)
    rw [ev_toFm a A, ev_toFm a B]

theorem gates_lit (j : Nat) : forall b : Bool, gates (toFm (.lit j b)) = 0
  | true => rfl
  | false => rfl

theorem gates_nc : forall X : G, Cl X -> isC X = none -> gates (toFm X) + 1 <= lv X
  | .lit j b, _, _ => by rw [gates_lit]; exact Nat.le_refl 1
  | .cst _, _, h => by cases h
  | .and A B, h, _ => by
    have h0 : isC A = none /\ isC B = none /\ Cl A /\ Cl B /\ Found.Pnp213.Sib A B /\ Found.Pnp213.Sib B A := h
    have t := Nat.add_le_add (gates_nc A h0.2.2.1 h0.1) (gates_nc B h0.2.2.2.1 h0.2.1)
    show gates (toFm A) + gates (toFm B) + 1 + 1 <= lv A + lv B
    exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) t
  | .or A B, h, _ => by
    have h0 : isC A = none /\ isC B = none /\ Cl A /\ Cl B /\ Found.Pnp213.Sib A B /\ Found.Pnp213.Sib B A := h
    have t := Nat.add_le_add (gates_nc A h0.2.2.1 h0.1) (gates_nc B h0.2.2.2.1 h0.2.1)
    show gates (toFm A) + gates (toFm B) + 1 + 1 <= lv A + lv B
    exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) t

theorem gates_toFm (X : G) (h : Cl X) : gates (toFm X) <= lv X := by
  cases X with
  | cst _ => exact Nat.le_refl 0
  | lit j b => rw [gates_lit]; exact Nat.zero_le 1
  | and A B => exact Nat.le_trans (Nat.le_succ _) (gates_nc (.and A B) h rfl)
  | or A B => exact Nat.le_trans (Nat.le_succ _) (gates_nc (.or A B) h rfl)

/-! ## Block parities -/

def xr (a b : Bool) : Bool := cond a (!b) b

def parL (w : Nat -> Bool) : List Nat -> Bool
  | [] => false
  | v :: B => xr (w v) (parL w B)

theorem xr_assoc (a b c : Bool) : xr a (xr b c) = xr b (xr a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem parL_same (w w' : Nat -> Bool) : forall B : List Nat, (forall v, v ∈ B -> w v = w' v) -> parL w B = parL w' B
  | [], _ => rfl
  | v :: B, h => by
    show xr (w v) (parL w B) = xr (w' v) (parL w' B)
    rw [h v (List.Mem.head B), parL_same w w' B (fun u hu => h u (List.Mem.tail v hu))]

/-- Changing one variable s of a block (occurring once) flips the parity by w s xor w' s. -/
theorem parL_change (w w' : Nat -> Bool) (s : Nat) : forall B : List Nat, cntL s B = 1 ->
    (forall v, v ∈ B -> (v = s -> False) -> w v = w' v) -> parL w B = xr (xr (w s) (w' s)) (parL w' B)
  | [], h, _ => Nat.noConfusion h
  | v :: B, h, hw => by
    have h' : bv (Nat.beq s v) + cntL s B = 1 := h
    show xr (w v) (parL w B) = xr (xr (w s) (w' s)) (xr (w' v) (parL w' B))
    cases e : Nat.beq s v with
    | true =>
      have sv : s = v := Found.Pnp2.beq_eq s v e
      rw [e] at h'
      have h0 : cntL s B = 0 := Nat.succ.inj (h'.symm.trans (Nat.add_comm 1 _)).symm
      have same : parL w B = parL w' B := parL_same w w' B (fun u hu => hw u (List.Mem.tail v hu) (fun us => by
        rw [us] at hu
        have t := Found.Pnp216.cnt_of_mem s B hu
        rw [h0] at t
        exact Nat.not_succ_le_zero 0 t))
      rw [same, ← sv]
      cases w s <;> cases w' s <;> cases parL w' B <;> rfl
    | false =>
      rw [e] at h'
      have h1 : cntL s B = 1 := (Nat.zero_add _).symm.trans h'
      have ih := parL_change w w' s B h1 (fun u hu hus => hw u (List.Mem.tail v hu) hus)
      have wv : w v = w' v := hw v (List.Mem.head B) (fun vs => Found.Pnp216.ne_of_beq_false s v e vs.symm)
      rw [ih, wv, xr_assoc]

end Found.Pnp224

#print axioms Found.Pnp224.ev_sub
#print axioms Found.Pnp224.lv_sub
#print axioms Found.Pnp224.ev_toFm
#print axioms Found.Pnp224.gates_toFm
#print axioms Found.Pnp224.parL_change
