/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 211. found/Pnp211 -- Khrapchenko's bound: every De Morgan formula for parity
  on n variables has at least n^2 leaves (a first explicit step on the O1 formula route).

    * gt, flip, d1: the i-th bit, the bit flip, and "the two strings differ in exactly one
      place"; d1_flip: if x, y differ in one place and at bit i, then y is x with bit i flipped;
    * Kc n P Q: the number of pairs (x, y) of length-n strings with P x, Q y, d1 x y;
    * kc_le_left / kc_le_right: for a variable leaf the pairs are a partial matching;
    * comb: c1^2 <= L1 a b1, c2^2 <= L2 a b2 give (c1+c2)^2 <= (L1+L2) a (b1+b2);
    * khr: Kc^2 <= (gates F + 1) * #P * #Q whenever F is 1 on P and 0 on Q (Khrapchenko);
    * par, count_d1, kc_par, count_par: for parity, #P = #Q = 2^n and Kc = (n+1) 2^n;
    * parity_lower: a formula equal to parity on all strings of length n+1 has
      (n+1)^2 <= gates F + 1; parity_family: the same for a family in the form of
      Pnp.Open.Computes.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf23
import found.Pnp1

namespace Found.Pnp211

open Found.Pnp1 (Fm ev gates read)
open Found.Pnp9 (pow2)
open Found.Pnp8 (InL allBits mapC allBits_len)
open Found.Owf1 (beqL count count_app count_mapC count_all pow2_pos)
open Found.Owf2 (bv bv_le beqL_eq beqL_refl count_le_one count_one)
open Found.Owf3 (add_mul' count_ext)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr mul_comm' mul_assoc' mul_cancel_le)
open Found.Owf14 (sumL_swap)
open Found.Owf17 (sq_le)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf23 (amgm)

/-! ## Strings -/

def beqB : Bool -> Bool -> Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

def gt : List Bool -> Nat -> Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: x, i + 1 => gt x i

def flip : List Bool -> Nat -> List Bool
  | [], _ => []
  | b :: x, 0 => (!b) :: x
  | b :: x, i + 1 => b :: flip x i

/-- x and y differ in exactly one place. -/
def d1 : List Bool -> List Bool -> Bool
  | [], [] => false
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: x, b :: y => cond (beqB a b) (d1 x y) (beqL x y)

def evL (F : Fm) (x : List Bool) : Bool := ev (gt x) F

theorem and_split (a b : Bool) (h : (a && b) = true) : a = true /\ b = true := by
  cases a <;> cases b <;> first | exact And.intro rfl rfl | exact Bool.noConfusion h

theorem beqL_symm (x y : List Bool) : beqL x y = beqL y x := by
  cases e : beqL x y with
  | true => rw [beqL_eq x y e]; exact (beqL_refl y).symm
  | false =>
    cases e2 : beqL y x with
    | false => rfl
    | true => rw [beqL_eq y x e2, beqL_refl] at e; exact Bool.noConfusion e

theorem d1_symm : forall x y : List Bool, d1 x y = d1 y x
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: x, b :: y => by
    show cond (beqB a b) (d1 x y) (beqL x y) = cond (beqB b a) (d1 y x) (beqL y x)
    rw [d1_symm x y, beqL_symm x y]
    cases a <;> cases b <;> rfl

theorem d1_flip : forall (x y : List Bool) (i : Nat), d1 x y = true -> (gt x i = gt y i -> False) ->
    beqL y (flip x i) = true
  | [], [], _, h, _ => Bool.noConfusion h
  | [], _ :: _, _, h, _ => Bool.noConfusion h
  | _ :: _, [], _, h, _ => Bool.noConfusion h
  | a :: x, b :: y, 0, h, hne => by
    have hd : cond (beqB a b) (d1 x y) (beqL x y) = true := h
    have hn : a = b -> False := hne
    show ((b == !a) && beqL y x) = true
    rw [beqL_symm y x]
    cases a <;> cases b
    · exact False.elim (hn rfl)
    · exact hd
    · exact hd
    · exact False.elim (hn rfl)
  | a :: x, b :: y, i + 1, h, hne => by
    have hd : cond (beqB a b) (d1 x y) (beqL x y) = true := h
    have hn : gt x i = gt y i -> False := hne
    show ((b == a) && beqL y (flip x i)) = true
    cases a <;> cases b
    · exact d1_flip x y i hd hn
    · exact False.elim (hn (by rw [beqL_eq x y hd]))
    · exact False.elim (hn (by rw [beqL_eq x y hd]))
    · exact d1_flip x y i hd hn

/-! ## The pair count -/

def Kc (n : Nat) (P Q : List Bool -> Bool) : Nat :=
  sumL (fun x => sumL (fun y => bv (P x && Q y && d1 x y)) (allBits n)) (allBits n)

theorem sumL_zero : forall A : List (List Bool), sumL (fun _ => 0) A = 0
  | [] => rfl
  | _ :: A => sumL_zero A

theorem kc_swap (n : Nat) (P Q : List Bool -> Bool) : Kc n P Q = Kc n Q P := by
  show sumL (fun x => sumL (fun y => bv (P x && Q y && d1 x y)) (allBits n)) (allBits n) =
    sumL (fun y => sumL (fun x => bv (Q y && P x && d1 y x)) (allBits n)) (allBits n)
  refine (sumL_swap (fun x y => bv (P x && Q y && d1 x y)) (allBits n) (allBits n)).trans ?_
  refine sumL_congr _ _ (fun y => sumL_congr _ _ (fun x => ?_) _) _
  show bv (P x && Q y && d1 x y) = bv (Q y && P x && d1 y x)
  rw [d1_symm x y]
  cases P x <;> cases Q y <;> rfl

theorem kc_le_left (n i : Nat) (P Q : List Bool -> Bool)
    (hPQ : forall x y, InL x (allBits n) -> InL y (allBits n) -> P x = true -> Q y = true ->
      gt x i = gt y i -> False) :
    Kc n P Q <= count P (allBits n) := by
  rw [← sumL_bv P (allBits n)]
  show sumL (fun x => sumL (fun y => bv (P x && Q y && d1 x y)) (allBits n)) (allBits n) <= _
  refine sumL_mono _ _ _ (fun x hx => ?_)
  show sumL (fun y => bv (P x && Q y && d1 x y)) (allBits n) <= bv (P x)
  cases hp : P x with
  | false =>
    exact Nat.le_of_eq (sumL_zero _)
  | true =>
    show sumL (fun y => bv (Q y && d1 x y)) (allBits n) <= 1
    refine Nat.le_trans (sumL_mono _ (fun y => bv (beqL y (flip x i))) _ (fun y hy => ?_)) ?_
    · refine bv_le _ _ (fun e => ?_)
      have s := and_split _ _ e
      exact d1_flip x y i s.2 (hPQ x y hx hy hp s.1)
    · rw [sumL_bv (fun y => beqL y (flip x i)) (allBits n)]
      exact count_le_one n (flip x i)

theorem kc_le_right (n i : Nat) (P Q : List Bool -> Bool)
    (hPQ : forall x y, InL x (allBits n) -> InL y (allBits n) -> P x = true -> Q y = true ->
      gt x i = gt y i -> False) :
    Kc n P Q <= count Q (allBits n) := by
  rw [kc_swap]
  exact kc_le_left n i Q P (fun y x hy hx qy px e => hPQ x y hx hy px qy e.symm)

theorem kc_zero (n : Nat) (P Q : List Bool -> Bool)
    (hPQ : forall x y, InL x (allBits n) -> InL y (allBits n) -> P x = true -> Q y = true -> False) :
    Kc n P Q <= 0 := by
  show sumL (fun x => sumL (fun y => bv (P x && Q y && d1 x y)) (allBits n)) (allBits n) <= 0
  refine Nat.le_trans (sumL_mono _ (fun _ => 0) _ (fun x hx => ?_)) (Nat.le_of_eq (sumL_zero _))
  refine Nat.le_trans (sumL_mono _ (fun _ => 0) _ (fun y hy => ?_)) (Nat.le_of_eq (sumL_zero _))
  show bv (P x && Q y && d1 x y) <= 0
  cases e : (P x && Q y && d1 x y) with
  | false => exact Nat.le_refl 0
  | true =>
    have s := and_split _ _ e
    have s2 := and_split _ _ s.1
    exact False.elim (hPQ x y hx hy s2.1 s2.2)

theorem bv_splitQ (p q h d : Bool) :
    bv (p && q && d) = bv (p && (q && h) && d) + bv (p && (q && !h) && d) := by
  cases p <;> cases q <;> cases h <;> cases d <;> rfl

theorem bv_splitP (p q h d : Bool) :
    bv (p && q && d) = bv ((p && h) && q && d) + bv ((p && !h) && q && d) := by
  cases p <;> cases q <;> cases h <;> cases d <;> rfl

theorem kc_splitQ (n : Nat) (P Q h : List Bool -> Bool) :
    Kc n P Q = Kc n P (fun y => Q y && h y) + Kc n P (fun y => Q y && !h y) := by
  show sumL (fun x => sumL (fun y => bv (P x && Q y && d1 x y)) (allBits n)) (allBits n) = _
  refine (sumL_congr _ (fun x => sumL (fun y => bv (P x && (Q y && h y) && d1 x y)) (allBits n) +
    sumL (fun y => bv (P x && (Q y && !h y) && d1 x y)) (allBits n)) (fun x => ?_) _).trans (sumL_add _ _ _)
  exact (sumL_congr _ _ (fun y => bv_splitQ (P x) (Q y) (h y) (d1 x y)) _).trans (sumL_add _ _ _)

theorem kc_splitP (n : Nat) (P Q h : List Bool -> Bool) :
    Kc n P Q = Kc n (fun x => P x && h x) Q + Kc n (fun x => P x && !h x) Q := by
  show sumL (fun x => sumL (fun y => bv (P x && Q y && d1 x y)) (allBits n)) (allBits n) = _
  refine (sumL_congr _ (fun x => sumL (fun y => bv ((P x && h x) && Q y && d1 x y)) (allBits n) +
    sumL (fun y => bv ((P x && !h x) && Q y && d1 x y)) (allBits n)) (fun x => ?_) _).trans (sumL_add _ _ _)
  exact (sumL_congr _ _ (fun y => bv_splitP (P x) (Q y) (h x) (d1 x y)) _).trans (sumL_add _ _ _)

theorem bv_split1 (q h : Bool) : bv q = bv (q && h) + bv (q && !h) := by
  cases q <;> cases h <;> rfl

theorem count_split2 (Q h : List Bool -> Bool) (A : List (List Bool)) :
    count Q A = count (fun y => Q y && h y) A + count (fun y => Q y && !h y) A := by
  rw [← sumL_bv Q A, ← sumL_bv (fun y => Q y && h y) A, ← sumL_bv (fun y => Q y && !h y) A]
  rw [sumL_congr _ _ (fun y => bv_split1 (Q y) (h y))]
  exact sumL_add _ _ _

/-! ## Arithmetic -/

theorem one_mul1 : forall c : Nat, 1 * c = c
  | 0 => rfl
  | c + 1 => congrArg (· + 1) (one_mul1 c)

theorem add_x (A B C : Nat) : A + B + (B + C) = A + C + (B + B) := by
  rw [Nat.add_assoc A B (B + C), Nat.add_assoc A C (B + B)]
  exact congrArg (A + ·) (by rw [← Nat.add_assoc B B C, Nat.add_comm (B + B) C])

theorem add_sw (A B C D : Nat) : A + B + (C + D) = A + D + (B + C) := by
  rw [Nat.add_assoc A B (C + D), Nat.add_assoc A D (B + C)]
  exact congrArg (A + ·) (by rw [Nat.add_comm C D, Nat.add_left_comm B D C])

theorem sq_add (x y : Nat) : (x + y) * (x + y) = x * x + y * y + (x * y + x * y) := by
  rw [add_mul' x y (x + y), Nat.mul_add x x y, Nat.mul_add y x y, mul_comm' y x]
  exact add_x _ _ _

theorem m4b (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) := by
  rw [mul_assoc' a b (c * d), mul_assoc' a c (b * d), ← mul_assoc' b c d, ← mul_assoc' c b d,
    mul_comm' b c]

theorem m4 (u A v B : Nat) : u * A * (v * B) = u * B * (v * A) := by
  rw [m4b u A v B, m4b u B v A, mul_comm' A B]

theorem two_le (p X Y : Nat) (h : p * p <= X * Y) : p + p <= X + Y := by
  apply sq_le
  rw [sq_add p p, sq_add X Y]
  exact Nat.add_le_add (Nat.le_trans (Nat.add_le_add h h) (amgm X Y)) (Nat.add_le_add h h)

theorem comb (c1 c2 L1 L2 a b1 b2 : Nat) (h1 : c1 * c1 <= L1 * (a * b1)) (h2 : c2 * c2 <= L2 * (a * b2)) :
    (c1 + c2) * (c1 + c2) <= (L1 + L2) * (a * (b1 + b2)) := by
  have hp : (c1 * c2) * (c1 * c2) <= (L1 * (a * b2)) * (L2 * (a * b1)) := by
    rw [m4b c1 c2 c1 c2, m4 L1 (a * b2) L2 (a * b1)]
    exact Nat.mul_le_mul h1 h2
  have hx := two_le _ _ _ hp
  rw [sq_add c1 c2, Nat.mul_add a b1 b2, add_mul' L1 L2, Nat.mul_add L1 (a * b1) (a * b2),
    Nat.mul_add L2 (a * b1) (a * b2)]
  rw [add_sw (L1 * (a * b1)) (L1 * (a * b2)) (L2 * (a * b1)) (L2 * (a * b2))]
  exact Nat.add_le_add (Nat.add_le_add h1 h2) hx

theorem gates_two (f g : Nat) : f + g + 1 + 1 = (g + 1) + (f + 1) := by
  rw [Nat.add_comm f g, Nat.add_right_comm g f 1, Nat.add_assoc (g + 1) f 1]

/-! ## Khrapchenko's bound -/

theorem not_true' (a : Bool) (h : (!a) = true) : a = false := by
  cases a with
  | false => rfl
  | true => exact Bool.noConfusion h

theorem not_false' (a : Bool) (h : (!a) = false) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem and_false_l (a b : Bool) (h : (a && b) = false) (ha : a = true) : b = false := by
  rw [ha] at h; exact h

theorem or_true_l (a b : Bool) (h : (a || b) = true) (ha : a = false) : b = true := by
  rw [ha] at h; exact h

theorem or_false_split (a b : Bool) (h : (a || b) = false) : a = false /\ b = false := by
  cases a <;> cases b <;> first | exact And.intro rfl rfl | exact Bool.noConfusion h

theorem khr (n : Nat) : forall (F : Fm) (P Q : List Bool -> Bool),
    (forall x, InL x (allBits n) -> P x = true -> evL F x = true) ->
    (forall y, InL y (allBits n) -> Q y = true -> evL F y = false) ->
    Kc n P Q * Kc n P Q <= (gates F + 1) * (count P (allBits n) * count Q (allBits n))
  | .var i, P, Q, hP, hQ => by
    have hPQ : forall x y, InL x (allBits n) -> InL y (allBits n) -> P x = true -> Q y = true ->
        gt x i = gt y i -> False := fun x y hx hy px qy e => by
      have e1 : gt x i = true := hP x hx px
      have e2 : gt y i = false := hQ y hy qy
      rw [e1, e2] at e
      exact Bool.noConfusion e
    show _ <= 1 * _
    rw [one_mul1]
    exact Nat.mul_le_mul (kc_le_left n i P Q hPQ) (kc_le_right n i P Q hPQ)
  | .cst b, P, Q, hP, hQ => by
    have hz := kc_zero n P Q (fun x y hx hy px qy => by
      have e1 : b = true := hP x hx px
      have e2 : b = false := hQ y hy qy
      rw [e1] at e2
      exact Bool.noConfusion e2)
    exact Nat.le_trans (Nat.mul_le_mul hz hz) (Nat.zero_le _)
  | .neg f, P, Q, hP, hQ => by
    have ih := khr n f Q P (fun y hy qy => not_false' _ (hQ y hy qy))
      (fun x hx px => not_true' _ (hP x hx px))
    rw [kc_swap n Q P, mul_comm' (count Q (allBits n))] at ih
    exact ih
  | .and f g, P, Q, hP, hQ => by
    have hf : forall x, InL x (allBits n) -> P x = true -> evL f x = true := fun x hx px =>
      (and_split _ _ (hP x hx px)).1
    have hg : forall x, InL x (allBits n) -> P x = true -> evL g x = true := fun x hx px =>
      (and_split _ _ (hP x hx px)).2
    have ig := khr n g P (fun y => Q y && evL f y) hg (fun y hy e => by
      have s := and_split _ _ e
      exact and_false_l _ _ (hQ y hy s.1) s.2)
    have i_f := khr n f P (fun y => Q y && !evL f y) hf (fun y hy e => by
      have s := and_split _ _ e
      exact not_true' _ s.2)
    have c := comb _ _ _ _ _ _ _ ig i_f
    rw [← kc_splitQ n P Q (evL f), ← count_split2 Q (evL f) (allBits n)] at c
    show _ <= (gates f + gates g + 1 + 1) * _
    rw [gates_two]
    exact c
  | .or f g, P, Q, hP, hQ => by
    have hf : forall y, InL y (allBits n) -> Q y = true -> evL f y = false := fun y hy qy =>
      (or_false_split _ _ (hQ y hy qy)).1
    have hg : forall y, InL y (allBits n) -> Q y = true -> evL g y = false := fun y hy qy =>
      (or_false_split _ _ (hQ y hy qy)).2
    have i_f := khr n f (fun x => P x && evL f x) Q (fun x hx e => (and_split _ _ e).2) hf
    have ig := khr n g (fun x => P x && !evL f x) Q (fun x hx e => by
      have s := and_split _ _ e
      exact or_true_l _ _ (hP x hx s.1) (not_true' _ s.2)) hg
    rw [mul_comm' (count (fun x => P x && evL f x) (allBits n))] at i_f
    rw [mul_comm' (count (fun x => P x && !evL f x) (allBits n))] at ig
    have c := comb _ _ _ _ _ _ _ i_f ig
    rw [← kc_splitP n P Q (evL f), ← count_split2 P (evL f) (allBits n), mul_comm' (count Q (allBits n))] at c
    show _ <= (gates f + gates g + 1 + 1) * _
    rw [gates_two, Nat.add_comm (gates g + 1)]
    exact c

/-! ## Parity -/

def px : Bool -> Bool -> Bool
  | false, b => b
  | true, b => !b

def par : List Bool -> Bool
  | [] => false
  | b :: x => px b (par x)

def npar (x : List Bool) : Bool := !par x

theorem d1_par : forall x y : List Bool, d1 x y = true -> par x = !par y
  | [], [], h => Bool.noConfusion h
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: x, b :: y, h => by
    have hd : cond (beqB a b) (d1 x y) (beqL x y) = true := h
    show px a (par x) = !px b (par y)
    cases a <;> cases b
    · rw [d1_par x y hd]; rfl
    · rw [beqL_eq x y hd]; cases par y <;> rfl
    · rw [beqL_eq x y hd]; cases par y <;> rfl
    · rw [d1_par x y hd]; cases par y <;> rfl

theorem count_d1 : forall (n : Nat) (x : List Bool), x.length = n -> count (fun y => d1 x y) (allBits n) = n
  | 0, [], _ => rfl
  | 0, _ :: _, h => Nat.noConfusion h
  | _ + 1, [], h => Nat.noConfusion h
  | n + 1, b :: x, h => by
    have hx : x.length = n := Nat.succ.inj h
    have h1 : count (fun y => beqL x y) (allBits n) = 1 := by
      rw [count_ext (fun y => beqL x y) (fun y => beqL y x) (fun y => beqL_symm x y)]
      exact count_one n x hx
    show count (fun y => d1 (b :: x) y) (mapC false (allBits n) ++ mapC true (allBits n)) = n + 1
    rw [count_app, count_mapC, count_mapC]
    cases b with
    | false =>
      show count (fun y => d1 x y) (allBits n) + count (fun y => beqL x y) (allBits n) = n + 1
      rw [count_d1 n x hx, h1]
    | true =>
      show count (fun y => beqL x y) (allBits n) + count (fun y => d1 x y) (allBits n) = n + 1
      rw [count_d1 n x hx, h1, Nat.add_comm]

theorem kc_par (n : Nat) : Kc n par npar = count par (allBits n) * n := by
  show sumL (fun x => sumL (fun y => bv (par x && npar y && d1 x y)) (allBits n)) (allBits n) = _
  rw [← sumL_bv par (allBits n), ← sumL_mulR (fun r => bv (par r)) n]
  refine sumL_congr_mem _ _ _ (fun x hx => ?_)
  show sumL (fun y => bv (par x && npar y && d1 x y)) (allBits n) = bv (par x) * n
  have hl : x.length = n := allBits_len n x hx
  have pw : forall y, bv (par x && npar y && d1 x y) = bv (par x && d1 x y) := fun y => by
    cases e : d1 x y with
    | false => cases par x <;> cases npar y <;> rfl
    | true =>
      show bv (par x && !par y && true) = bv (par x && true)
      rw [d1_par x y e]
      cases par y <;> rfl
  rw [sumL_congr _ _ pw]
  cases hp : par x with
  | false =>
    exact (sumL_zero _).trans (Nat.zero_mul n).symm
  | true =>
    show sumL (fun y => bv (d1 x y)) (allBits n) = 1 * n
    rw [sumL_bv (fun y => d1 x y) (allBits n), one_mul1, count_d1 n x hl]

theorem count_tot (n : Nat) (g : List Bool -> Bool) :
    count g (allBits n) + count (fun x => !g x) (allBits n) = pow2 n := by
  have e := count_split2 (fun _ => true) g (allBits n)
  rw [count_all n (fun _ => true) (fun _ _ => rfl)] at e
  exact e.symm

theorem count_par (n : Nat) : count par (allBits (n + 1)) = pow2 n := by
  show count par (mapC false (allBits n) ++ mapC true (allBits n)) = pow2 n
  rw [count_app, count_mapC, count_mapC]
  exact count_tot n par

theorem not_not' (b : Bool) : (!!b) = b := by cases b <;> rfl

theorem count_npar (n : Nat) : count npar (allBits (n + 1)) = pow2 n := by
  show count npar (mapC false (allBits n) ++ mapC true (allBits n)) = pow2 n
  rw [count_app, count_mapC, count_mapC]
  show count (fun x => !par x) (allBits n) + count (fun x => !!par x) (allBits n) = pow2 n
  rw [count_ext (fun x => !!par x) par (fun x => not_not' (par x)), Nat.add_comm]
  exact count_tot n par

/-- Khrapchenko for parity: a formula equal to parity on all strings of length n+1 has at
least (n+1)^2 leaves. -/
theorem parity_lower (n : Nat) (F : Fm) (hF : forall x, InL x (allBits (n + 1)) -> evL F x = par x) :
    (n + 1) * (n + 1) <= gates F + 1 := by
  have k := khr (n + 1) F par npar (fun x hx p => (hF x hx).trans p)
    (fun y hy qy => (hF y hy).trans (not_true' (par y) qy))
  rw [kc_par, count_par, count_npar, m4b, mul_comm' (gates F + 1)] at k
  exact mul_cancel_le _ _ _ (Nat.mul_le_mul (pow2_pos n) (pow2_pos n)) k

/-! ## Families in the form of Pnp.Open.Computes -/

theorem read_shift (a : Nat -> Bool) : forall n k, read a (k + 1) n = read (fun i => a (i + 1)) k n
  | 0, _ => rfl
  | n + 1, k => by
    show a (k + 1) :: read a (k + 1 + 1) n = a (k + 1) :: read (fun i => a (i + 1)) (k + 1) n
    rw [read_shift a n (k + 1)]

theorem read_congr (a b : Nat -> Bool) (h : forall i, a i = b i) : forall n k, read a k n = read b k n
  | 0, _ => rfl
  | n + 1, k => by
    show a k :: read a (k + 1) n = b k :: read b (k + 1) n
    rw [h k, read_congr a b h n (k + 1)]

theorem read_gt : forall x : List Bool, read (gt x) 0 x.length = x
  | [] => rfl
  | b :: x => by
    show b :: read (gt (b :: x)) (0 + 1) x.length = b :: x
    rw [read_shift, read_congr (fun i => gt (b :: x) (i + 1)) (gt x) (fun _ => rfl), read_gt x]

/-- Parity families: if F n computes parity on inputs of length n (as in Pnp.Open.Computes),
then F (n+1) has at least (n+1)^2 leaves. -/
theorem parity_family (F : Nat -> Fm) (hF : forall n (a : Nat -> Bool), ev a (F n) = par (read a 0 n)) :
    forall n, (n + 1) * (n + 1) <= gates (F (n + 1)) + 1 := fun n =>
  parity_lower n (F (n + 1)) (fun x hx => by
    have hl : x.length = n + 1 := allBits_len (n + 1) x hx
    show ev (gt x) (F (n + 1)) = par x
    rw [hF (n + 1) (gt x), ← hl, read_gt x])

end Found.Pnp211

#print axioms Found.Pnp211.d1_symm
#print axioms Found.Pnp211.d1_flip
#print axioms Found.Pnp211.kc_swap
#print axioms Found.Pnp211.kc_le_left
#print axioms Found.Pnp211.kc_le_right
#print axioms Found.Pnp211.kc_zero
#print axioms Found.Pnp211.kc_splitQ
#print axioms Found.Pnp211.kc_splitP
#print axioms Found.Pnp211.count_split2
#print axioms Found.Pnp211.comb
#print axioms Found.Pnp211.khr
#print axioms Found.Pnp211.d1_par
#print axioms Found.Pnp211.count_d1
#print axioms Found.Pnp211.kc_par
#print axioms Found.Pnp211.count_par
#print axioms Found.Pnp211.count_npar
#print axioms Found.Pnp211.parity_lower
#print axioms Found.Pnp211.read_gt
#print axioms Found.Pnp211.parity_family
