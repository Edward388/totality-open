/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 103. found/Owf103 -- the mass outside the two windows.  A string w that is not
  Chebyshev-bad (piece 90) has its block sum within D / 2^K of the mean t A1 / 2^K on both sides,
  so with the window bounds placed beyond the mean
      t A1 + D <= U 2^K     gives   bsum <= U,
      L 2^K + D <= t A1     gives   L <= bsum,
  and the strings outside the pseudo window (piece 101) or the real window (piece 102) are bad
  for one of at most two block weights:
      #(outside pwin) * D^2 <= t A2 2^K 2^(bl K t) + t A2' 2^K 2^(bl K t),
      #(outside rwin) * D^2 <= t A2 2^K 2^(bl K t).
    * or_false, good_up, good_lo: reading a good string;
    * count_or_le, cheb_drop: counting tools;
    * out_pwin, pwin_mass: the pseudo window;
    * out_rwin, rwin_mass: the real window.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf102

namespace Found.Owf103

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_add)
open Found.Owf10 (sumL_bv)
open Found.Owf37 (tk)
open Found.Owf48 (ble_t ble_f)
open Found.Owf83 (bl bsum)
open Found.Owf90 (badG cheb_gen)
open Found.Owf94 (pcB)
open Found.Owf100 (gS)
open Found.Owf101 (gRh pwin)
open Found.Owf102 (rwin)

theorem or_false (a b : Bool) (h : (a || b) = false) : a = false /\ b = false := by
  cases a with
  | true => exact Bool.noConfusion h
  | false => exact And.intro rfl h

theorem good_up (K t A1 D U : Nat) (g : List Bool -> Nat) (w : List Bool) (hb : badG K t A1 D g w = false)
    (hU : t * A1 + D <= U * pow2 K) : bsum K g t w <= U := by
  have h1 := ble_f _ _ (or_false _ _ hb).1
  cases Nat.lt_or_ge U (bsum K g t w) with
  | inr h => exact h
  | inl h =>
    exfalso
    have h2 : U * pow2 K <= bsum K g t w * pow2 K := Nat.mul_le_mul_right _ (Nat.le_of_lt h)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 (Nat.le_trans hU h2))

theorem good_lo (K t A1 D L : Nat) (g : List Bool -> Nat) (w : List Bool) (hb : badG K t A1 D g w = false)
    (hL : L * pow2 K + D <= t * A1) : L <= bsum K g t w := by
  have h1 := ble_f _ _ (or_false _ _ hb).2
  cases Nat.lt_or_ge (bsum K g t w) L with
  | inr h => exact h
  | inl h =>
    exfalso
    have h2 : bsum K g t w * pow2 K + D <= L * pow2 K + D :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_lt h)) D
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 hL))

theorem count_or_le (g g1 g2 : List Bool -> Bool) (hg : forall x, g x = true -> g1 x = true \/ g2 x = true) :
    forall A : List (List Bool), count g A <= count g1 A + count g2 A := by
  intro A
  rw [← sumL_bv, ← sumL_bv, ← sumL_bv, ← sumL_add]
  refine sumL_mono _ _ _ (fun x _ => ?_)
  cases e : g x with
  | false => exact Nat.zero_le _
  | true =>
    cases hg x e with
    | inl h1 => rw [h1]; exact Nat.le_add_right _ _
    | inr h2 => rw [h2]; exact Nat.le_add_left _ _

/-- Chebyshev with the mean term dropped. -/
theorem cheb_drop (K t D : Nat) (g : List Bool -> Nat) :
    count (badG K t (sumL g (allBits K)) D g) (allBits (bl K t)) * (D * D) <=
      t * sumL (fun u => g u * g u) (allBits K) * pow2 K * pow2 (bl K t) :=
  Nat.le_trans (Nat.le_add_right _ _) (cheb_gen K t D g)

section pseudo
variable (F : List Bool -> List Bool) (N : Nat) (P : List Bool -> Bool) (R T S t D : Nat)

/-- Outside the pseudo window one of the two block weights is bad. -/
theorem out_pwin
    (hU : t * sumL (gRh (gS F N) R) (allBits (N + (N + 1))) + D <= (R * T) * pow2 (N + (N + 1)))
    (hL : S * pow2 (N + (N + 1)) + D <= t * sumL (fun u => bv (P (tk N u))) (allBits (N + (N + 1))))
    (W : List Bool) (hW : (!(pwin F N P R T S t W)) = true) :
    badG (N + (N + 1)) t (sumL (gRh (gS F N) R) (allBits (N + (N + 1)))) D (gRh (gS F N) R) W = true \/
      badG (N + (N + 1)) t (sumL (fun u => bv (P (tk N u))) (allBits (N + (N + 1)))) D
        (fun u => bv (P (tk N u))) W = true := by
  cases e1 : badG (N + (N + 1)) t (sumL (gRh (gS F N) R) (allBits (N + (N + 1)))) D (gRh (gS F N) R) W with
  | true => exact Or.inl rfl
  | false =>
    cases e2 : badG (N + (N + 1)) t (sumL (fun u => bv (P (tk N u))) (allBits (N + (N + 1)))) D
        (fun u => bv (P (tk N u))) W with
    | true => exact Or.inr rfl
    | false =>
      exfalso
      have u1 := good_up _ _ _ _ _ _ W e1 hU
      have l1 := good_lo _ _ _ _ _ _ W e2 hL
      have hp : pwin F N P R T S t W = true := by
        unfold pwin
        rw [Nat.ble_eq_true_of_le u1, Nat.ble_eq_true_of_le l1]
        rfl
      rw [hp] at hW
      exact Bool.noConfusion hW

/-- The mass outside the pseudo window. -/
theorem pwin_mass
    (hU : t * sumL (gRh (gS F N) R) (allBits (N + (N + 1))) + D <= (R * T) * pow2 (N + (N + 1)))
    (hL : S * pow2 (N + (N + 1)) + D <= t * sumL (fun u => bv (P (tk N u))) (allBits (N + (N + 1)))) :
    count (fun W => !(pwin F N P R T S t W)) (allBits (bl (N + (N + 1)) t)) * (D * D) <=
      t * sumL (fun u => gRh (gS F N) R u * gRh (gS F N) R u) (allBits (N + (N + 1))) *
          pow2 (N + (N + 1)) * pow2 (bl (N + (N + 1)) t) +
        t * sumL (fun u => bv (P (tk N u)) * bv (P (tk N u))) (allBits (N + (N + 1))) *
          pow2 (N + (N + 1)) * pow2 (bl (N + (N + 1)) t) := by
  have h := count_or_le _ _ _ (fun W hW => out_pwin F N P R T S t D hU hL W hW) (allBits (bl (N + (N + 1)) t))
  refine Nat.le_trans (Nat.mul_le_mul_right _ h) ?_
  rw [Found.Owf3.add_mul']
  exact Nat.add_le_add (cheb_drop _ _ _ _) (cheb_drop _ _ _ _)

end pseudo

section real
variable (G : List Bool -> List Bool) (K R Lam t D : Nat)

theorem out_rwin
    (hL : (R * Lam + t) * pow2 K + D <= t * sumL (gRh (pcB G K) R) (allBits K))
    (W : List Bool) (hW : (!(rwin G K R Lam t W)) = true) :
    badG K t (sumL (gRh (pcB G K) R) (allBits K)) D (gRh (pcB G K) R) W = true := by
  cases e1 : badG K t (sumL (gRh (pcB G K) R) (allBits K)) D (gRh (pcB G K) R) W with
  | true => rfl
  | false =>
    exfalso
    have l1 := good_lo _ _ _ _ _ _ W e1 hL
    have hp : rwin G K R Lam t W = true := by
      unfold rwin
      rw [Nat.ble_eq_true_of_le l1]
    rw [hp] at hW
    exact Bool.noConfusion hW

/-- The mass outside the real window. -/
theorem rwin_mass
    (hL : (R * Lam + t) * pow2 K + D <= t * sumL (gRh (pcB G K) R) (allBits K)) :
    count (fun W => !(rwin G K R Lam t W)) (allBits (bl K t)) * (D * D) <=
      t * sumL (fun u => gRh (pcB G K) R u * gRh (pcB G K) R u) (allBits K) * pow2 K * pow2 (bl K t) := by
  have h : count (fun W => !(rwin G K R Lam t W)) (allBits (bl K t)) <=
      count (badG K t (sumL (gRh (pcB G K) R) (allBits K)) D (gRh (pcB G K) R)) (allBits (bl K t)) +
        count (fun _ => false) (allBits (bl K t)) :=
    count_or_le _ _ _ (fun W hW => Or.inl (out_rwin G K R Lam t D hL W hW)) _
  have h0 : forall A : List (List Bool), count (fun _ => false) A = 0 := by
    intro A
    induction A with
    | nil => rfl
    | cons _ _ ih => exact ih
  rw [h0, Nat.add_zero] at h
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (cheb_drop _ _ _ _)

end real

end Found.Owf103

#print axioms Found.Owf103.or_false
#print axioms Found.Owf103.good_up
#print axioms Found.Owf103.good_lo
#print axioms Found.Owf103.count_or_le
#print axioms Found.Owf103.cheb_drop
#print axioms Found.Owf103.out_pwin
#print axioms Found.Owf103.pwin_mass
#print axioms Found.Owf103.out_rwin
#print axioms Found.Owf103.rwin_mass
