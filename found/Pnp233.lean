/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 233. found/Pnp233 -- parity has De Morgan formulas with n^2 leaves for n = 2^k, so
  Khrapchenko's bound (Pnp211) is exact (O1 route).

    * par_app: parity of a concatenation;
    * posF, negF: x1 xor x2 = (x1 and not x2) or (not x1 and x2), applied to halves;
    * ev_posF, gates_posF: they compute parity and its negation with 4^k leaves;
    * parity_tight: for n = 2^k the least number of leaves of a formula for parity on n bits is
      n^2 (lower bound from Pnp211.parity_lower, a formula reaching it).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp232

namespace Found.Pnp233

open Found.Pnp1 (Fm ev gates read)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp211 (px par gt evL read_gt parity_lower)
open Found.Pnp231 (read_split)

theorem px_assoc (a b c : Bool) : px (px a b) c = px a (px b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem par_app : forall (l1 l2 : List Bool), par (l1 ++ l2) = px (par l1) (par l2)
  | [], l2 => by
    show par l2 = px false (par l2)
    rfl
  | b :: l1, l2 => by
    show px b (par (l1 ++ l2)) = px (px b (par l1)) (par l2)
    rw [par_app l1 l2, px_assoc]

def p2 : Nat -> Nat
  | 0 => 1
  | k + 1 => p2 k + p2 k

def posF : Nat -> Nat -> Fm
  | 0, s => .var s
  | k + 1, s => .or (.and (posF k s) (negF k (s + p2 k))) (.and (negF k s) (posF k (s + p2 k)))
where
  negF : Nat -> Nat -> Fm
  | 0, s => .neg (.var s)
  | k + 1, s => .or (.and (posF k s) (posF k (s + p2 k))) (.and (negF k s) (negF k (s + p2 k)))

theorem ev_both (a : Nat -> Bool) : forall k s,
    ev a (posF k s) = par (read a s (p2 k)) /\ ev a (posF.negF k s) = !(par (read a s (p2 k)))
  | 0, s => by
    refine And.intro ?_ ?_
    · show a s = px (a s) false
      cases a s <;> rfl
    · show (!(a s)) = !(px (a s) false)
      cases a s <;> rfl
  | k + 1, s => by
    have i1 := ev_both a k s
    have i2 := ev_both a k (s + p2 k)
    have hr : read a s (p2 k + p2 k) = read a s (p2 k) ++ read a (s + p2 k) (p2 k) := read_split a _ _ s
    refine And.intro ?_ ?_
    · show ((ev a (posF k s) && ev a (posF.negF k (s + p2 k))) || (ev a (posF.negF k s) && ev a (posF k (s + p2 k)))) =
        par (read a s (p2 k + p2 k))
      rw [i1.1, i1.2, i2.1, i2.2, hr, par_app]
      cases par (read a s (p2 k)) <;> cases par (read a (s + p2 k) (p2 k)) <;> rfl
    · show ((ev a (posF k s) && ev a (posF k (s + p2 k))) || (ev a (posF.negF k s) && ev a (posF.negF k (s + p2 k)))) =
        !(par (read a s (p2 k + p2 k)))
      rw [i1.1, i1.2, i2.1, i2.2, hr, par_app]
      cases par (read a s (p2 k)) <;> cases par (read a (s + p2 k) (p2 k)) <;> rfl

theorem gates_both : forall k s, gates (posF k s) + 1 = p2 k * p2 k /\ gates (posF.negF k s) + 1 = p2 k * p2 k
  | 0, _ => And.intro rfl rfl
  | k + 1, s => by
    have i1 := gates_both k s
    have i2 := gates_both k (s + p2 k)
    refine And.intro ?_ ?_
    · show gates (posF k s) + gates (posF.negF k (s + p2 k)) + 1 + (gates (posF.negF k s) + gates (posF k (s + p2 k)) + 1) + 1 + 1 =
        (p2 k + p2 k) * (p2 k + p2 k)
      generalize gates (posF k s) = A at i1 ⊢
      generalize gates (posF.negF k s) = B at i1 ⊢
      generalize gates (posF k (s + p2 k)) = C at i2 ⊢
      generalize gates (posF.negF k (s + p2 k)) = D at i2 ⊢
      generalize p2 k = P at i1 i2 ⊢
      have e : A + D + 1 + (B + C + 1) + 1 + 1 = (A + 1) + (D + 1) + (B + 1) + (C + 1) := by lib_nat
      rw [e, i1.1, i1.2, i2.1, i2.2]
      lib_nat
    · show gates (posF k s) + gates (posF k (s + p2 k)) + 1 + (gates (posF.negF k s) + gates (posF.negF k (s + p2 k)) + 1) + 1 + 1 =
        (p2 k + p2 k) * (p2 k + p2 k)
      generalize gates (posF k s) = A at i1 ⊢
      generalize gates (posF.negF k s) = B at i1 ⊢
      generalize gates (posF k (s + p2 k)) = C at i2 ⊢
      generalize gates (posF.negF k (s + p2 k)) = D at i2 ⊢
      generalize p2 k = P at i1 i2 ⊢
      have e : A + C + 1 + (B + D + 1) + 1 + 1 = (A + 1) + (C + 1) + (B + 1) + (D + 1) := by lib_nat
      rw [e, i1.1, i1.2, i2.1, i2.2]
      lib_nat

theorem p2_pos : forall k, 1 <= p2 k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.le_trans (p2_pos k) (Nat.le_add_right _ _)

/-- For n = 2^k, parity on n bits needs exactly n^2 leaves: every formula has at least n^2,
    and posF k 0 has exactly n^2. -/
theorem parity_tight (k : Nat) :
    (forall F : Fm, (forall x, InL x (allBits (p2 k)) -> evL F x = par x) -> p2 k * p2 k <= gates F + 1) /\
    (forall a, ev a (posF k 0) = par (read a 0 (p2 k))) /\ gates (posF k 0) + 1 = p2 k * p2 k := by
  refine And.intro (fun F hF => ?_) (And.intro (fun a => (ev_both a k 0).1) (gates_both k 0).1)
  cases k with
  | zero =>
    exact parity_lower 0 F hF
  | succ k =>
    have hpos : 1 <= p2 k := p2_pos k
    cases Found.Owf10.exists_add 1 (p2 k) hpos with
    | intro d hd =>
      have e : p2 (k + 1) = (d + d + 1) + 1 := by
        show p2 k + p2 k = d + d + 1 + 1
        rw [← hd]
        lib_nat
      rw [e] at hF ⊢
      exact parity_lower (d + d + 1) F hF

end Found.Pnp233

#print axioms Found.Pnp233.par_app
#print axioms Found.Pnp233.ev_both
#print axioms Found.Pnp233.gates_both
#print axioms Found.Pnp233.parity_tight
