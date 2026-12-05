/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 109. found/Pnp109 -- the interpolant is monotone (proof complexity ladder, step
  2: cutting planes; Pudlak 1997).

  If the shared assignment grows (every true variable stays true), the interpolant of every
  line does not decrease: the A-axioms give (P part off Q) + d - e, a sum of nonnegative
  multiples of shared variables, and sums, multiples and floor division are monotone. So the
  output "interp >= 0" is a monotone Boolean function of the shared variables; with
  interp_A / interp_B (Pnp108) it is 1 where A is satisfiable and 0 where B is. Proved:
    * vS_mono: the value of a part grows with the assignment;
    * zadd_mono, zmul_mono: sum and multiple keep the order of pairs;
    * interp_mono: the interpolant is monotone;
    * out_mono: the output interp >= 0 is monotone.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp108

namespace Found.Pnp109

open Found.Pnp65 (bv)
open Found.Pnp95 (sumI)
open Found.Pnp96 (sumI_le)
open Found.Pnp98 (mul_add' mul_le_r)
open Found.Pnp99 (add_cancel_r' mul_le_l')
open Found.Pnp102 (nth0 Line CPProof)
open Found.Pnp105 (zle zdiv zdiv_mono zle_refl)
open Found.Pnp107 (vS)
open Found.Pnp108 (interp selP nQ)
open Found.Pnp93 (add4)

/-- ap' is at least ap. -/
def LeA (ap ap' : Nat -> Bool) : Prop := forall i, ap i = true -> ap' i = true

theorem bv_mono (x y : Bool) (h : x = true -> y = true) : bv x <= bv y := by
  cases x with
  | false => exact Nat.zero_le _
  | true => rw [h rfl]; exact Nat.le_refl _

theorem vS_mono (m : Nat) (S : Nat -> Bool) (l : List Nat) (a a' : Nat -> Bool) (h : LeA a a') :
    vS m S l a <= vS m S l a' :=
  sumI_le _ _ m (fun i _ => mul_le_l' (mul_le_l' (bv_mono _ _ (h i)) _) _)

theorem zadd_mono (u v u' v' : Nat × Nat) (h1 : zle u u') (h2 : zle v v') :
    zle (u.1 + v.1, u.2 + v.2) (u'.1 + v'.1, u'.2 + v'.2) := by
  show (u.1 + v.1) + (u'.2 + v'.2) <= (u'.1 + v'.1) + (u.2 + v.2)
  rw [add4, add4 u'.1]
  exact Nat.add_le_add h1 h2

theorem zmul_mono (k : Nat) (u u' : Nat × Nat) (h : zle u u') : zle (k * u.1, k * u.2) (k * u'.1, k * u'.2) := by
  show k * u.1 + k * u'.2 <= k * u'.1 + k * u.2
  rw [<- mul_add', <- mul_add']
  exact mul_le_l' h k

theorem interp_mono (m : Nat) (F : List Line) (Q : Nat -> Bool) (isA : Line -> Bool) (ap ap' : Nat -> Bool)
    (hle : LeA ap ap') : forall (L : Line) (p : CPProof m F L),
      zle (interp m F Q isA ap p) (interp m F Q isA ap' p) := by
  intro L p
  induction p with
  | ax L h =>
    show zle (selP (isA L) (vS m (nQ Q) L.P ap + L.d, L.e) (0, 0)) (selP (isA L) (vS m (nQ Q) L.P ap' + L.d, L.e) (0, 0))
    cases isA L with
    | true =>
      show vS m (nQ Q) L.P ap + L.d + L.e <= vS m (nQ Q) L.P ap' + L.d + L.e
      exact Nat.add_le_add_right (Nat.add_le_add_right (vS_mono m _ _ ap ap' hle) _) _
    | false => exact zle_refl _
  | nonneg i => exact zle_refl _
  | le1 i =>
    show zle (selP (Q i) (1, 0) (0, 0)) (selP (Q i) (1, 0) (0, 0))
    exact zle_refl _
  | add A B p q ihp ihq => exact zadd_mono _ _ _ _ ihp ihq
  | mul k A p ih => exact zmul_mono k _ _ ih
  | div c A B p h ih =>
    cases c with
    | zero => exact absurd h.pos (Nat.not_succ_le_zero 0)
    | succ c' => exact zdiv_mono c' _ _ ih

/-- The output: interp >= 0. -/
def out (E : Nat × Nat) : Bool := Nat.ble E.2 E.1

theorem out_mono (E E' : Nat × Nat) (h : zle E E') (ho : out E = true) : out E' = true := by
  have a : E.2 <= E.1 := Nat.le_of_ble_eq_true ho
  have b : E.1 + E'.2 <= E'.1 + E.2 := h
  have c : E'.2 + E.1 <= E'.1 + E.1 := by
    rw [Nat.add_comm E'.2]
    exact Nat.le_trans b (Nat.add_le_add_left a _)
  exact Nat.ble_eq_true_of_le (add_cancel_r' _ c)

end Found.Pnp109

#print axioms Found.Pnp109.bv_mono
#print axioms Found.Pnp109.vS_mono
#print axioms Found.Pnp109.zadd_mono
#print axioms Found.Pnp109.zmul_mono
#print axioms Found.Pnp109.interp_mono
#print axioms Found.Pnp109.out_mono
