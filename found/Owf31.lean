/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 31. found/Owf31 -- Cauchy--Schwarz for differences, in natural numbers (towards the
  leftover hash lemma, a step of HILL: one-way functions give generators).

    * cs_step: the pointwise inequality 2 u v <= u^2 + v^2 with u = a_i + b0, v = a0 + b_i;
    * cs2: for a list of n pairs (a_i, b_i),
        (S a)^2 + (S b)^2 + 2 n S(a b) <= n S(a^2) + n S(b^2) + 2 (S a)(S b),
      i.e. (S a - S b)^2 <= n S((a - b)^2) without subtraction.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp236
import found.Owf30

namespace Found.Owf31

open Found.Pnp218 (sG)
open Found.Pnp222 (sG_add sG_mulR sG_const sG_le_mem)

theorem cs_step (x y a0 b0 : Nat) :
    x * (2 * a0) + y * (2 * b0) + x * y * 2 + 2 * a0 * b0 <=
      x * x + y * y + (a0 * a0 + b0 * b0) + x * (2 * b0) + y * (2 * a0) := by
  have t := Found.Owf23.amgm (x + b0) (a0 + y)
  have e1 : (x + b0) * (a0 + y) + (x + b0) * (a0 + y) = x * (2 * a0) + y * (2 * b0) + x * y * 2 + 2 * a0 * b0 := by lib_nat
  have e2 : (x + b0) * (x + b0) + (a0 + y) * (a0 + y) = x * x + y * y + (a0 * a0 + b0 * b0) + x * (2 * b0) + y * (2 * a0) := by lib_nat
  rw [e1, e2] at t
  exact t

theorem cs2 {α : Type} (a b : α -> Nat) : forall l : List α,
    sG a l * sG a l + sG b l * sG b l + 2 * l.length * sG (fun i => a i * b i) l <=
      l.length * sG (fun i => a i * a i) l + l.length * sG (fun i => b i * b i) l + 2 * sG a l * sG b l
  | [] => Nat.le_refl 0
  | z :: l => by
    have ih := cs2 a b l
    -- the step inequality, summed over l
    have K0 := sG_le_mem
      (fun i => a i * (2 * a z) + b i * (2 * b z) + a i * b i * 2 + 2 * a z * b z)
      (fun i => a i * a i + b i * b i + (a z * a z + b z * b z) + a i * (2 * b z) + b i * (2 * a z)) l
      (fun i _ => cs_step (a i) (b i) (a z) (b z))
    rw [sG_add, sG_add, sG_add, sG_mulR, sG_mulR, sG_mulR, sG_const] at K0
    rw [sG_add, sG_add, sG_add, sG_add, sG_mulR, sG_mulR, sG_const] at K0
    show (a z + sG a l) * (a z + sG a l) + (b z + sG b l) * (b z + sG b l) +
        2 * (l.length + 1) * (a z * b z + sG (fun i => a i * b i) l) <=
      (l.length + 1) * (a z * a z + sG (fun i => a i * a i) l) + (l.length + 1) * (b z * b z + sG (fun i => b i * b i) l) +
        2 * (a z + sG a l) * (b z + sG b l)
    generalize sG a l = Sa at ih K0 ⊢
    generalize sG b l = Sb at ih K0 ⊢
    generalize sG (fun i => a i * b i) l = Sab at ih K0 ⊢
    generalize sG (fun i => a i * a i) l = Saa at ih K0 ⊢
    generalize sG (fun i => b i * b i) l = Sbb at ih K0 ⊢
    generalize l.length = n at ih K0 ⊢
    generalize a z = a0 at K0 ⊢
    generalize b z = b0 at K0 ⊢
    have t := Nat.add_le_add ih K0
    have e1 : (a0 + Sa) * (a0 + Sa) + (b0 + Sb) * (b0 + Sb) + 2 * (n + 1) * (a0 * b0 + Sab) =
        Sa * Sa + Sb * Sb + 2 * n * Sab + (Sa * (2 * a0) + Sb * (2 * b0) + Sab * 2 + n * (2 * a0 * b0)) +
          (a0 * a0 + b0 * b0 + 2 * a0 * b0) := by lib_nat
    have e2 : (n + 1) * (a0 * a0 + Saa) + (n + 1) * (b0 * b0 + Sbb) + 2 * (a0 + Sa) * (b0 + Sb) =
        n * Saa + n * Sbb + 2 * Sa * Sb + (Saa + Sbb + n * (a0 * a0 + b0 * b0) + Sa * (2 * b0) + Sb * (2 * a0)) +
          (a0 * a0 + b0 * b0 + 2 * a0 * b0) := by lib_nat
    have t2 := Nat.add_le_add_right t (a0 * a0 + b0 * b0 + 2 * a0 * b0)
    rw [← e1, ← e2] at t2
    exact t2

end Found.Owf31

#print axioms Found.Owf31.cs_step
#print axioms Found.Owf31.cs2
