/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 219. found/Pnp219 -- averaged shrinkage, part 2 (O1 route, towards Andreev).

    * avg_shrink: for a node e0 = (F, V) with Inv (q + t) e0, the level t of all restriction
      sequences has S_t (total leaves) and N_t (number of nodes) with
        S_t <= N_t + D,   D^2 (q+t)^3 <= lv(F)^2 q^3 N_t^2,
      i.e. the average formula size after t fixings is at most 1 + (q/(q+t))^{3/2} lv F.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp218

namespace Found.Pnp219

open Found.Pnp212 (G lv)
open Found.Pnp214 (tri)
open Found.Pnp215 (add_cancel_r)
open Found.Pnp216 (cb)
open Found.Pnp218 (Nd lvl Inv sG lvl_inv level_sum level_cnt)

def S (e0 : Nd) (t : Nat) : Nat := sG (fun x => lv x.1) (lvl e0 t)
def N (e0 : Nd) (t : Nat) : Nat := sG (fun _ => 1) (lvl e0 t)

theorem avg_shrink (e0 : Nd) : forall (t q : Nat), Inv (q + t) e0 ->
    Exists fun D => S e0 t <= N e0 t + D /\
      D * D * cb (q + t) <= lv e0.1 * lv e0.1 * cb q * (N e0 t * N e0 t)
  | 0, q, _ => by
    refine Exists.intro (lv e0.1) (And.intro ?_ ?_)
    · show lv e0.1 + 0 <= (1 + 0) + lv e0.1
      exact Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) (Nat.le_add_left _ _)
    · show lv e0.1 * lv e0.1 * cb q <= lv e0.1 * lv e0.1 * cb q * ((1 + 0) * (1 + 0))
      exact Nat.le_of_eq (by lib_nat)
  | t + 1, q, h => by
    have h' : Inv ((q + 1) + t) e0 := by rw [Nat.add_right_comm]; exact h
    have hall := lvl_inv e0 t (q + 1) h'
    have hs := level_sum (q + 1) (lvl e0 t) hall
    have hc := level_cnt (q + 1) (lvl e0 t) hall
    cases avg_shrink e0 t (q + 1) h' with
    | intro D hD =>
      have hS1 : S e0 (t + 1) + tri (S e0 t) <= (q + 1) * (S e0 t + S e0 t) + N e0 t := hs
      have hN1 : N e0 (t + 1) = (q + 1) * 2 * N e0 t := hc
      have hM : cb (q + (t + 1)) = cb (q + 1 + t) := by rw [Nat.add_right_comm q 1 t]; rfl
      rw [hM, hN1]
      cases q with
      | zero =>
        refine Exists.intro 0 (And.intro ?_ ?_)
        · have e1 : (0 + 1) * (S e0 t + S e0 t) + N e0 t = N e0 t + (S e0 t + S e0 t) := by lib_nat
          have e2 : S e0 (t + 1) + tri (S e0 t) = S e0 (t + 1) + S e0 t + (S e0 t + S e0 t) := by unfold tri; lib_nat
          rw [e1, e2] at hS1
          have h3 : S e0 (t + 1) <= N e0 t :=
            Nat.le_trans (Nat.le_add_right _ (S e0 t)) (add_cancel_r _ _ _ hS1)
          have e3 : N e0 t + N e0 t = (0 + 1) * 2 * N e0 t + 0 := by lib_nat
          exact Nat.le_trans h3 (Nat.le_trans (Nat.le_add_left (N e0 t) (N e0 t)) (Nat.le_of_eq e3))
        · have e4 : 0 * 0 * cb (0 + 1 + t) = 0 := by lib_nat
          exact Nat.le_trans (Nat.le_of_eq e4) (Nat.zero_le _)
      | succ p =>
        refine Exists.intro ((2 * p + 1) * D) (And.intro ?_ ?_)
        · have e1 : (p + 1 + 1) * (S e0 t + S e0 t) + N e0 t = ((2 * p + 1) * S e0 t + N e0 t) + tri (S e0 t) := by
            unfold tri; lib_nat
          rw [e1] at hS1
          have h3 : S e0 (t + 1) <= (2 * p + 1) * S e0 t + N e0 t := add_cancel_r _ _ _ hS1
          have h4 : (2 * p + 1) * S e0 t + N e0 t <= (2 * p + 1) * (N e0 t + D) + N e0 t :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hD.1) _
          have e2 : (2 * p + 1) * (N e0 t + D) + N e0 t + (N e0 t + N e0 t) =
              (p + 1 + 1) * 2 * N e0 t + (2 * p + 1) * D := by lib_nat
          exact Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e2)))
        · have h5 : (2 * p + 1) * D * ((2 * p + 1) * D) * cb (p + 1 + 1 + t) <=
              ((2 * p + 1) * (2 * p + 1)) * (lv e0.1 * lv e0.1 * cb (p + 1 + 1) * (N e0 t * N e0 t)) := by
            have e3 : (2 * p + 1) * D * ((2 * p + 1) * D) * cb (p + 1 + 1 + t) =
                ((2 * p + 1) * (2 * p + 1)) * (D * D * cb (p + 1 + 1 + t)) := by lib_nat
            rw [e3]
            exact Nat.mul_le_mul_left _ hD.2
          have e4 : ((2 * p + 1) * (2 * p + 1)) * (lv e0.1 * lv e0.1 * cb (p + 1 + 1) * (N e0 t * N e0 t)) =
              lv e0.1 * lv e0.1 * (N e0 t * N e0 t) * ((2 * p + 1) * (2 * p + 1) * ((p + 2) * (p + 2) * (p + 2))) := by
            unfold cb; lib_nat
          have e5 : lv e0.1 * lv e0.1 * (N e0 t * N e0 t) * ((2 * p + 1) * (2 * p + 1) * ((p + 2) * (p + 2) * (p + 2))) +
              lv e0.1 * lv e0.1 * (N e0 t * N e0 t) * ((3 * p + 2) * ((p + 2) * (p + 2))) =
              lv e0.1 * lv e0.1 * cb (p + 1) * ((p + 1 + 1) * 2 * N e0 t * ((p + 1 + 1) * 2 * N e0 t)) := by
            unfold cb; lib_nat
          rw [e4] at h5
          exact Nat.le_trans h5 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e5))

end Found.Pnp219

#print axioms Found.Pnp219.avg_shrink
