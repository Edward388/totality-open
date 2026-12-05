/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 92. found/Pnp92 -- the swap keeps maps critical, and a clause that loses pigeon i
  but not pigeon i' covers the pair (i, hole of i') (proof complexity ladder, step 1:
  general resolution).

  Proved:
    * swap_crit: if g is critical for i and i' is a remaining pigeon (i' <> i) with hole j,
      then swapM g i i' j is critical for i';
    * cov_of_pigs: if g is critical for i and falsifies C, and C cannot lose i', then C holds
      (true, x(i, j)) or (false, x(i', j)) where j is the hole of i' under g.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp91

namespace Found.Pnp92

open Found.RootComp (Clause evalClause)
open Found.Pnp62 (memL)
open Found.Pnp65 (var)
open Found.Pnp87 (asgP Inj)
open Found.Pnp88 (swapM selOpt swap_cov)
open Found.Pnp90 (Crit)
open Found.Pnp91 (pigsB pigs_complete)

theorem sw_i (g : Nat -> Option Nat) (i i' j : Nat) : swapM g i i' j i = some j := by
  show selOpt (Nat.beq i i) (some j) _ = some j
  rw [Found.Pnp62.beq_refl]; rfl

theorem sw_i' (g : Nat -> Option Nat) (i i' j : Nat) (h : Nat.beq i' i = false) : swapM g i i' j i' = none := by
  show selOpt (Nat.beq i' i) (some j) (selOpt (Nat.beq i' i') none (g i')) = none
  rw [h, Found.Pnp62.beq_refl]; rfl

theorem sw_other (g : Nat -> Option Nat) (i i' j a : Nat) (h1 : Nat.beq a i = false) (h2 : Nat.beq a i' = false) :
    swapM g i i' j a = g a := by
  show selOpt (Nat.beq a i) (some j) (selOpt (Nat.beq a i') none (g a)) = g a
  rw [h1, h2]; rfl

theorem swap_crit (n : Nat) (rho : Nat -> Option Nat) (i i' j : Nat) (g : Nat -> Option Nat) (hc : Crit n rho i g)
    (hi' : i' < n + 1) (hne : Nat.beq i' i = false) (hr : rho i' = none) (hj : g i' = some j) :
    Crit n rho i' (swapM g i i' j) := by
  have jn : j < n := hc.rng i' j hi' hj
  have hne' : Nat.beq i i' = false := Found.Pnp70.nsym i' i hne
  refine Crit.mk (sw_i' g i i' j hne) hr hi' ?_ ?_ ?_ ?_
  · intro a ha hai hra
    cases e : Nat.beq a i with
    | true =>
      rw [Found.Pnp2.beq_eq a i e, sw_i]
      exact Exists.intro j (And.intro rfl jn)
    | false =>
      rw [sw_other g i i' j a e hai]
      exact hc.free a ha e hra
  · intro a c ha hai hra
    cases e : Nat.beq a i with
    | true =>
      rw [Found.Pnp2.beq_eq a i e, hc.ri] at hra
      cases hra
    | false =>
      rw [sw_other g i i' j a e hai]
      exact hc.fixed a c ha e hra
  · intro a b c ha hb h1 h2
    -- values: i -> j, i' -> none, others -> g
    have val : forall x, x < n + 1 -> swapM g i i' j x = some c ->
        (x = i /\ c = j) \/ (Nat.beq x i = false /\ Nat.beq x i' = false /\ g x = some c) := by
      intro x hx hxc
      cases ex : Nat.beq x i with
      | true =>
        rw [Found.Pnp2.beq_eq x i ex, sw_i] at hxc
        exact Or.inl (And.intro (Found.Pnp2.beq_eq x i ex) (Option.some.inj hxc).symm)
      | false =>
        cases ex' : Nat.beq x i' with
        | true =>
          rw [Found.Pnp2.beq_eq x i' ex', sw_i' g i i' j hne] at hxc
          cases hxc
        | false =>
          rw [sw_other g i i' j x ex ex'] at hxc
          exact Or.inr (And.intro rfl (And.intro rfl hxc))
    cases val a ha h1 with
    | inl va =>
      cases val b hb h2 with
      | inl vb => rw [va.1, vb.1]
      | inr vb =>
        rw [va.2] at vb
        have e := hc.inj b i' j hb hi' vb.2.2 hj
        rw [e, Found.Pnp62.beq_refl] at vb
        exact Bool.noConfusion vb.2.1
    | inr va =>
      cases val b hb h2 with
      | inl vb =>
        rw [vb.2] at va
        have e := hc.inj a i' j ha hi' va.2.2 hj
        rw [e, Found.Pnp62.beq_refl] at va
        exact Bool.noConfusion va.2.1
      | inr vb => exact hc.inj a b c ha hb va.2.2 vb.2.2
  · intro a c ha hac
    cases e : Nat.beq a i with
    | true =>
      rw [Found.Pnp2.beq_eq a i e, sw_i] at hac
      rw [(Option.some.inj hac).symm]
      exact jn
    | false =>
      cases e' : Nat.beq a i' with
      | true =>
        rw [Found.Pnp2.beq_eq a i' e', sw_i' g i i' j hne] at hac
        cases hac
      | false =>
        rw [sw_other g i i' j a e e'] at hac
        exact hc.rng a c ha hac

theorem cov_of_pigs (n : Nat) (rho : Nat -> Option Nat) (C : Clause) (i i' j : Nat) (g : Nat -> Option Nat)
    (hc : Crit n rho i g) (hf : evalClause (asgP n g) C = false)
    (hi' : i' < n + 1) (hne : Nat.beq i' i = false) (hr : rho i' = none) (hj : g i' = some j)
    (hnot : pigsB n rho C i' = false) :
    memL (true, var n i j) C = true \/ memL (false, var n i' j) C = true := by
  cases e : evalClause (asgP n (swapM g i i' j)) C with
  | false =>
    have t := pigs_complete n rho C i' _ (swap_crit n rho i i' j g hc hi' hne hr hj) e
    rw [hnot] at t
    exact Bool.noConfusion t
  | true => exact swap_cov n g i i' j hc.gi hj C hf e

end Found.Pnp92

#print axioms Found.Pnp92.sw_i
#print axioms Found.Pnp92.sw_i'
#print axioms Found.Pnp92.sw_other
#print axioms Found.Pnp92.swap_crit
#print axioms Found.Pnp92.cov_of_pigs
