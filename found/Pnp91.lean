/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 91. found/Pnp91 -- the pigeons a clause can lose, as a Bool search (proof
  complexity ladder, step 1: general resolution).

  pigsB n rho C i: some critical map for i (relative to the restriction rho) falsifies C.
  It is computed by searching allMaps (Pnp89), so no classical logic is needed. Proved:
    * asg_congr: asgP n g depends on g only below n + 1;
    * pigs_sound, pigs_complete: pigsB is true exactly when some critical map falsifies C;
    * pigs_res: a resolvent can lose only pigeons one of its premises can lose;
    * pigs_axiom: a clause of PHP(n + 1, n) can lose at most one pigeon.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp90

namespace Found.Pnp91

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF)
open Found.Pnp62 (memL memC ResOK res_sound cnf_mem)
open Found.Pnp65 (var)
open Found.Pnp66 (pcl PHP findIJ findIJ_some memC_app pigeons_mem holes_mem)
open Found.Pnp87 (decA asgP Inj pcl_true holes_true)
open Found.Pnp89 (nthO allMaps anyM anyM_true anyM_of allMaps_complete)
open Found.Pnp90 (critB critF Crit critF_sound crit_list)

def pigsB (n : Nat) (rho : Nat -> Option Nat) (C : Clause) (i : Nat) : Bool :=
  anyM (fun l => critB n rho i l && !evalClause (asgP n (nthO l)) C) (allMaps n (n + 1))

theorem asg_congr (n : Nat) (g g' : Nat -> Option Nat) (he : forall a, a < n + 1 -> g a = g' a) (v : Nat) :
    asgP n g v = asgP n g' v := by
  show decA g (findIJ n v (n + 1)) = decA g' (findIJ n v (n + 1))
  cases e : findIJ n v (n + 1) with
  | none => rfl
  | some p =>
    cases p with
    | mk a b =>
      have t := findIJ_some n v (n + 1) a b e
      show Found.Pnp87.optEq (g a) b = Found.Pnp87.optEq (g' a) b
      rw [he a t.1]

theorem eval_congr (a a' : Nat -> Bool) (he : forall v, a v = a' v) : forall C : Clause, evalClause a C = evalClause a' C
  | [] => rfl
  | l :: C => by
    show (evalLit a l || evalClause a C) = (evalLit a' l || evalClause a' C)
    rw [eval_congr a a' he C]
    show ((match l.1 with | true => a l.2 | false => !(a l.2)) || _) = ((match l.1 with | true => a' l.2 | false => !(a' l.2)) || _)
    rw [he l.2]

theorem not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact Bool.noConfusion h

theorem pigs_sound (n : Nat) (rho : Nat -> Option Nat) (C : Clause) (i : Nat) (h : pigsB n rho C i = true) :
    Exists fun g => Crit n rho i g /\ evalClause (asgP n g) C = false :=
  match anyM_true _ _ h with
  | Exists.intro l hl =>
    Exists.intro (nthO l) (And.intro (critF_sound n rho i _ (Found.Pnp62.and_l hl.2))
      (not_true (Found.Pnp62.and_r hl.2)))

theorem pigs_complete (n : Nat) (rho : Nat -> Option Nat) (C : Clause) (i : Nat) (g : Nat -> Option Nat)
    (hc : Crit n rho i g) (hf : evalClause (asgP n g) C = false) : pigsB n rho C i = true := by
  have cl := crit_list n rho i g hc
  have mem := allMaps_complete n _ cl.2.1
  rw [cl.2.2.1] at mem
  refine anyM_of _ _ ?_ _ mem
  have ev : evalClause (asgP n (nthO (Found.Pnp90.listFrom g 0 (n + 1)))) C = false := by
    rw [eval_congr _ (asgP n g) (fun v => asg_congr n _ g cl.2.2.2 v) C]
    exact hf
  rw [cl.1, ev]
  rfl

theorem pigs_res (n : Nat) (rho : Nat -> Option Nat) (C1 C2 R : Clause) (v : Nat) (hr : ResOK C1 C2 v R)
    (i : Nat) (h : pigsB n rho R i = true) : pigsB n rho C1 i = true \/ pigsB n rho C2 i = true := by
  cases pigs_sound n rho R i h with
  | intro g hg =>
    cases e1 : evalClause (asgP n g) C1 with
    | false => exact Or.inl (pigs_complete n rho C1 i g hg.1 e1)
    | true =>
      cases e2 : evalClause (asgP n g) C2 with
      | false => exact Or.inr (pigs_complete n rho C2 i g hg.1 e2)
      | true =>
        have t := res_sound (asgP n g) C1 C2 R v hr e1 e2
        rw [hg.2] at t
        exact Bool.noConfusion t

/-- Under a critical map every hole clause holds and every pigeon clause but that of i. -/
theorem crit_pcl (n : Nat) (rho : Nat -> Option Nat) (i : Nat) (g : Nat -> Option Nat) (hc : Crit n rho i g)
    (i0 : Nat) (hi0 : i0 < n + 1) (hne : Nat.beq i0 i = false) : evalClause (asgP n g) (pcl n i0 n) = true := by
  cases er : rho i0 with
  | none =>
    cases hc.free i0 hi0 hne er with
    | intro j hj => exact pcl_true n g i0 hi0 j hj.1 n hj.2 (Nat.le_refl n)
  | some j =>
    have hg := hc.fixed i0 j hi0 hne er
    exact pcl_true n g i0 hi0 j hg n (hc.rng i0 j hi0 hg) (Nat.le_refl n)

theorem pigs_axiom (n : Nat) (rho : Nat -> Option Nat) (C : Clause) (hm : memC C (PHP n) = true)
    (i i' : Nat) (h : pigsB n rho C i = true) (h' : pigsB n rho C i' = true) : i = i' := by
  cases memC_app C _ _ hm with
  | inl hp =>
    cases pigeons_mem n C (n + 1) hp with
    | intro i0 hi0 =>
      have one : forall k, pigsB n rho C k = true -> k = i0 := by
        intro k hk
        cases pigs_sound n rho C k hk with
        | intro g hg =>
          cases e : Nat.beq i0 k with
          | true => exact (Found.Pnp2.beq_eq i0 k e).symm
          | false =>
            have t := crit_pcl n rho k g hg.1 i0 hi0.1 e
            rw [hi0.2] at hg
            rw [hg.2] at t
            exact Bool.noConfusion t
      rw [one i h, one i' h']
  | inr hh =>
    cases pigs_sound n rho C i h with
    | intro g hg =>
      have t := cnf_mem (asgP n g) C _ (holes_true n g hg.1.inj n (Nat.le_refl n)) hh
      rw [hg.2] at t
      exact Bool.noConfusion t

end Found.Pnp91

#print axioms Found.Pnp91.asg_congr
#print axioms Found.Pnp91.eval_congr
#print axioms Found.Pnp91.not_true
#print axioms Found.Pnp91.pigs_sound
#print axioms Found.Pnp91.pigs_complete
#print axioms Found.Pnp91.pigs_res
#print axioms Found.Pnp91.crit_pcl
#print axioms Found.Pnp91.pigs_axiom
