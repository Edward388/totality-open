/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 96. found/Pnp96 -- extending a restriction by one pigeon-hole pair (proof
  complexity ladder, step 1: general resolution; the restriction step of Beame--Pitassi).

  ext rho i j fixes the remaining pigeon i in the free hole j. Proved:
    * anyI_ex: a true bounded disjunction has a witness;
    * good_ext, rem_ext, free_ext: ext keeps rho good and removes one remaining pigeon and
      one free hole;
    * crit_back, pigs_back, cntP_back: a map critical for ext rho i j is critical for rho, so
      a clause loses no new pigeon;
    * kill: a clause covering (i, j) loses no pigeon under ext rho i j;
    * covCnt_back: the covered pair count does not grow.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp95

namespace Found.Pnp96

open Found.RootComp (Clause evalClause evalLit)
open Found.Pnp62 (memL of_mem)
open Found.Pnp65 (var cntI bv anyI anyI_true anyI_false anyI_congr cntI_le cntI_zero)
open Found.Pnp87 (optEq optEq_of optEq_some asgP asg_var)
open Found.Pnp88 (selOpt)
open Found.Pnp90 (Crit isNone isNone_eq)
open Found.Pnp91 (pigsB pigs_sound pigs_complete not_true)
open Found.Pnp93 (cntP)
open Found.Pnp94 (freeH remP Good cntI_off cntI_agree freeH_not)
open Found.Pnp95 (covB sumI rowC covCnt)

def ext (rho : Nat -> Option Nat) (i j : Nat) : Nat -> Option Nat :=
  fun a => selOpt (Nat.beq a i) (some j) (rho a)

theorem ext_i (rho : Nat -> Option Nat) (i j : Nat) : ext rho i j i = some j := by
  show selOpt (Nat.beq i i) (some j) (rho i) = some j
  rw [Found.Pnp62.beq_refl]; rfl

theorem ext_o (rho : Nat -> Option Nat) (i j a : Nat) (h : Nat.beq a i = false) : ext rho i j a = rho a := by
  show selOpt (Nat.beq a i) (some j) (rho a) = rho a
  rw [h]; rfl

theorem anyI_ex (g : Nat -> Bool) : forall k, anyI g k = true -> Exists fun j => j < k /\ g j = true
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    have h' : (anyI g k || g k) = true := h
    cases e : anyI g k with
    | true =>
      cases anyI_ex g k e with
      | intro j hj => exact Exists.intro j (And.intro (Nat.lt_succ_of_lt hj.1) hj.2)
    | false =>
      rw [e] at h'
      exact Exists.intro k (And.intro (Nat.lt_succ_self k) h')

theorem ne_of_rho (rho : Nat -> Option Nat) (i a c : Nat) (hr : rho i = none) (ha : rho a = some c) :
    Nat.beq a i = false :=
  Found.Pnp2.beq_false_of_ne a i (fun e => by rw [e, hr] at ha; cases ha)

/-- Free holes under ext: all those of rho but j. -/
theorem freeH_ext (n : Nat) (rho : Nat -> Option Nat) (i j : Nat) (hr : rho i = none) (j' : Nat)
    (hj : Nat.beq j' j = false) : freeH n (ext rho i j) j' = freeH n rho j' := by
  have t : anyI (fun a => optEq (ext rho i j a) j') (n + 1) = anyI (fun a => optEq (rho a) j') (n + 1) := by
    refine anyI_congr _ _ (n + 1) ?_
    intro a _
    show optEq (ext rho i j a) j' = optEq (rho a) j'
    cases ea : Nat.beq a i with
    | false => rw [ext_o rho i j a ea]
    | true =>
      rw [Found.Pnp2.beq_eq a i ea, ext_i, hr]
      exact Found.Pnp70.nsym j' j hj
  show (!(anyI (fun a => optEq (ext rho i j a) j') (n + 1))) = (!(anyI (fun a => optEq (rho a) j') (n + 1)))
  rw [t]

theorem freeH_ext_j (n : Nat) (rho : Nat -> Option Nat) (i j : Nat) (hi : i < n + 1) :
    freeH n (ext rho i j) j = false := by
  have t : anyI (fun a => optEq (ext rho i j a) j) (n + 1) = true := by
    refine anyI_true _ i ?_ (n + 1) hi
    show optEq (ext rho i j i) j = true
    rw [ext_i]; exact optEq_of _ j rfl
  show (!(anyI (fun a => optEq (ext rho i j a) j) (n + 1))) = false
  rw [t]; rfl

theorem rem_ext (n : Nat) (rho : Nat -> Option Nat) (i j : Nat) (hi : i < n + 1) (hr : rho i = none) :
    cntI (remP rho) (n + 1) = cntI (remP (ext rho i j)) (n + 1) + 1 := by
  refine cntI_off _ _ i ?_ ?_ ?_ (n + 1) hi
  · show isNone (rho i) = true
    rw [hr]; rfl
  · show isNone (ext rho i j i) = false
    rw [ext_i]; rfl
  · intro a ha
    show isNone (rho a) = isNone (ext rho i j a)
    rw [ext_o rho i j a ha]

theorem free_ext (n : Nat) (rho : Nat -> Option Nat) (i j : Nat) (hi : i < n + 1) (hr : rho i = none) (hj : j < n)
    (hf : freeH n rho j = true) : cntI (freeH n rho) n = cntI (freeH n (ext rho i j)) n + 1 :=
  cntI_off _ _ j hf (freeH_ext_j n rho i j hi) (fun j' h => (freeH_ext n rho i j hr j' h).symm) n hj

theorem good_ext (n : Nat) (rho : Nat -> Option Nat) (hg : Good n rho) (i j : Nat) (hi : i < n + 1)
    (hr : rho i = none) (hj : j < n) (hf : freeH n rho j = true) : Good n (ext rho i j) := by
  refine Good.mk ?_ ?_ ?_
  · intro a c ha h
    cases ea : Nat.beq a i with
    | true =>
      rw [Found.Pnp2.beq_eq a i ea, ext_i] at h
      rw [(Option.some.inj h).symm]; exact hj
    | false =>
      rw [ext_o rho i j a ea] at h
      exact hg.rng a c ha h
  · intro a a' c ha ha' h h'
    cases ea : Nat.beq a i with
    | true =>
      cases ea' : Nat.beq a' i with
      | true => rw [Found.Pnp2.beq_eq a i ea, Found.Pnp2.beq_eq a' i ea']
      | false =>
        rw [Found.Pnp2.beq_eq a i ea, ext_i] at h
        rw [ext_o rho i j a' ea', (Option.some.inj h).symm] at h'
        exact absurd (freeH_not n rho j hf a' ha' h') (fun x => x)
    | false =>
      cases ea' : Nat.beq a' i with
      | true =>
        rw [Found.Pnp2.beq_eq a' i ea', ext_i] at h'
        rw [ext_o rho i j a ea, (Option.some.inj h').symm] at h
        exact absurd (freeH_not n rho j hf a ha h) (fun x => x)
      | false =>
        rw [ext_o rho i j a ea] at h
        rw [ext_o rho i j a' ea'] at h'
        exact hg.inj a a' c ha ha' h h'
  · have c := hg.cnt
    rw [rem_ext n rho i j hi hr, free_ext n rho i j hi hr hj hf] at c
    exact Nat.le_of_succ_le_succ c

theorem crit_back (n : Nat) (rho : Nat -> Option Nat) (i j : Nat) (hr : rho i = none) (a : Nat)
    (g : Nat -> Option Nat) (hc : Crit n (ext rho i j) a g) : Crit n rho a g := by
  have ai : Nat.beq a i = false := by
    cases ea : Nat.beq a i with
    | false => rfl
    | true =>
      have t := hc.ri
      rw [Found.Pnp2.beq_eq a i ea, ext_i] at t
      cases t
  refine Crit.mk hc.gi ?_ hc.il ?_ ?_ hc.inj hc.rng
  · have t := hc.ri
    rw [ext_o rho i j a ai] at t
    exact t
  · intro b hb hba hrb
    cases eb : Nat.beq b i with
    | true =>
      have bi := Found.Pnp2.beq_eq b i eb
      have gb := hc.fixed b j hb hba (by rw [bi]; exact ext_i rho i j)
      exact Exists.intro j (And.intro gb (hc.rng b j hb gb))
    | false =>
      exact hc.free b hb hba (by rw [ext_o rho i j b eb]; exact hrb)
  · intro b c hb hba hrb
    exact hc.fixed b c hb hba (by rw [ext_o rho i j b (ne_of_rho rho i b c hr hrb)]; exact hrb)

theorem pigs_back (n : Nat) (rho : Nat -> Option Nat) (i j : Nat) (hr : rho i = none) (C : Clause) (a : Nat)
    (h : pigsB n (ext rho i j) C a = true) : pigsB n rho C a = true :=
  match pigs_sound n (ext rho i j) C a h with
  | Exists.intro g hg => pigs_complete n rho C a g (crit_back n rho i j hr a g hg.1) hg.2

theorem cntP_back (n : Nat) (rho : Nat -> Option Nat) (i j : Nat) (hr : rho i = none) (C : Clause) :
    cntP n (ext rho i j) C <= cntP n rho C :=
  cntI_le _ _ (n + 1) (fun a _ h => pigs_back n rho i j hr C a h)

theorem kill (n : Nat) (rho : Nat -> Option Nat) (i j : Nat) (hi : i < n + 1) (hj : j < n) (C : Clause)
    (hcov : covB n C i j = true) (a : Nat) : pigsB n (ext rho i j) C a = false := by
  cases e : pigsB n (ext rho i j) C a with
  | false => rfl
  | true =>
    cases pigs_sound n (ext rho i j) C a e with
    | intro g hg =>
      have hc := hg.1
      have ai : Nat.beq a i = false := by
        cases ea : Nat.beq a i with
        | false => rfl
        | true =>
          have t := hc.ri
          rw [Found.Pnp2.beq_eq a i ea, ext_i] at t
          cases t
      have gi : g i = some j := hc.fixed i j hi (Found.Pnp70.nsym a i ai) (ext_i rho i j)
      have tr : evalClause (asgP n g) C = true := by
        cases e1 : memL (true, var n i j) C with
        | true =>
          refine of_mem _ (true, var n i j) ?_ C e1
          show asgP n g (var n i j) = true
          rw [asg_var n g i j hi hj, gi]
          exact optEq_of _ j rfl
        | false =>
          have h2 : (memL (true, var n i j) C || anyI (fun b => !(Nat.beq b i) && memL (false, var n b j) C) (n + 1)) = true := hcov
          rw [e1] at h2
          have h3 : anyI (fun b => !(Nat.beq b i) && memL (false, var n b j) C) (n + 1) = true := h2
          cases anyI_ex _ (n + 1) h3 with
          | intro a' ha' =>
            have nb : Nat.beq a' i = false := not_true (Found.Pnp62.and_l ha'.2)
            refine of_mem _ (false, var n a' j) ?_ C (Found.Pnp62.and_r ha'.2)
            show (!(asgP n g (var n a' j))) = true
            rw [asg_var n g a' j ha'.1 hj]
            have o : optEq (g a') j = false := by
              cases eg : g a' with
              | none => rfl
              | some c =>
                show Nat.beq c j = false
                cases ec : Nat.beq c j with
                | false => rfl
                | true =>
                  rw [Found.Pnp2.beq_eq c j ec] at eg
                  have t := hc.inj a' i j ha'.1 hi eg gi
                  rw [t, Found.Pnp62.beq_refl] at nb
                  exact Bool.noConfusion nb
            rw [o]; rfl
      rw [hg.2] at tr
      exact Bool.noConfusion tr

theorem cntP_kill (n : Nat) (rho : Nat -> Option Nat) (i j : Nat) (hi : i < n + 1) (hj : j < n) (C : Clause)
    (hcov : covB n C i j = true) : cntP n (ext rho i j) C = 0 :=
  cntI_zero _ (n + 1) (fun a _ => kill n rho i j hi hj C hcov a)

theorem sumI_le (h h' : Nat -> Nat) : forall k, (forall x, x < k -> h x <= h' x) -> sumI h k <= sumI h' k
  | 0, _ => Nat.le_refl 0
  | k + 1, hh => Nat.add_le_add (sumI_le h h' k (fun x hx => hh x (Nat.lt_succ_of_lt hx))) (hh k (Nat.lt_succ_self k))

theorem covCnt_back (n : Nat) (rho : Nat -> Option Nat) (i j : Nat) (hi : i < n + 1) (hr : rho i = none) (C : Clause) :
    covCnt n (ext rho i j) C <= covCnt n rho C := by
  refine sumI_le _ _ (n + 1) ?_
  intro a _
  refine cntI_le _ _ n ?_
  intro j' _ h
  have h1 := Found.Pnp62.and_l h
  have rm : remP (ext rho i j) a = true := Found.Pnp62.and_l h1
  have fr : freeH n (ext rho i j) j' = true := Found.Pnp62.and_r h1
  have cv : covB n C a j' = true := Found.Pnp62.and_r h
  have ea : ext rho i j a = none := isNone_eq _ rm
  have ai : Nat.beq a i = false := by
    cases e : Nat.beq a i with
    | false => rfl
    | true => rw [Found.Pnp2.beq_eq a i e, ext_i] at ea; cases ea
  have rm' : remP rho a = true := by
    show isNone (rho a) = true
    rw [(ext_o rho i j a ai).symm, ea]; rfl
  have jj : Nat.beq j' j = false := by
    cases e : Nat.beq j' j with
    | false => rfl
    | true =>
      rw [Found.Pnp2.beq_eq j' j e, freeH_ext_j n rho i j hi] at fr
      exact Bool.noConfusion fr
  have fr' : freeH n rho j' = true := by rw [(freeH_ext n rho i j hr j' jj).symm]; exact fr
  show (remP rho a && freeH n rho j' && covB n C a j') = true
  rw [rm', fr', cv]; rfl

end Found.Pnp96

#print axioms Found.Pnp96.ext_i
#print axioms Found.Pnp96.ext_o
#print axioms Found.Pnp96.anyI_ex
#print axioms Found.Pnp96.ne_of_rho
#print axioms Found.Pnp96.freeH_ext
#print axioms Found.Pnp96.freeH_ext_j
#print axioms Found.Pnp96.rem_ext
#print axioms Found.Pnp96.free_ext
#print axioms Found.Pnp96.good_ext
#print axioms Found.Pnp96.crit_back
#print axioms Found.Pnp96.pigs_back
#print axioms Found.Pnp96.cntP_back
#print axioms Found.Pnp96.kill
#print axioms Found.Pnp96.cntP_kill
#print axioms Found.Pnp96.sumI_le
#print axioms Found.Pnp96.covCnt_back
