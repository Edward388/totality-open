/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 94. found/Pnp94 -- critical maps exist, so the empty clause loses every
  remaining pigeon (proof complexity ladder, step 1: general resolution).

  A restriction rho is good when its holes are below n, no two pigeons share a hole, and the
  remaining pigeons are at most one more than the free holes. For a good rho and a remaining
  pigeon i, cmap sends the k-th remaining pigeon other than i to the k-th free hole (a bounded
  search, no choice). Proved:
    * rank_ex: below cntI P m every rank k is reached by some j with cntI P j = k;
    * search_some, search_of: bounded search;
    * cntI_agree, cntI_mono, cntI_off, rank_lt: count tools;
    * crit_exists: cmap n rho i is critical for i;
    * cntP_nil: the empty clause loses exactly the remaining pigeons.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp93

namespace Found.Pnp94

open Found.RootComp (Clause evalClause)
open Found.Pnp65 (cntI bv anyI anyI_false anyI_true)
open Found.Pnp87 (optEq optEq_of optEq_some asgP)
open Found.Pnp88 (selOpt)
open Found.Pnp90 (Crit isNone isNone_eq)
open Found.Pnp91 (pigsB pigs_sound pigs_complete not_true)
open Found.Pnp93 (cntP)

def fillO (r x : Option Nat) : Option Nat :=
  match r with
  | some j => some j
  | none => x

def search (q : Nat -> Bool) : Nat -> Option Nat
  | 0 => none
  | m + 1 => fillO (search q m) (selOpt (q m) (some m) none)

theorem search_some (q : Nat -> Bool) : forall m j, search q m = some j -> q j = true /\ j < m
  | 0, _, h => by cases h
  | m + 1, j, h => by
    have h' : fillO (search q m) (selOpt (q m) (some m) none) = some j := h
    cases e : search q m with
    | some j0 =>
      rw [e] at h'
      have h2 : some j0 = some j := h'
      have t := search_some q m j0 e
      rw [(Option.some.inj h2).symm]
      exact And.intro t.1 (Nat.lt_succ_of_lt t.2)
    | none =>
      rw [e] at h'
      cases eq : q m with
      | false => rw [eq] at h'; cases h'
      | true =>
        rw [eq] at h'
        have h2 : some m = some j := h'
        rw [(Option.some.inj h2).symm]
        exact And.intro eq (Nat.lt_succ_self m)

theorem search_of (q : Nat -> Bool) (j : Nat) (hq : q j = true) : forall m, j < m -> Exists fun j' => search q m = some j'
  | 0, h => absurd h (Nat.not_lt_zero j)
  | m + 1, h => by
    cases e : search q m with
    | some j0 =>
      refine Exists.intro j0 ?_
      show fillO (search q m) _ = some j0
      rw [e]; rfl
    | none =>
      cases Nat.lt_or_ge j m with
      | inl l =>
        cases search_of q j hq m l with
        | intro j' hj' => rw [e] at hj'; cases hj'
      | inr r =>
        have ejm : j = m := Nat.le_antisymm (Nat.le_of_lt_succ h) r
        rw [ejm] at hq
        refine Exists.intro m ?_
        show fillO (search q m) (selOpt (q m) (some m) none) = some m
        rw [e, hq]; rfl

theorem rank_ex (P : Nat -> Bool) : forall m k, k < cntI P m -> Exists fun j => j < m /\ P j = true /\ cntI P j = k
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | m + 1, k, h => by
    cases Nat.lt_or_ge k (cntI P m) with
    | inl l =>
      cases rank_ex P m k l with
      | intro j hj => exact Exists.intro j (And.intro (Nat.lt_succ_of_lt hj.1) hj.2)
    | inr r =>
      have h' : k < cntI P m + bv (P m) := h
      cases e : P m with
      | false =>
        rw [e] at h'
        exact absurd (Nat.lt_of_lt_of_le (h' : k < cntI P m) r) (Nat.lt_irrefl k)
      | true =>
        rw [e] at h'
        have ek : k = cntI P m := Nat.le_antisymm (Nat.le_of_lt_succ h') r
        exact Exists.intro m (And.intro (Nat.lt_succ_self m) (And.intro e ek.symm))

theorem cntI_agree (g g' : Nat -> Bool) : forall k, (forall j, j < k -> g j = g' j) -> cntI g k = cntI g' k
  | 0, _ => rfl
  | k + 1, h => by
    show cntI g k + bv (g k) = cntI g' k + bv (g' k)
    rw [cntI_agree g g' k (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem cntI_mono (g : Nat -> Bool) : forall m' m, m <= m' -> cntI g m <= cntI g m'
  | 0, m, h => by
    have e : m = 0 := Found.Pnp66.le_zero_eq h
    rw [e]; exact Nat.le_refl _
  | m' + 1, m, h => by
    cases Nat.lt_or_ge m' m with
    | inl l =>
      have e : m = m' + 1 := Nat.le_antisymm h l
      rw [e]; exact Nat.le_refl _
    | inr r => exact Nat.le_trans (cntI_mono g m' m r) (Nat.le_add_right _ _)

theorem cntI_off (g g' : Nat -> Bool) (p : Nat) (hp : g p = true) (hp' : g' p = false)
    (he : forall j, Nat.beq j p = false -> g j = g' j) : forall k, p < k -> cntI g k = cntI g' k + 1
  | 0, h => absurd h (Nat.not_lt_zero p)
  | k + 1, h => by
    show cntI g k + bv (g k) = cntI g' k + bv (g' k) + 1
    cases Nat.lt_or_ge p k with
    | inl l =>
      rw [cntI_off g g' p hp hp' he k l, he k (Found.Pnp2.beq_false_of_ne k p (Nat.ne_of_lt l).symm)]
      exact Nat.add_right_comm _ _ _
    | inr r =>
      have ek : k = p := Nat.le_antisymm r (Nat.le_of_lt_succ h)
      rw [ek, hp, hp', cntI_agree g g' p (fun j hj => he j (Found.Pnp2.beq_false_of_ne j p (Nat.ne_of_lt hj)))]
      rfl

theorem rank_lt (P : Nat -> Bool) (a b : Nat) (ha : P a = true) (hab : a < b) : cntI P a < cntI P b := by
  have t : cntI P (a + 1) <= cntI P b := cntI_mono P b (a + 1) hab
  have u : cntI P (a + 1) = cntI P a + 1 := by
    show cntI P a + bv (P a) = cntI P a + 1
    rw [ha]; rfl
  rw [u] at t
  exact t

/-- Free holes, remaining pigeons, remaining pigeons other than i. -/
def freeH (n : Nat) (rho : Nat -> Option Nat) (j : Nat) : Bool := !(anyI (fun a => optEq (rho a) j) (n + 1))
def remP (rho : Nat -> Option Nat) (a : Nat) : Bool := isNone (rho a)
def remX (rho : Nat -> Option Nat) (i a : Nat) : Bool := isNone (rho a) && !(Nat.beq a i)

def holeQ (n : Nat) (rho : Nat -> Option Nat) (i a : Nat) (j : Nat) : Bool :=
  freeH n rho j && Nat.beq (cntI (freeH n rho) j) (cntI (remX rho i) a)

/-- The k-th remaining pigeon other than i goes to the k-th free hole. -/
def cmap (n : Nat) (rho : Nat -> Option Nat) (i : Nat) (a : Nat) : Option Nat :=
  selOpt (Nat.beq a i) none (fillO (rho a) (search (holeQ n rho i a) n))

/-- rho is good: holes below n, injective, remaining at most free holes plus one. -/
structure Good (n : Nat) (rho : Nat -> Option Nat) : Prop where
  rng : forall a j, a < n + 1 -> rho a = some j -> j < n
  inj : forall a a' j, a < n + 1 -> a' < n + 1 -> rho a = some j -> rho a' = some j -> a = a'
  cnt : cntI (remP rho) (n + 1) <= cntI (freeH n rho) n + 1

theorem freeH_not (n : Nat) (rho : Nat -> Option Nat) (j : Nat) (h : freeH n rho j = true) (a : Nat) (ha : a < n + 1)
    (hr : rho a = some j) : False := by
  have t := anyI_false _ (n + 1) (not_true h) a ha
  rw [optEq_of (rho a) j hr] at t
  exact Bool.noConfusion t

theorem cmap_val (n : Nat) (rho : Nat -> Option Nat) (i a c : Nat) (hai : Nat.beq a i = false)
    (h : cmap n rho i a = some c) :
    rho a = some c \/ (rho a = none /\ freeH n rho c = true /\ cntI (freeH n rho) c = cntI (remX rho i) a /\ c < n) := by
  have h' : selOpt (Nat.beq a i) none (fillO (rho a) (search (holeQ n rho i a) n)) = some c := h
  rw [hai] at h'
  have h2 : fillO (rho a) (search (holeQ n rho i a) n) = some c := h'
  cases er : rho a with
  | some j =>
    rw [er] at h2
    have h3 : some j = some c := h2
    rw [Option.some.inj h3]
    exact Or.inl rfl
  | none =>
    rw [er] at h2
    have t := search_some _ n c h2
    exact Or.inr (And.intro rfl (And.intro (Found.Pnp62.and_l t.1)
      (And.intro (Found.Pnp2.beq_eq _ _ (Found.Pnp62.and_r t.1)) t.2)))

theorem remX_true (rho : Nat -> Option Nat) (i a : Nat) (hai : Nat.beq a i = false) (hr : rho a = none) :
    remX rho i a = true := by
  show (isNone (rho a) && !(Nat.beq a i)) = true
  rw [hr, hai]; rfl

theorem rem_count (n : Nat) (rho : Nat -> Option Nat) (i : Nat) (hi : i < n + 1) (hr : rho i = none) :
    cntI (remP rho) (n + 1) = cntI (remX rho i) (n + 1) + 1 := by
  refine cntI_off _ _ i ?_ ?_ ?_ (n + 1) hi
  · show isNone (rho i) = true
    rw [hr]; rfl
  · show (isNone (rho i) && !(Nat.beq i i)) = false
    rw [Found.Pnp62.beq_refl]
    cases isNone (rho i) <;> rfl
  · intro j hj
    show isNone (rho j) = (isNone (rho j) && !(Nat.beq j i))
    rw [hj]
    cases isNone (rho j) <;> rfl

theorem crit_exists (n : Nat) (rho : Nat -> Option Nat) (hg : Good n rho) (i : Nat) (hi : i < n + 1)
    (hr : rho i = none) : Crit n rho i (cmap n rho i) := by
  have gi : cmap n rho i i = none := by
    show selOpt (Nat.beq i i) none _ = none
    rw [Found.Pnp62.beq_refl]; rfl
  have other : forall a, Nat.beq a i = false -> cmap n rho i a = fillO (rho a) (search (holeQ n rho i a) n) := by
    intro a hai
    show selOpt (Nat.beq a i) none _ = _
    rw [hai]; rfl
  refine Crit.mk gi hr hi ?_ ?_ ?_ ?_
  · intro a ha hai hra
    have rx := remX_true rho i a hai hra
    have k1 : cntI (remX rho i) a < cntI (remX rho i) (n + 1) := rank_lt _ a (n + 1) rx ha
    have k2 : cntI (remX rho i) (n + 1) <= cntI (freeH n rho) n := by
      have c := hg.cnt
      rw [rem_count n rho i hi hr] at c
      exact Nat.le_of_succ_le_succ c
    cases rank_ex (freeH n rho) n _ (Nat.lt_of_lt_of_le k1 k2) with
    | intro j0 hj0 =>
      have q0 : holeQ n rho i a j0 = true := by
        show (freeH n rho j0 && Nat.beq (cntI (freeH n rho) j0) (cntI (remX rho i) a)) = true
        rw [hj0.2.1, hj0.2.2, Found.Pnp62.beq_refl]; rfl
      cases search_of _ j0 q0 n hj0.1 with
      | intro j' hj' =>
        refine Exists.intro j' (And.intro ?_ (search_some _ n j' hj').2)
        rw [other a hai, hra]
        exact hj'
  · intro a j ha hai hra
    rw [other a hai, hra]; rfl
  · intro a b c ha hb h1 h2
    cases ea : Nat.beq a i with
    | true => rw [Found.Pnp2.beq_eq a i ea, gi] at h1; cases h1
    | false =>
      cases eb : Nat.beq b i with
      | true => rw [Found.Pnp2.beq_eq b i eb, gi] at h2; cases h2
      | false =>
        cases cmap_val n rho i a c ea h1 with
        | inl va =>
          cases cmap_val n rho i b c eb h2 with
          | inl vb => exact hg.inj a b c ha hb va vb
          | inr vb => exact absurd (freeH_not n rho c vb.2.1 a ha va) (fun x => x)
        | inr va =>
          cases cmap_val n rho i b c eb h2 with
          | inl vb => exact absurd (freeH_not n rho c va.2.1 b hb vb) (fun x => x)
          | inr vb =>
            have ek : cntI (remX rho i) a = cntI (remX rho i) b := va.2.2.1.symm.trans vb.2.2.1
            cases Nat.lt_or_ge a b with
            | inl l =>
              have t := rank_lt _ a b (remX_true rho i a ea va.1) l
              rw [ek] at t
              exact absurd t (Nat.lt_irrefl _)
            | inr r =>
              cases Nat.lt_or_ge b a with
              | inl l =>
                have t := rank_lt _ b a (remX_true rho i b eb vb.1) l
                rw [ek] at t
                exact absurd t (Nat.lt_irrefl _)
              | inr r' => exact Nat.le_antisymm r' r
  · intro a c ha hac
    cases ea : Nat.beq a i with
    | true => rw [Found.Pnp2.beq_eq a i ea, gi] at hac; cases hac
    | false =>
      cases cmap_val n rho i a c ea hac with
      | inl va => exact hg.rng a c ha va
      | inr va => exact va.2.2.2

/-- The empty clause loses exactly the remaining pigeons. -/
theorem cntP_nil (n : Nat) (rho : Nat -> Option Nat) (hg : Good n rho) :
    cntP n rho [] = cntI (remP rho) (n + 1) := by
  apply Nat.le_antisymm
  · refine Found.Pnp65.cntI_le _ _ (n + 1) ?_
    intro j _ h
    cases pigs_sound n rho [] j h with
    | intro g hg' =>
      show isNone (rho j) = true
      rw [hg'.1.ri]; rfl
  · refine Found.Pnp65.cntI_le _ _ (n + 1) ?_
    intro j hj h
    have hr : rho j = none := isNone_eq _ h
    exact pigs_complete n rho [] j _ (crit_exists n rho hg j hj hr) rfl

end Found.Pnp94

#print axioms Found.Pnp94.search_some
#print axioms Found.Pnp94.search_of
#print axioms Found.Pnp94.rank_ex
#print axioms Found.Pnp94.cntI_agree
#print axioms Found.Pnp94.cntI_mono
#print axioms Found.Pnp94.cntI_off
#print axioms Found.Pnp94.rank_lt
#print axioms Found.Pnp94.freeH_not
#print axioms Found.Pnp94.cmap_val
#print axioms Found.Pnp94.remX_true
#print axioms Found.Pnp94.rem_count
#print axioms Found.Pnp94.crit_exists
#print axioms Found.Pnp94.cntP_nil
