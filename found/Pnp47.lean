/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 47. found/Pnp47 -- a register on two tracks and one push (CL3c, 5).

  A register of the register machine (Pnp20) is kept on two tracks of the multi-track
  machine (Pnp43): a "present" track a and a "value" track v. Lay t a v p xs says that
  the cells p, p + 1, .. hold the bits xs on track v with track a true, and track a is
  false on every cell from p + |xs| on. Proved, for any machine M:
    * lay_present / lay_tail: track a is true on the |xs| cells of the list and false from
      p + |xs| on;
    * lay_ext / lay_teq: Lay only reads the tracks a and v;
    * lay_snoc: writing a present bit and the value b at cell p + |xs| (and nothing else on
      the tracks a, v) lays xs ++ [b];
    * push_lay: if the machine in state q keeps itself and moves right on every symbol with
      track a true, and at the first cell with track a false writes track a true and track
      v = b, then after |xs| + 1 steps the tape lays xs ++ [b]: a push costs |xs| + 1 steps.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp46

namespace Found.Pnp47

open Found.Pnp7 (nthd)
open Found.Pnp12 (sel)
open Found.Pnp43
open Found.Pnp44
open Found.Pnp45
open Found.Pnp46

/-- The bits xs on track v from cell p, track a true there and false from p + |xs| on. -/
def Lay (t : Tape) (a v : Nat) : Nat -> List Bool -> Prop
  | p, [] => forall j, p <= j -> t j a = false
  | p, x :: xs => t p a = true /\ t p v = x /\ Lay t a v (p + 1) xs

theorem shift (p n : Nat) : p + 1 + n = p + (n + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 1 n]

theorem lay_present (t : Tape) (a v : Nat) : forall (xs : List Bool) p, Lay t a v p xs ->
    forall d, d < xs.length -> t (p + d) a = true := by
  intro xs
  induction xs with
  | nil => intro p _ d hd; exact False.elim (Nat.not_lt_zero d hd)
  | cons x xs ih =>
    intro p h d hd
    cases d with
    | zero => exact h.1
    | succ d =>
      have r := ih (p + 1) h.2.2 d (Nat.lt_of_succ_lt_succ hd)
      rw [shift] at r
      exact r

theorem lay_tail (t : Tape) (a v : Nat) : forall (xs : List Bool) p, Lay t a v p xs ->
    forall j, p + xs.length <= j -> t j a = false := by
  intro xs
  induction xs with
  | nil => intro p h j hj; exact h j hj
  | cons x xs ih =>
    intro p h j hj
    have e : p + (xs.length + 1) = p + 1 + xs.length := (shift p xs.length).symm
    have hj' : p + 1 + xs.length <= j := by
      have q : p + (x :: xs).length <= j := hj
      exact (congrArg (fun m => m <= j) e).mp q
    exact ih (p + 1) h.2.2 j hj'

theorem lay_ext (t u : Tape) (a v : Nat) (ha : forall j, u j a = t j a) (hv : forall j, u j v = t j v) :
    forall (xs : List Bool) p, Lay t a v p xs -> Lay u a v p xs := by
  intro xs
  induction xs with
  | nil => intro p h j hj; rw [ha j]; exact h j hj
  | cons x xs ih =>
    intro p h
    refine And.intro ?_ (And.intro ?_ ?_)
    · rw [ha p]; exact h.1
    · rw [hv p]; exact h.2.1
    · exact ih (p + 1) h.2.2

theorem lay_teq (M : TMk) (t u : Tape) (a v : Nat) (h : TEq M u t) (ha : a < M.k + 1) (hv : v < M.k + 1)
    (xs : List Bool) (p : Nat) (hl : Lay t a v p xs) : Lay u a v p xs :=
  lay_ext t u a v (fun j => h j a ha) (fun j => h j v hv) xs p hl

theorem lt_self_succ (p n : Nat) : p < p + (n + 1) :=
  Nat.lt_succ_of_le (Nat.le_add_right p n)

theorem ne_of_lt' {a b : Nat} (h : a < b) : a = b -> False := by
  intro e
  rw [e] at h
  exact Nat.lt_irrefl b h

/-- Writing the present bit and b at the end cell lays xs ++ [b]. -/
theorem lay_snoc (t u : Tape) (a v : Nat) (b : Bool) : forall (xs : List Bool) p, Lay t a v p xs ->
    (forall j, (j = p + xs.length -> False) -> u j a = t j a /\ u j v = t j v) ->
    u (p + xs.length) a = true -> u (p + xs.length) v = b ->
    Lay u a v p (xs ++ [b]) := by
  intro xs
  induction xs with
  | nil =>
    intro p h hu h1 h2
    refine And.intro h1 (And.intro h2 ?_)
    intro j hj
    have hne : j = p + 0 -> False := fun e => by
      have q : p + 1 <= p := by rw [e] at hj; exact hj
      exact Nat.not_succ_le_self p q
    rw [(hu j hne).1]
    exact h j (Nat.le_of_succ_le hj)
  | cons x xs ih =>
    intro p h hu h1 h2
    have e : p + 1 + xs.length = p + (x :: xs).length := shift p xs.length
    have hne : p = p + (x :: xs).length -> False := ne_of_lt' (lt_self_succ p xs.length)
    refine And.intro ?_ (And.intro ?_ ?_)
    · rw [(hu p hne).1]; exact h.1
    · rw [(hu p hne).2]; exact h.2.1
    · refine ih (p + 1) h.2.2 ?_ ?_ ?_
      · intro j hj; rw [e] at hj; exact hu j hj
      · rw [e]; exact h1
      · rw [e]; exact h2

theorem beq_false_of_ne : forall a b : Nat, (a = b -> False) -> Nat.beq a b = false := by
  intro a b h
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Found.Pnp2.beq_eq a b e))

theorem nthd_sym (M : TMk) (t : Tape) (j i : Nat) (hi : i < M.k + 1) : nthd (symAt M t j) i = t j i := by
  have r := nthd_read (t j) (M.k + 1) 0 i hi
  rw [Nat.zero_add] at r
  exact r

/-- One push: |xs| + 1 steps. -/
theorem push_lay (M : TMk) (t0 : Tape) (a v p : Nat) (q : List Bool) (b : Bool) (xs : List Bool)
    (ha : a < M.k + 1) (hv : v < M.k + 1) (hl : Lay t0 a v p xs)
    (hkeep : forall s, nthd s a = true -> Keep M q s true)
    (hwa : nthd (M.write q (symAt M t0 (p + xs.length))) a = true)
    (hwv : nthd (M.write q (symAt M t0 (p + xs.length))) v = b) :
    Lay (tmRun M (xs.length + 1) (TCk.mk t0 p q)).tape a v p (xs ++ [b]) := by
  have hk : forall d, d < xs.length -> Keep M q (symAt M t0 (p + d)) true := by
    intro d hd
    apply hkeep
    rw [nthd_sym M t0 (p + d) a ha]
    exact lay_present t0 a v xs p hl d hd
  have hc := sweep_step M t0 p xs.length q hk
  have hu : Lay (tapeN M t0 (p + xs.length) q) a v p (xs ++ [b]) := by
    refine lay_snoc t0 (tapeN M t0 (p + xs.length) q) a v b xs p hl ?_ ?_ ?_
    · intro j hj
      have e : Nat.beq j (p + xs.length) = false := beq_false_of_ne j (p + xs.length) hj
      refine And.intro ?_ ?_
      · show sel (Nat.beq j (p + xs.length)) _ (t0 j a) = t0 j a
        rw [e]; rfl
      · show sel (Nat.beq j (p + xs.length)) _ (t0 j v) = t0 j v
        rw [e]; rfl
    · show sel (Nat.beq (p + xs.length) (p + xs.length)) _ _ = true
      rw [Found.Pnp10.beq_refl]; exact hwa
    · show sel (Nat.beq (p + xs.length) (p + xs.length)) _ _ = b
      rw [Found.Pnp10.beq_refl]; exact hwv
  exact lay_teq M _ _ a v hc.1 ha hv (xs ++ [b]) p hu

end Found.Pnp47

#print axioms Found.Pnp47.shift
#print axioms Found.Pnp47.lay_present
#print axioms Found.Pnp47.lay_tail
#print axioms Found.Pnp47.lay_ext
#print axioms Found.Pnp47.lay_teq
#print axioms Found.Pnp47.lt_self_succ
#print axioms Found.Pnp47.ne_of_lt'
#print axioms Found.Pnp47.lay_snoc
#print axioms Found.Pnp47.beq_false_of_ne
#print axioms Found.Pnp47.nthd_sym
#print axioms Found.Pnp47.push_lay
