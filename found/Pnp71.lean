/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 71. found/Pnp71 -- the UNENC fragment: splitting an encoded pair (toward
  search-to-decision on the register machine, open lemma O5rm).

  Register S holds enc x w = dbl x ++ [true, true] ++ w (Pnp4): every bit b of x as
  (false, b), then the separator (true, true). UNENC S X pops S two bits at a time, pushes
  the data bits on X and stops after the separator. Layout (offsets from o):
    0: pop S (-> 7, 0 -> 1, 1 -> 6)   1: pop S (-> 7, 0 -> 2, 1 -> 4)
    2: push X false   3: jmp 0   4: push X true   5: jmp 0   6: pop S (all -> 7)   end 7.
  Proved:
    * unenc_run: from o with S = enc x w, UNENC ends at o + 7 after 4 |x| + 2 steps with
      S = w and X = revApp x X (x reversed on top of X); other registers unchanged.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp70
import found.Pnp4

namespace Found.Pnp71

open Found.Pnp20 (Ins Cfg upd upd_same upd_other nthI revApp)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp70 (run1_push run1_jmp run1_pop_cons nsym)
open Found.Pnp4 (dbl enc)

def unencP (S X : Nat) : List Ins :=
  [.pop S 7 1 6, .pop S 7 2 4, .push X false, .jmp 0, .push X true, .jmp 0, .pop S 7 7 7]

structure UnAt (prog : List Ins) (o S X : Nat) : Prop where
  i0 : nthI prog o = some (.pop S (o + 7) (o + 1) (o + 6))
  i1 : nthI prog (o + 1) = some (.pop S (o + 7) (o + 2) (o + 4))
  i2 : nthI prog (o + 2) = some (.push X false)
  i3 : nthI prog (o + 3) = some (.jmp o)
  i4 : nthI prog (o + 4) = some (.push X true)
  i5 : nthI prog (o + 5) = some (.jmp o)
  i6 : nthI prog (o + 6) = some (.pop S (o + 7) (o + 7) (o + 7))

theorem unAt_of_frag (prog : List Ins) (o S X : Nat) (hf : Frag prog o (unencP S X)) : UnAt prog o S X :=
  UnAt.mk (hf 0 _ rfl) (hf 1 _ rfl) (hf 2 _ rfl) (hf 3 _ rfl) (hf 4 _ rfl) (hf 5 _ rfl) (hf 6 _ rfl)

/-- The final registers. -/
def unOut (S X : Nat) (r : Nat -> List Bool) (x w : List Bool) : Nat -> List Bool :=
  upd (upd r S w) X (revApp x (r X))

theorem unenc_run (prog : List Ins) (o S X : Nat) (hu : UnAt prog o S X) (hSX : Nat.beq S X = false)
    (w : List Bool) : forall (x : List Bool) (r : Nat -> List Bool), r S = enc x w ->
      Runs prog (4 * x.length + 2) o r (o + 7) (unOut S X r x w) := by
  have hXS := nsym S X hSX
  intro x
  induction x with
  | nil =>
    intro r hr
    have s0 := run1_pop_cons prog o S (o + 7) (o + 1) (o + 6) hu.i0 r true (true :: w) hr
    have s1 := run1_pop_cons prog (o + 6) S (o + 7) (o + 7) (o + 7) hu.i6 (upd r S (true :: w)) true w
      (upd_same r S _)
    have s := runs_seq prog 1 1 o (o + 6) (o + 7) r _ _ s0 s1
    refine And.intro s.1 (fun i => ?_)
    refine (s.2 i).trans ?_
    show upd (upd r S (true :: w)) S w i = upd (upd r S w) X (r X) i
    cases ex : Nat.beq i X with
    | true =>
      have e := Found.Pnp2.beq_eq i X ex
      rw [e, upd_same, upd_other _ S X w hXS, upd_other r S X _ hXS]
    | false =>
      rw [upd_other _ X i _ ex]
      cases es : Nat.beq i S with
      | true => rw [Found.Pnp2.beq_eq i S es, upd_same, upd_same]
      | false => rw [upd_other _ S i w es, upd_other _ S i w es, upd_other r S i _ es]
  | cons b x ih =>
    intro r hr
    have hr' : r S = false :: b :: (dbl x ++ (true :: true :: w)) := hr
    have s0 := run1_pop_cons prog o S (o + 7) (o + 1) (o + 6) hu.i0 r false _ hr'
    have r1 : upd r S (b :: (dbl x ++ (true :: true :: w))) S = b :: (dbl x ++ (true :: true :: w)) :=
      upd_same r S _
    have s1 := run1_pop_cons prog (o + 1) S (o + 7) (o + 2) (o + 4) hu.i1 _ b _ r1
    -- r2: registers after the pair
    have hstep : Runs prog 4 o r o (upd (upd r S (dbl x ++ (true :: true :: w))) X (b :: r X)) := by
      cases b with
      | false =>
        have s2 := run1_push prog (o + 2) X false hu.i2 (upd (upd r S (false :: (dbl x ++ (true :: true :: w)))) S
          (dbl x ++ (true :: true :: w)))
        have s := runs_seq prog 3 1 o (o + 3) o r _ _
          (runs_seq prog 2 1 o (o + 2) (o + 3) r _ _ (runs_seq prog 1 1 o (o + 1) (o + 2) r _ _ s0 s1) s2) (run1_jmp prog (o + 3) o hu.i3 _)
        refine And.intro s.1 (fun i => ?_)
        refine (s.2 i).trans ?_
        show upd (upd (upd r S (false :: (dbl x ++ (true :: true :: w)))) S (dbl x ++ (true :: true :: w))) X
          (false :: upd (upd r S (false :: (dbl x ++ (true :: true :: w)))) S (dbl x ++ (true :: true :: w)) X) i =
          upd (upd r S (dbl x ++ (true :: true :: w))) X (false :: r X) i
        rw [upd_other _ S X _ hXS, upd_other r S X _ hXS]
        cases ex : Nat.beq i X with
        | true => rw [Found.Pnp2.beq_eq i X ex, upd_same, upd_same]
        | false =>
          rw [upd_other _ X i _ ex, upd_other _ X i _ ex]
          cases es : Nat.beq i S with
          | true => rw [Found.Pnp2.beq_eq i S es, upd_same, upd_same]
          | false => rw [upd_other _ S i _ es, upd_other _ S i _ es, upd_other r S i _ es]
      | true =>
        have s2 := run1_push prog (o + 4) X true hu.i4 (upd (upd r S (true :: (dbl x ++ (true :: true :: w)))) S
          (dbl x ++ (true :: true :: w)))
        have s := runs_seq prog 3 1 o (o + 5) o r _ _
          (runs_seq prog 2 1 o (o + 4) (o + 5) r _ _ (runs_seq prog 1 1 o (o + 1) (o + 4) r _ _ s0 s1) s2) (run1_jmp prog (o + 5) o hu.i5 _)
        refine And.intro s.1 (fun i => ?_)
        refine (s.2 i).trans ?_
        show upd (upd (upd r S (true :: (dbl x ++ (true :: true :: w)))) S (dbl x ++ (true :: true :: w))) X
          (true :: upd (upd r S (true :: (dbl x ++ (true :: true :: w)))) S (dbl x ++ (true :: true :: w)) X) i =
          upd (upd r S (dbl x ++ (true :: true :: w))) X (true :: r X) i
        rw [upd_other _ S X _ hXS, upd_other r S X _ hXS]
        cases ex : Nat.beq i X with
        | true => rw [Found.Pnp2.beq_eq i X ex, upd_same, upd_same]
        | false =>
          rw [upd_other _ X i _ ex, upd_other _ X i _ ex]
          cases es : Nat.beq i S with
          | true => rw [Found.Pnp2.beq_eq i S es, upd_same, upd_same]
          | false => rw [upd_other _ S i _ es, upd_other _ S i _ es, upd_other r S i _ es]
    have hS2 : upd (upd r S (dbl x ++ (true :: true :: w))) X (b :: r X) S = enc x w := by
      rw [upd_other _ X S _ hSX, upd_same]
      rfl
    have rest := ih _ hS2
    have s := runs_seq prog 4 (4 * x.length + 2) o o (o + 7) r _ _ hstep rest
    have en : 4 + (4 * x.length + 2) = 4 * (b :: x).length + 2 := by
      show 4 + (4 * x.length + 2) = 4 * (x.length + 1) + 2
      rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm 4 (4 * x.length + 2), Nat.add_right_comm]
    rw [en] at s
    refine And.intro s.1 (fun i => ?_)
    refine (s.2 i).trans ?_
    show upd (upd (upd (upd r S (dbl x ++ (true :: true :: w))) X (b :: r X)) S w) X
      (revApp x (upd (upd r S (dbl x ++ (true :: true :: w))) X (b :: r X) X)) i =
      upd (upd r S w) X (revApp x (b :: r X)) i
    rw [upd_same]
    cases ex : Nat.beq i X with
    | true => rw [Found.Pnp2.beq_eq i X ex, upd_same, upd_same]
    | false =>
      rw [upd_other _ X i _ ex, upd_other _ X i _ ex]
      cases es : Nat.beq i S with
      | true => rw [Found.Pnp2.beq_eq i S es, upd_same, upd_same]
      | false => rw [upd_other _ S i _ es, upd_other _ S i _ es, upd_other _ X i _ ex, upd_other r S i _ es]

end Found.Pnp71

#print axioms Found.Pnp71.unAt_of_frag
#print axioms Found.Pnp71.unenc_run
