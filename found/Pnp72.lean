/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 72. found/Pnp72 -- the UNENC fragment on every input, and runs that end at the
  end of the program (toward search-to-decision on the register machine, open lemma O5rm).

  A verifier must run in polynomial time on every input, not only on well-formed encodings.
  unG S a is what UNENC (Pnp71) does to register S holding S and register X holding a, on
  any S; unN S is its number of steps. Proved:
    * unenc_gen: from o, UNENC ends at o + 7 after unN S steps with S = (unG S a).2 and
      X = (unG S a).1, other registers unchanged;
    * unN_le: unN S <= |S| + |S| + 2;
    * unG_enc, unN_enc: on enc x w these are (revApp x a, w) and 4 |x| + 2 (Pnp71);
    * run_halt, first_end: a run that reaches the end of a program after N steps reaches it
      after some N' <= N steps while staying on its instructions before (Pnp68 Inside).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp71
import found.Pnp68

namespace Found.Pnp72

open Found.Pnp20 (Ins Cfg upd upd_same upd_other nthI step exec run revApp)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp68 (Inside)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons nsym)
open Found.Pnp71 (UnAt)
open Found.Pnp4 (dbl enc)

/-- UNENC on any input: (bits pushed on X, what is left in S). -/
def unG : List Bool -> List Bool -> List Bool × List Bool
  | [], a => (a, [])
  | false :: [], a => (a, [])
  | false :: b :: r, a => unG r (b :: a)
  | true :: [], a => (a, [])
  | true :: _ :: r, a => (a, r)

def unN : List Bool -> Nat
  | [] => 1
  | false :: [] => 2
  | false :: _ :: r => 4 + unN r
  | true :: [] => 2
  | true :: _ :: _ => 2

theorem a4 (a : Nat) : a + a + 2 + 4 = (a + 1 + 1) + (a + 1 + 1) + 2 := by
  have e : a + 2 + a = a + a + 2 := Nat.add_right_comm a 2 a
  show a + a + 2 + 4 = (a + 2 + a) + 2 + 2
  rw [e]

theorem unN_le : forall S : List Bool, unN S <= S.length + S.length + 2
  | [] => Nat.le_succ 1
  | false :: [] => Nat.le_add_left 2 2
  | false :: _ :: r => by
    have h := unN_le r
    show 4 + unN r <= (r.length + 1 + 1) + (r.length + 1 + 1) + 2
    refine Nat.le_trans (Nat.add_le_add_left h 4) (Nat.le_of_eq ?_)
    rw [Nat.add_comm 4 (r.length + r.length + 2)]
    exact a4 r.length
  | true :: [] => Nat.le_add_left 2 2
  | true :: _ :: _ => Nat.le_add_left 2 _

theorem unG_enc : forall (x w a : List Bool), unG (enc x w) a = (revApp x a, w)
  | [], _, _ => rfl
  | b :: x, w, a => unG_enc x w (b :: a)

theorem unN_enc : forall (x w : List Bool), unN (enc x w) = 4 * x.length + 2
  | [], _ => rfl
  | _ :: x, w => by
    show 4 + unN (enc x w) = 4 * (x.length + 1) + 2
    rw [unN_enc x w, Nat.left_distrib, Nat.mul_one, Nat.add_comm 4 (4 * x.length + 2), Nat.add_right_comm]

/-! ## pointwise register facts -/

theorem upd_over (x : Nat -> List Bool) (r : Nat) (v w : List Bool) :
    forall i, upd (upd x r v) r w i = upd x r w i := by
  intro i
  cases e : Nat.beq i r with
  | true => rw [Found.Pnp2.beq_eq i r e, upd_same, upd_same]
  | false => rw [upd_other _ r i w e, upd_other _ r i v e, upd_other _ r i w e]

theorem upd_id (x : Nat -> List Bool) (r : Nat) (v : List Bool) (h : x r = v) :
    forall i, upd x r v i = x i := by
  intro i
  cases e : Nat.beq i r with
  | true => rw [Found.Pnp2.beq_eq i r e, upd_same, h]
  | false => rw [upd_other _ r i v e]

/-- The shape of the final registers: S set, then X set. -/
def fin (r : Nat -> List Bool) (S X : Nat) (p : List Bool × List Bool) : Nat -> List Bool :=
  upd (upd r S p.2) X p.1

theorem fin_cong (S X : Nat) (r r' : Nat -> List Bool) (h : forall i, r i = r' i) (p : List Bool × List Bool) :
    forall i, fin r S X p i = fin r' S X p i :=
  Found.Pnp20.upd_eqv _ _ (Found.Pnp20.upd_eqv r r' h S p.2) X p.1

/-- Setting S and X twice is setting them once. -/
theorem fin_fin (S X : Nat) (_hSX : Nat.beq S X = false) (r : Nat -> List Bool) (p q : List Bool × List Bool) :
    forall i, fin (fin r S X p) S X q i = fin r S X q i := by
  intro i
  show upd (upd (upd (upd r S p.2) X p.1) S q.2) X q.1 i = upd (upd r S q.2) X q.1 i
  cases ex : Nat.beq i X with
  | true => rw [Found.Pnp2.beq_eq i X ex, upd_same, upd_same]
  | false =>
    rw [upd_other _ X i _ ex, upd_other _ X i _ ex]
    cases es : Nat.beq i S with
    | true => rw [Found.Pnp2.beq_eq i S es, upd_same, upd_same]
    | false => rw [upd_other _ S i _ es, upd_other _ S i _ es, upd_other _ X i _ ex, upd_other r S i _ es]

/-! ## UNENC on every input -/

theorem unenc_gen (prog : List Ins) (o S X : Nat) (hu : UnAt prog o S X) (hSX : Nat.beq S X = false) :
    forall (s : List Bool) (r : Nat -> List Bool), r S = s ->
      Runs prog (unN s) o r (o + 7) (fin r S X (unG s (r X)))
  | [], r, hr => by
    have s0 := run1_pop_nil prog o S (o + 7) (o + 1) (o + 6) hu.i0 r hr
    refine And.intro s0.1 (fun i => (s0.2 i).trans ?_)
    show r i = upd (upd r S []) X (r X) i
    have h1 : upd r S [] X = r X := upd_other r S X [] (nsym S X hSX)
    rw [(upd_id (upd r S []) X (r X) h1 i), upd_id r S [] hr i]
  | false :: [], r, hr => by
    have s0 := run1_pop_cons prog o S (o + 7) (o + 1) (o + 6) hu.i0 r false [] hr
    have s1 := run1_pop_nil prog (o + 1) S (o + 7) (o + 2) (o + 4) hu.i1 (upd r S []) (upd_same r S [])
    have s := runs_seq prog 1 1 o (o + 1) (o + 7) r _ _ s0 s1
    refine And.intro s.1 (fun i => (s.2 i).trans ?_)
    show upd r S [] i = upd (upd r S []) X (r X) i
    have h1 : upd r S [] X = r X := upd_other r S X [] (nsym S X hSX)
    rw [upd_id (upd r S []) X (r X) h1 i]
  | true :: [], r, hr => by
    have s0 := run1_pop_cons prog o S (o + 7) (o + 1) (o + 6) hu.i0 r true [] hr
    have s1 := run1_pop_nil prog (o + 6) S (o + 7) (o + 7) (o + 7) hu.i6 (upd r S []) (upd_same r S [])
    have s := runs_seq prog 1 1 o (o + 6) (o + 7) r _ _ s0 s1
    refine And.intro s.1 (fun i => (s.2 i).trans ?_)
    show upd r S [] i = upd (upd r S []) X (r X) i
    have h1 : upd r S [] X = r X := upd_other r S X [] (nsym S X hSX)
    rw [upd_id (upd r S []) X (r X) h1 i]
  | true :: c :: t, r, hr => by
    have s0 := run1_pop_cons prog o S (o + 7) (o + 1) (o + 6) hu.i0 r true (c :: t) hr
    have s1 := run1_pop_cons prog (o + 6) S (o + 7) (o + 7) (o + 7) hu.i6 (upd r S (c :: t)) c t
      (upd_same r S _)
    have e7 : Found.Pnp70.bsel c (o + 7) (o + 7) = o + 7 := by cases c with | false => rfl | true => rfl
    rw [e7] at s1
    have s := runs_seq prog 1 1 o (o + 6) (o + 7) r _ _ s0 s1
    refine And.intro s.1 (fun i => (s.2 i).trans ?_)
    show upd (upd r S (c :: t)) S t i = upd (upd r S t) X (r X) i
    have h1 : upd r S t X = r X := upd_other r S X t (nsym S X hSX)
    rw [upd_over r S (c :: t) t i, upd_id (upd r S t) X (r X) h1 i]
  | false :: b :: t, r, hr => by
    have s0 := run1_pop_cons prog o S (o + 7) (o + 1) (o + 6) hu.i0 r false (b :: t) hr
    have s1 := run1_pop_cons prog (o + 1) S (o + 7) (o + 2) (o + 4) hu.i1 (upd r S (b :: t)) b t
      (upd_same r S _)
    -- after the pair: S = t, X = b :: r X
    have hstep : Runs prog 4 o r o (fin r S X (b :: r X, t)) := by
      have hX : upd (upd r S (b :: t)) S t X = r X := by
        rw [upd_other _ S X t (nsym S X hSX), upd_other r S X _ (nsym S X hSX)]
      cases b with
      | false =>
        have s2 := run1_push prog (o + 2) X false hu.i2 (upd (upd r S (false :: t)) S t)
        have s := runs_seq prog 3 1 o (o + 3) o r _ _
          (runs_seq prog 2 1 o (o + 2) (o + 3) r _ _ (runs_seq prog 1 1 o (o + 1) (o + 2) r _ _ s0 s1) s2)
          (run1_jmp prog (o + 3) o hu.i3 _)
        refine And.intro s.1 (fun i => (s.2 i).trans ?_)
        show upd (upd (upd r S (false :: t)) S t) X (false :: upd (upd r S (false :: t)) S t X) i =
          upd (upd r S t) X (false :: r X) i
        rw [hX]
        exact Found.Pnp20.upd_eqv _ _ (upd_over r S _ t) X _ i
      | true =>
        have s2 := run1_push prog (o + 4) X true hu.i4 (upd (upd r S (true :: t)) S t)
        have s := runs_seq prog 3 1 o (o + 5) o r _ _
          (runs_seq prog 2 1 o (o + 4) (o + 5) r _ _ (runs_seq prog 1 1 o (o + 1) (o + 4) r _ _ s0 s1) s2)
          (run1_jmp prog (o + 5) o hu.i5 _)
        refine And.intro s.1 (fun i => (s.2 i).trans ?_)
        show upd (upd (upd r S (true :: t)) S t) X (true :: upd (upd r S (true :: t)) S t X) i =
          upd (upd r S t) X (true :: r X) i
        rw [hX]
        exact Found.Pnp20.upd_eqv _ _ (upd_over r S _ t) X _ i
    have hS2 : fin r S X (b :: r X, t) S = t := by
      show upd (upd r S t) X (b :: r X) S = t
      rw [upd_other _ X S _ hSX, upd_same]
    have hX2 : fin r S X (b :: r X, t) X = b :: r X := upd_same _ X _
    have rest := unenc_gen prog o S X hu hSX t _ hS2
    rw [hX2] at rest
    have s := runs_seq prog 4 (unN t) o o (o + 7) r _ _ hstep rest
    refine And.intro s.1 (fun i => (s.2 i).trans ?_)
    exact fin_fin S X hSX r _ _ i

/-! ## the first time a run reaches the end -/

theorem run_halt (p : List Ins) (c : Cfg) (h : nthI p c.pc = none) : forall n, run p n c = c := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : step p c = c := by
      show exec c (nthI p c.pc) = c
      rw [h]
      rfl
    show run p n (step p c) = c
    rw [e]
    exact ih

theorem first_end (p : List Ins) : forall (N : Nat) (c : Cfg),
    Exists fun N' => N' <= N /\ run p N' c = run p N c /\ Inside p N' c := by
  intro N
  induction N with
  | zero => intro c; exact Exists.intro 0 (And.intro (Nat.le_refl 0) (And.intro rfl (fun _ hm => absurd hm (Nat.not_lt_zero _))))
  | succ N ih =>
    intro c
    cases hc : nthI p c.pc with
    | none =>
      refine Exists.intro 0 (And.intro (Nat.zero_le _) (And.intro ?_ (fun _ hm => absurd hm (Nat.not_lt_zero _))))
      exact (run_halt p c hc (N + 1)).symm
    | some ins =>
      cases ih (step p c) with
      | intro N' h =>
        refine Exists.intro (N' + 1) (And.intro (Nat.succ_le_succ h.1) (And.intro h.2.1 ?_))
        intro m hm
        cases m with
        | zero => exact Exists.intro ins hc
        | succ m => exact h.2.2 m (Nat.lt_of_succ_lt_succ hm)

/-- A run that is at the end of p after N steps is there after N' <= N steps, inside before. -/
theorem runs_first (p : List Ins) (N : Nat) (x y : Nat -> List Bool) (h : Runs p N 0 x p.length y) :
    Exists fun N' => N' <= N /\ Runs p N' 0 x p.length y /\ Inside p N' (Cfg.mk 0 x) :=
  match first_end p N (Cfg.mk 0 x) with
  | Exists.intro N' hN =>
    Exists.intro N' (And.intro hN.1 (And.intro
      (by
        refine And.intro ?_ (fun i => ?_)
        · rw [hN.2.1]; exact h.1
        · rw [hN.2.1]; exact h.2 i)
      hN.2.2))

end Found.Pnp72

#print axioms Found.Pnp72.a4
#print axioms Found.Pnp72.unN_le
#print axioms Found.Pnp72.unG_enc
#print axioms Found.Pnp72.unN_enc
#print axioms Found.Pnp72.upd_over
#print axioms Found.Pnp72.upd_id
#print axioms Found.Pnp72.fin_cong
#print axioms Found.Pnp72.fin_fin
#print axioms Found.Pnp72.unenc_gen
#print axioms Found.Pnp72.run_halt
#print axioms Found.Pnp72.first_end
#print axioms Found.Pnp72.runs_first
