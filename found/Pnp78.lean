/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece (T330 file series) 78. found/Pnp78 -- the COPY and DCOPY fragments: copying a
  register onto another while keeping it (toward search-to-decision on the register
  machine, open lemma O5rm).

  COPY A Q T pops A, pushing every bit on Q and on T (T is moved back to A afterwards by
  MOVE). DCOPY A Q T does the same but pushes b and then false on Q, so that copying the
  reverse of p puts dbl p (Pnp4) in front of Q. Layouts (offsets from o):
    COPY:  0: pop A (empty -> 7, 0 -> 1, 1 -> 4)  1: push Q false  2: push T false  3: jmp 0
           4: push Q true  5: push T true  6: jmp 0                                  end 7
    DCOPY: 0: pop A (empty -> 9, 0 -> 1, 1 -> 5)  1: push Q false  2: push Q false
           3: push T false  4: jmp 0  5: push Q true  6: push Q false  7: push T true
           8: jmp 0                                                                  end 9
  Proved:
    * copy_run: 4 |a| + 1 steps; A = [], Q = revApp a q, T = revApp a t, others kept;
    * dcopy_run: 5 |a| + 1 steps; A = [], Q = dblRev a q, T = revApp a t, others kept;
    * dblRev_rev: dblRev (revApp p []) q = dbl p ++ q.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp77

namespace Found.Pnp78

open Found.Pnp20 (Ins Cfg upd upd_same upd_other nthI revApp)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons nsym bsel)
open Found.Pnp4 (dbl)

def copyP (A Q T : Nat) : List Ins :=
  [.pop A 7 1 4, .push Q false, .push T false, .jmp 0, .push Q true, .push T true, .jmp 0]

def dcopyP (A Q T : Nat) : List Ins :=
  [.pop A 9 1 5, .push Q false, .push Q false, .push T false, .jmp 0,
   .push Q true, .push Q false, .push T true, .jmp 0]

def dblRev : List Bool -> List Bool -> List Bool
  | [], q => q
  | b :: a, q => dblRev a (false :: b :: q)

theorem dblRev_rev : forall (p q : List Bool), dblRev (revApp p []) q = dbl p ++ q := by
  have gen : forall (p m q : List Bool), dblRev (revApp p m) q = dblRev m (dbl p ++ q) := by
    intro p
    induction p with
    | nil => intro m q; rfl
    | cons b p ih => intro m q; exact ih (b :: m) q
  intro p q
  exact gen p [] q

/-- Three registers set: A, Q, T. -/
def set3 (x : Nat -> List Bool) (A Q T : Nat) (a q t : List Bool) : Nat -> List Bool :=
  upd (upd (upd x A a) Q q) T t

theorem set3_read (x : Nat -> List Bool) (A Q T : Nat) (a q t : List Bool)
    (hAQ : Nat.beq A Q = false) (hAT : Nat.beq A T = false) (hQT : Nat.beq Q T = false) :
    set3 x A Q T a q t A = a /\ set3 x A Q T a q t Q = q /\ set3 x A Q T a q t T = t /\
    (forall i, Nat.beq i A = false -> Nat.beq i Q = false -> Nat.beq i T = false -> set3 x A Q T a q t i = x i) := by
  refine And.intro ?_ (And.intro ?_ (And.intro (upd_same _ T t) ?_))
  · show upd (upd (upd x A a) Q q) T t A = a
    rw [upd_other _ T A t hAT, upd_other _ Q A q hAQ, upd_same]
  · show upd (upd (upd x A a) Q q) T t Q = q
    rw [upd_other _ T Q t hQT, upd_same]
  · intro i h1 h2 h3
    show upd (upd (upd x A a) Q q) T t i = x i
    rw [upd_other _ T i t h3, upd_other _ Q i q h2, upd_other _ A i a h1]

theorem four_step (n : Nat) : 4 + (4 * n + 1) = 4 * (n + 1) + 1 := by
  rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm 4 (4 * n + 1), Nat.add_right_comm]

theorem five_step (n : Nat) : 5 + (5 * n + 1) = 5 * (n + 1) + 1 := by
  rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm 5 (5 * n + 1), Nat.add_right_comm]

theorem copy_run (prog : List Ins) (o A Q T : Nat) (hf : Frag prog o (copyP A Q T))
    (hAQ : Nat.beq A Q = false) (hAT : Nat.beq A T = false) (hQT : Nat.beq Q T = false) :
    forall (a q t : List Bool) (x : Nat -> List Bool), x A = a -> x Q = q -> x T = t ->
      Exists fun y => Runs prog (4 * a.length + 1) o x (o + 7) y /\ y A = [] /\ y Q = revApp a q /\
        y T = revApp a t /\
        (forall i, Nat.beq i A = false -> Nat.beq i Q = false -> Nat.beq i T = false -> y i = x i)
  | [], q, t, x, ha, hq, ht => by
    have s := run1_pop_nil prog o A (o + 7) (o + 1) (o + 4) (hf 0 _ rfl) x ha
    exact Exists.intro x (And.intro s (And.intro ha (And.intro hq (And.intro ht (fun _ _ _ _ => rfl)))))
  | b :: a, q, t, x, ha, hq, ht => by
    have s0 := run1_pop_cons prog o A (o + 7) (o + 1) (o + 4) (hf 0 _ rfl) x b a ha
    have hq1 : upd x A a Q = q := by rw [upd_other x A Q a (nsym A Q hAQ)]; exact hq
    have hstep : Runs prog 4 o x o (set3 x A Q T a (b :: q) (b :: t)) := by
      have ht2 : upd (upd x A a) Q (b :: q) T = t := by
        rw [upd_other _ Q T _ (nsym Q T hQT), upd_other x A T a (nsym A T hAT)]; exact ht
      cases b with
      | false =>
        have s1 := run1_push prog (o + 1) Q false (hf 1 _ rfl) (upd x A a)
        rw [hq1] at s1
        have s2 := run1_push prog (o + 2) T false (hf 2 _ rfl) (upd (upd x A a) Q (false :: q))
        rw [ht2] at s2
        have s := runs_seq prog 3 1 o (o + 3) o x _ _
          (runs_seq prog 2 1 o (o + 2) (o + 3) x _ _ (runs_seq prog 1 1 o (o + 1) (o + 2) x _ _ s0 s1) s2)
          (run1_jmp prog (o + 3) o (hf 3 _ rfl) _)
        exact s
      | true =>
        have s1 := run1_push prog (o + 4) Q true (hf 4 _ rfl) (upd x A a)
        rw [hq1] at s1
        have s2 := run1_push prog (o + 5) T true (hf 5 _ rfl) (upd (upd x A a) Q (true :: q))
        rw [ht2] at s2
        have s := runs_seq prog 3 1 o (o + 6) o x _ _
          (runs_seq prog 2 1 o (o + 5) (o + 6) x _ _ (runs_seq prog 1 1 o (o + 4) (o + 5) x _ _ s0 s1) s2)
          (run1_jmp prog (o + 6) o (hf 6 _ rfl) _)
        exact s
    have rd := set3_read x A Q T a (b :: q) (b :: t) hAQ hAT hQT
    cases copy_run prog o A Q T hf hAQ hAT hQT a (b :: q) (b :: t) _ rd.1 rd.2.1 rd.2.2.1 with
    | intro y hy =>
      have s := runs_seq prog 4 (4 * a.length + 1) o o (o + 7) x _ y hstep hy.1
      rw [four_step] at s
      exact Exists.intro y (And.intro s (And.intro hy.2.1 (And.intro hy.2.2.1 (And.intro hy.2.2.2.1
        (fun i h1 h2 h3 => (hy.2.2.2.2 i h1 h2 h3).trans (rd.2.2.2 i h1 h2 h3))))))

theorem dcopy_run (prog : List Ins) (o A Q T : Nat) (hf : Frag prog o (dcopyP A Q T))
    (hAQ : Nat.beq A Q = false) (hAT : Nat.beq A T = false) (hQT : Nat.beq Q T = false) :
    forall (a q t : List Bool) (x : Nat -> List Bool), x A = a -> x Q = q -> x T = t ->
      Exists fun y => Runs prog (5 * a.length + 1) o x (o + 9) y /\ y A = [] /\ y Q = dblRev a q /\
        y T = revApp a t /\
        (forall i, Nat.beq i A = false -> Nat.beq i Q = false -> Nat.beq i T = false -> y i = x i)
  | [], q, t, x, ha, hq, ht => by
    have s := run1_pop_nil prog o A (o + 9) (o + 1) (o + 5) (hf 0 _ rfl) x ha
    exact Exists.intro x (And.intro s (And.intro ha (And.intro hq (And.intro ht (fun _ _ _ _ => rfl)))))
  | b :: a, q, t, x, ha, hq, ht => by
    have s0 := run1_pop_cons prog o A (o + 9) (o + 1) (o + 5) (hf 0 _ rfl) x b a ha
    have hq1 : upd x A a Q = q := by rw [upd_other x A Q a (nsym A Q hAQ)]; exact hq
    have hstep : Runs prog 5 o x o (set3 x A Q T a (false :: b :: q) (b :: t)) := by
      have ht3 : forall v : List Bool, upd (upd x A a) Q v T = t := fun v => by
        rw [upd_other _ Q T _ (nsym Q T hQT), upd_other x A T a (nsym A T hAT)]; exact ht
      cases b with
      | false =>
        have s1 := run1_push prog (o + 1) Q false (hf 1 _ rfl) (upd x A a)
        rw [hq1] at s1
        have s2 := run1_push prog (o + 2) Q false (hf 2 _ rfl) (upd (upd x A a) Q (false :: q))
        rw [upd_same] at s2
        have s3 := run1_push prog (o + 3) T false (hf 3 _ rfl) (upd (upd (upd x A a) Q (false :: q)) Q (false :: false :: q))
        have e3 : upd (upd (upd x A a) Q (false :: q)) Q (false :: false :: q) T = t := by
          rw [upd_other _ Q T _ (nsym Q T hQT)]; exact ht3 _
        rw [e3] at s3
        have s := runs_seq prog 4 1 o (o + 4) o x _ _
          (runs_seq prog 3 1 o (o + 3) (o + 4) x _ _
            (runs_seq prog 2 1 o (o + 2) (o + 3) x _ _ (runs_seq prog 1 1 o (o + 1) (o + 2) x _ _ s0 s1) s2) s3)
          (run1_jmp prog (o + 4) o (hf 4 _ rfl) _)
        refine And.intro s.1 (fun i => (s.2 i).trans ?_)
        show _ = upd (upd (upd x A a) Q (false :: false :: q)) T (false :: t) i
        exact Found.Pnp20.upd_eqv _ _ (Found.Pnp72.upd_over (upd x A a) Q _ _) T _ i
      | true =>
        have s1 := run1_push prog (o + 5) Q true (hf 5 _ rfl) (upd x A a)
        rw [hq1] at s1
        have s2 := run1_push prog (o + 6) Q false (hf 6 _ rfl) (upd (upd x A a) Q (true :: q))
        rw [upd_same] at s2
        have s3 := run1_push prog (o + 7) T true (hf 7 _ rfl) (upd (upd (upd x A a) Q (true :: q)) Q (false :: true :: q))
        have e3 : upd (upd (upd x A a) Q (true :: q)) Q (false :: true :: q) T = t := by
          rw [upd_other _ Q T _ (nsym Q T hQT)]; exact ht3 _
        rw [e3] at s3
        have s := runs_seq prog 4 1 o (o + 8) o x _ _
          (runs_seq prog 3 1 o (o + 7) (o + 8) x _ _
            (runs_seq prog 2 1 o (o + 6) (o + 7) x _ _ (runs_seq prog 1 1 o (o + 5) (o + 6) x _ _ s0 s1) s2) s3)
          (run1_jmp prog (o + 8) o (hf 8 _ rfl) _)
        refine And.intro s.1 (fun i => (s.2 i).trans ?_)
        show _ = upd (upd (upd x A a) Q (false :: true :: q)) T (true :: t) i
        exact Found.Pnp20.upd_eqv _ _ (Found.Pnp72.upd_over (upd x A a) Q _ _) T _ i
    have rd := set3_read x A Q T a (false :: b :: q) (b :: t) hAQ hAT hQT
    cases dcopy_run prog o A Q T hf hAQ hAT hQT a (false :: b :: q) (b :: t) _ rd.1 rd.2.1 rd.2.2.1 with
    | intro y hy =>
      have s := runs_seq prog 5 (5 * a.length + 1) o o (o + 9) x _ y hstep hy.1
      rw [five_step] at s
      exact Exists.intro y (And.intro s (And.intro hy.2.1 (And.intro hy.2.2.1 (And.intro hy.2.2.2.1
        (fun i h1 h2 h3 => (hy.2.2.2.2 i h1 h2 h3).trans (rd.2.2.2 i h1 h2 h3))))))

end Found.Pnp78

#print axioms Found.Pnp78.dblRev_rev
#print axioms Found.Pnp78.set3_read
#print axioms Found.Pnp78.four_step
#print axioms Found.Pnp78.five_step
#print axioms Found.Pnp78.copy_run
#print axioms Found.Pnp78.dcopy_run
