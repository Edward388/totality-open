/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 70. found/Pnp70 -- one-step facts and the EQ fragment: comparing two registers
  (toward search-to-decision on the register machine, open lemma O5rm).

  EQ A B O pops A and B together; it pushes true on O if they were equal, false otherwise.
  The layout (offsets from o):
    0: pop A (empty -> 3, 0 -> 1, 1 -> 2)    1: pop B (-> 6, 0 -> 0, 1 -> 6)
    2: pop B (-> 6, 0 -> 6, 1 -> 0)          3: pop B (empty -> 4, else -> 6)
    4: push O true   5: jmp 7   6: push O false   (end at 7).
  Proved:
    * run1_push, run1_jmp, run1_pop_nil, run1_pop_cons: one step of each instruction;
    * eq_run: from o with A = a and B = b, EQ ends at o + 7 within 2 |a| + 4 steps, O holds
      (beqL a b) :: O, and every register other than A, B, O is unchanged.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf2
import found.Pnp21

namespace Found.Pnp70

open Found.Pnp20 (Ins Cfg upd upd_same upd_other nthI step exec popTo run)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Owf1 (beqL)

/-! ## One step -/

theorem run1_push (prog : List Ins) (o r : Nat) (b : Bool) (h : nthI prog o = some (.push r b))
    (x : Nat -> List Bool) : Runs prog 1 o x (o + 1) (upd x r (b :: x r)) := by
  show (exec (Cfg.mk o x) (nthI prog o)).pc = o + 1 /\ forall i, (exec (Cfg.mk o x) (nthI prog o)).regs i = _
  rw [h]
  exact And.intro rfl (fun _ => rfl)

theorem run1_jmp (prog : List Ins) (o l : Nat) (h : nthI prog o = some (.jmp l)) (x : Nat -> List Bool) :
    Runs prog 1 o x l x := by
  show (exec (Cfg.mk o x) (nthI prog o)).pc = l /\ forall i, (exec (Cfg.mk o x) (nthI prog o)).regs i = x i
  rw [h]
  exact And.intro rfl (fun _ => rfl)

theorem run1_pop_nil (prog : List Ins) (o r e z w : Nat) (h : nthI prog o = some (.pop r e z w))
    (x : Nat -> List Bool) (hx : x r = []) : Runs prog 1 o x e x := by
  show (exec (Cfg.mk o x) (nthI prog o)).pc = e /\ forall i, (exec (Cfg.mk o x) (nthI prog o)).regs i = x i
  rw [h]
  show (popTo (Cfg.mk o x) r e z w (x r)).pc = e /\ forall i, (popTo (Cfg.mk o x) r e z w (x r)).regs i = x i
  rw [hx]
  exact And.intro rfl (fun _ => rfl)

def bsel (b : Bool) (w z : Nat) : Nat := match b with | true => w | false => z

theorem run1_pop_cons (prog : List Ins) (o r e z w : Nat) (h : nthI prog o = some (.pop r e z w))
    (x : Nat -> List Bool) (b : Bool) (t : List Bool) (hx : x r = b :: t) :
    Runs prog 1 o x (bsel b w z) (upd x r t) := by
  show (exec (Cfg.mk o x) (nthI prog o)).pc = _ /\ forall i, (exec (Cfg.mk o x) (nthI prog o)).regs i = _
  rw [h]
  show (popTo (Cfg.mk o x) r e z w (x r)).pc = _ /\ forall i, (popTo (Cfg.mk o x) r e z w (x r)).regs i = _
  rw [hx]
  cases b with
  | false => exact And.intro rfl (fun _ => rfl)
  | true => exact And.intro rfl (fun _ => rfl)

theorem nsym (a b : Nat) (h : Nat.beq a b = false) : Nat.beq b a = false := by
  cases e : Nat.beq b a with
  | false => rfl
  | true =>
    rw [Found.Pnp2.beq_eq b a e, Found.Pnp20.beq_refl'] at h
    exact Bool.noConfusion h

theorem twoS (a : Nat) : (a + 1) + (a + 1) = (a + a) + 2 := by
  rw [Nat.succ_add]
  rfl

/-! ## EQ -/

def eqP (A B O : Nat) : List Ins :=
  [.pop A 3 1 2, .pop B 6 0 6, .pop B 6 6 0, .pop B 4 6 6, .push O true, .jmp 7, .push O false]

/-- The instructions of EQ at offset o. -/
structure EqAt (prog : List Ins) (o A B O : Nat) : Prop where
  i0 : nthI prog o = some (.pop A (o + 3) (o + 1) (o + 2))
  i1 : nthI prog (o + 1) = some (.pop B (o + 6) o (o + 6))
  i2 : nthI prog (o + 2) = some (.pop B (o + 6) (o + 6) o)
  i3 : nthI prog (o + 3) = some (.pop B (o + 4) (o + 6) (o + 6))
  i4 : nthI prog (o + 4) = some (.push O true)
  i5 : nthI prog (o + 5) = some (.jmp (o + 7))
  i6 : nthI prog (o + 6) = some (.push O false)

theorem eqAt_of_frag (prog : List Ins) (o A B O : Nat) (hf : Frag prog o (eqP A B O)) : EqAt prog o A B O :=
  EqAt.mk (hf 0 _ rfl) (hf 1 _ rfl) (hf 2 _ rfl) (hf 3 _ rfl) (hf 4 _ rfl) (hf 5 _ rfl) (hf 6 _ rfl)

/-- The result of EQ: O gets the bit; A, B, O aside, registers are kept. -/
def EqOut (A B O : Nat) (x y : Nat -> List Bool) (bit : Bool) : Prop :=
  y O = bit :: x O /\ forall i, Nat.beq i A = false -> Nat.beq i B = false -> Nat.beq i O = false -> y i = x i

theorem beqB_self (a : Bool) : (a == a) = true := by
  cases a with
  | false => rfl
  | true => rfl

theorem beqB_ne (a b : Bool) (h : (a == b) = false) : (a == b) = false := h

theorem eq_out_push (A B O : Nat) (hAO : Nat.beq A O = false) (hBO : Nat.beq B O = false)
    (x x1 : Nat -> List Bool) (bit : Bool)
    (h1 : forall i, Nat.beq i A = false -> Nat.beq i B = false -> x1 i = x i) :
    EqOut A B O x (upd x1 O (bit :: x1 O)) bit := by
  have hO : x1 O = x O := h1 O (nsym A O hAO) (nsym B O hBO)
  refine And.intro ?_ (fun i ha hb ho => ?_)
  · rw [upd_same, hO]
  · rw [upd_other x1 O i _ ho]
    exact h1 i ha hb

theorem eq_run (prog : List Ins) (o A B O : Nat) (he : EqAt prog o A B O)
    (hAB : Nat.beq A B = false) (hAO : Nat.beq A O = false) (hBO : Nat.beq B O = false) :
    forall (a b : List Bool) (x : Nat -> List Bool), x A = a -> x B = b ->
      Exists fun N => Exists fun y => N <= a.length + a.length + 4 /\ Runs prog N o x (o + 7) y /\
        EqOut A B O x y (beqL a b) := by
  intro a
  induction a with
  | nil =>
    intro b x ha hb
    have s0 := run1_pop_nil prog o A (o + 3) (o + 1) (o + 2) he.i0 x ha
    cases b with
    | nil =>
      have s1 := run1_pop_nil prog (o + 3) B (o + 4) (o + 6) (o + 6) he.i3 x hb
      have s2 := run1_push prog (o + 4) O true he.i4 x
      have s3 := run1_jmp prog (o + 5) (o + 7) he.i5 (upd x O (true :: x O))
      refine Exists.intro 4 (Exists.intro _ (And.intro (Nat.le_refl 4) (And.intro
        (runs_seq prog 3 1 o (o + 5) (o + 7) x _ _
          (runs_seq prog 2 1 o (o + 4) (o + 5) x x _ (runs_seq prog 1 1 o (o + 3) (o + 4) x x x s0 s1) s2) s3)
        (eq_out_push A B O hAO hBO x x true (fun _ _ _ => rfl)))))
    | cons c t =>
      have s1 := run1_pop_cons prog (o + 3) B (o + 4) (o + 6) (o + 6) he.i3 x c t hb
      have e6 : bsel c (o + 6) (o + 6) = o + 6 := by cases c with | false => rfl | true => rfl
      rw [e6] at s1
      have s2 := run1_push prog (o + 6) O false he.i6 (upd x B t)
      refine Exists.intro 3 (Exists.intro _ (And.intro (Nat.le_succ 3) (And.intro
        (runs_seq prog 2 1 o (o + 6) (o + 7) x _ _ (runs_seq prog 1 1 o (o + 3) (o + 6) x x _ s0 s1) s2)
        (eq_out_push A B O hAO hBO x (upd x B t) false (fun i _ hb' => upd_other x B i t hb')))))
  | cons a0 a ih =>
    intro b x ha hb
    have s0 := run1_pop_cons prog o A (o + 3) (o + 1) (o + 2) he.i0 x a0 a ha
    have hb1 : upd x A a B = b := by rw [upd_other x A B a (nsym A B hAB)]; exact hb
    -- the second pop, from o + 1 (a0 = false) or o + 2 (a0 = true)
    cases b with
    | nil =>
      have s1 : Runs prog 1 (bsel a0 (o + 2) (o + 1)) (upd x A a) (o + 6) (upd x A a) := by
        cases a0 with
        | false => exact run1_pop_nil prog (o + 1) B (o + 6) o (o + 6) he.i1 _ hb1
        | true => exact run1_pop_nil prog (o + 2) B (o + 6) (o + 6) o he.i2 _ hb1
      have s2 := run1_push prog (o + 6) O false he.i6 (upd x A a)
      refine Exists.intro 3 (Exists.intro _ (And.intro ?_ (And.intro
        (runs_seq prog 2 1 o (o + 6) (o + 7) x _ _ (runs_seq prog 1 1 o _ (o + 6) x _ _ s0 s1) s2)
        ?_)))
      · exact Nat.le_trans (Nat.le_succ 3) (Nat.le_add_left 4 _)
      · have bf : beqL (a0 :: a) [] = false := rfl
        rw [bf]
        exact eq_out_push A B O hAO hBO x (upd x A a) false (fun i ha' _ => upd_other x A i a ha')
    | cons c t =>
      cases ec : (a0 == c) with
      | false =>
        have s1 : Runs prog 1 (bsel a0 (o + 2) (o + 1)) (upd x A a) (o + 6) (upd (upd x A a) B t) := by
          cases a0 with
          | false =>
            cases c with
            | false => exact Bool.noConfusion ec
            | true => exact run1_pop_cons prog (o + 1) B (o + 6) o (o + 6) he.i1 _ true t hb1
          | true =>
            cases c with
            | false => exact run1_pop_cons prog (o + 2) B (o + 6) (o + 6) o he.i2 _ false t hb1
            | true => exact Bool.noConfusion ec
        have s2 := run1_push prog (o + 6) O false he.i6 (upd (upd x A a) B t)
        refine Exists.intro 3 (Exists.intro _ (And.intro ?_ (And.intro
          (runs_seq prog 2 1 o (o + 6) (o + 7) x _ _ (runs_seq prog 1 1 o _ (o + 6) x _ _ s0 s1) s2) ?_)))
        · exact Nat.le_trans (Nat.le_succ 3) (Nat.le_add_left 4 _)
        · have bf : beqL (a0 :: a) (c :: t) = false := by
            show ((a0 == c) && beqL a t) = false
            rw [ec]
            rfl
          rw [bf]
          exact eq_out_push A B O hAO hBO x _ false (fun i ha' hb' => by
            rw [upd_other _ B i t hb', upd_other x A i a ha'])
      | true =>
        have s1 : Runs prog 1 (bsel a0 (o + 2) (o + 1)) (upd x A a) o (upd (upd x A a) B t) := by
          cases a0 with
          | false =>
            cases c with
            | false => exact run1_pop_cons prog (o + 1) B (o + 6) o (o + 6) he.i1 _ false t hb1
            | true => exact Bool.noConfusion ec
          | true =>
            cases c with
            | false => exact Bool.noConfusion ec
            | true => exact run1_pop_cons prog (o + 2) B (o + 6) (o + 6) o he.i2 _ true t hb1
        have hA2 : upd (upd x A a) B t A = a := by
          rw [upd_other _ B A t hAB, upd_same]
        have hB2 : upd (upd x A a) B t B = t := upd_same _ B t
        cases ih t (upd (upd x A a) B t) hA2 hB2 with
        | intro N hN =>
          cases hN with
          | intro y hy =>
            refine Exists.intro (2 + N) (Exists.intro y (And.intro ?_ (And.intro
              (runs_seq prog 2 N o o (o + 7) x _ y (runs_seq prog 1 1 o _ o x _ _ s0 s1) hy.2.1) ?_)))
            · show 2 + N <= a.length + 1 + (a.length + 1) + 4
              rw [twoS, Nat.add_comm 2 N]
              refine Nat.le_trans (Nat.add_le_add_right hy.1 2) (Nat.le_of_eq ?_)
              rw [Nat.add_right_comm]
            · have bt : beqL (a0 :: a) (c :: t) = beqL a t := by
                show ((a0 == c) && beqL a t) = beqL a t
                rw [ec]
                rfl
              rw [bt]
              refine And.intro ?_ (fun i ha' hb' ho' => ?_)
              · rw [hy.2.2.1, upd_other _ B O t (nsym B O hBO),
                  upd_other x A O a (nsym A O hAO)]
              · rw [hy.2.2.2 i ha' hb' ho', upd_other _ B i t hb', upd_other x A i a ha']

end Found.Pnp70

#print axioms Found.Pnp70.run1_push
#print axioms Found.Pnp70.run1_jmp
#print axioms Found.Pnp70.run1_pop_nil
#print axioms Found.Pnp70.run1_pop_cons
#print axioms Found.Pnp70.eqAt_of_frag
#print axioms Found.Pnp70.eq_out_push
#print axioms Found.Pnp70.eq_run
