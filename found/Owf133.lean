/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 133. found/Owf133 -- a generic pop loop for register-machine preprocessing
  (T332L, data movement tools).

  LOOP r a0 a1 pops register r until it is empty; on a popped 0 it performs the pushes a0,
  on a popped 1 the pushes a1 (lists of (register, bit)).  Layout from 0:
    0: pop r (end, 1, |a0| + 2);  pushes a0;  jmp 0;  pushes a1;  jmp 0;  end |a0| + |a1| + 3.
  Proved:
    * pushes_run: a block of pushes runs in its length;
    * loop_run: LOOP from o with r = l ends at o + |a0| + |a1| + 3 with registers loopF l x,
      in costL l steps (when no push goes to r);
    * loopF_r, loopF_other: r ends empty, registers not pushed to are unchanged;
    * instances: CNT (count in unary), DUP (copy reversed to two registers),
      DBL (pair-encode the reverse in front of a register): cnt_val, dup_val, dbl_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf132

namespace Found.Owf133

open Found.Pnp20 (Ins Cfg upd selR nthI run run_add revApp upd_same upd_other)
open Found.Pnp21 (Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (dbl)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons bsel)
open Found.Owf129 (Sub sub_app_l sub_app_r)
open Found.Owf130 (len_app)

def pushI : List (Nat × Bool) -> List Ins
  | [] => []
  | p :: a => .push p.1 p.2 :: pushI a

def pushL : List (Nat × Bool) -> (Nat -> List Bool) -> (Nat -> List Bool)
  | [], x => x
  | p :: a, x => pushL a (upd x p.1 (p.2 :: x p.1))

def selA : Bool -> List (Nat × Bool) -> List (Nat × Bool) -> List (Nat × Bool)
  | true, a1, _ => a1
  | false, _, a0 => a0

def loopF (r : Nat) (a0 a1 : List (Nat × Bool)) : List Bool -> (Nat -> List Bool) -> (Nat -> List Bool)
  | [], x => x
  | b :: l, x => loopF r a0 a1 l (pushL (selA b a1 a0) (upd x r l))

def costL (a0 a1 : List (Nat × Bool)) : List Bool -> Nat
  | [] => 1
  | b :: l => (1 + (selA b a1 a0).length + 1) + costL a0 a1 l

/-- No push of a goes to register r. -/
def AllNe (r : Nat) : List (Nat × Bool) -> Prop
  | [] => True
  | p :: a => Nat.beq p.1 r = false /\ AllNe r a

theorem pushI_len : forall a : List (Nat × Bool), (pushI a).length = a.length
  | [] => rfl
  | _ :: a => congrArg Nat.succ (pushI_len a)

theorem sub_tail (prog : List Ins) (p : Nat) (h0 : Ins) (t : List Ins) (h : Sub prog p (h0 :: t)) : Sub prog (p + 1) t := by
  intro i ins hi
  have a := h (i + 1) ins hi
  have e : p + (i + 1) = p + 1 + i := (Found.Owf124.succ_add' p i).symm
  rw [e] at a
  exact a

theorem pushes_run (prog : List Ins) : forall (a : List (Nat × Bool)) (p : Nat) (x : Nat -> List Bool),
    Sub prog p (pushI a) -> Runs prog a.length p x (p + a.length) (pushL a x)
  | [], p, x, _ => And.intro rfl (fun _ => rfl)
  | q :: a, p, x, h => by
    have s1 := run1_push prog p q.1 q.2 (h 0 _ rfl) x
    have s2 := pushes_run prog a (p + 1) (upd x q.1 (q.2 :: x q.1)) (sub_tail prog p _ _ h)
    have r := runs_seq prog 1 a.length p (p + 1) _ x _ _ s1 s2
    have e1 : 1 + a.length = (q :: a).length := Nat.add_comm 1 a.length
    have e2 : p + 1 + a.length = p + (q :: a).length := by
      show p + 1 + a.length = p + (a.length + 1)
      lib_nat
    rw [e1, e2] at r
    exact r

theorem pushL_other : forall (a : List (Nat × Bool)) (x : Nat -> List Bool) (r : Nat), AllNe r a ->
    pushL a x r = x r
  | [], _, _, _ => rfl
  | q :: a, x, r, h => by
    show pushL a (upd x q.1 (q.2 :: x q.1)) r = x r
    rw [pushL_other a _ r h.2]
    exact upd_other x q.1 r _ (Found.Pnp70.nsym _ _ h.1)

/-- The loop sits at offset o in prog. -/
structure LpAt (prog : List Ins) (o r : Nat) (a0 a1 : List (Nat × Bool)) : Prop where
  p0 : nthI prog o = some (.pop r (o + (a0.length + a1.length + 3)) (o + 1) (o + (a0.length + 2)))
  pa0 : Sub prog (o + 1) (pushI a0)
  j0 : nthI prog (o + 1 + a0.length) = some (.jmp o)
  pa1 : Sub prog (o + (a0.length + 2)) (pushI a1)
  j1 : nthI prog (o + (a0.length + 2) + a1.length) = some (.jmp o)

theorem loop_run (prog : List Ins) (o r : Nat) (a0 a1 : List (Nat × Bool)) (hl : LpAt prog o r a0 a1)
    (h0 : AllNe r a0) (h1 : AllNe r a1) :
    forall (l : List Bool) (x : Nat -> List Bool), x r = l ->
      Runs prog (costL a0 a1 l) o x (o + (a0.length + a1.length + 3)) (loopF r a0 a1 l x) := by
  intro l
  induction l with
  | nil =>
    intro x hx
    exact run1_pop_nil prog o r _ _ _ hl.p0 x hx
  | cons b l ih =>
    intro x hx
    have s0 := run1_pop_cons prog o r _ _ _ hl.p0 x b l hx
    cases b with
    | false =>
      have s1 := pushes_run prog a0 (o + 1) (upd x r l) hl.pa0
      have s2 := run1_jmp prog _ o hl.j0 (pushL a0 (upd x r l))
      have hr : pushL a0 (upd x r l) r = l := (pushL_other a0 _ r h0).trans (upd_same x r l)
      have s3 := ih _ hr
      exact runs_seq prog _ _ o o _ x _ _ (runs_seq prog _ _ o _ o x _ _ (runs_seq prog 1 _ o (o + 1) _ x _ _ s0 s1) s2) s3
    | true =>
      have s1 := pushes_run prog a1 (o + (a0.length + 2)) (upd x r l) hl.pa1
      have s2 := run1_jmp prog _ o hl.j1 (pushL a1 (upd x r l))
      have hr : pushL a1 (upd x r l) r = l := (pushL_other a1 _ r h1).trans (upd_same x r l)
      have s3 := ih _ hr
      exact runs_seq prog _ _ o o _ x _ _ (runs_seq prog _ _ o _ o x _ _ (runs_seq prog 1 _ o _ _ x _ _ s0 s1) s2) s3

theorem loopF_r (r : Nat) (a0 a1 : List (Nat × Bool)) (h0 : AllNe r a0) (h1 : AllNe r a1) :
    forall (l : List Bool) (x : Nat -> List Bool), x r = l -> loopF r a0 a1 l x r = [] := by
  intro l
  induction l with
  | nil => intro x hx; exact hx
  | cons b l ih =>
    intro x _
    apply ih
    cases b with
    | false => exact (pushL_other a0 _ r h0).trans (upd_same x r l)
    | true => exact (pushL_other a1 _ r h1).trans (upd_same x r l)

/-- Register i is not pushed to by a. -/
def NotIn (i : Nat) : List (Nat × Bool) -> Prop
  | [] => True
  | p :: a => Nat.beq i p.1 = false /\ NotIn i a

theorem pushL_notin : forall (a : List (Nat × Bool)) (x : Nat -> List Bool) (i : Nat), NotIn i a -> pushL a x i = x i
  | [], _, _, _ => rfl
  | q :: a, x, i, h => by
    show pushL a (upd x q.1 (q.2 :: x q.1)) i = x i
    rw [pushL_notin a _ i h.2]
    exact upd_other x q.1 i _ h.1

theorem loopF_other (r : Nat) (a0 a1 : List (Nat × Bool)) (i : Nat) (hir : Nat.beq i r = false)
    (h0 : NotIn i a0) (h1 : NotIn i a1) : forall (l : List Bool) (x : Nat -> List Bool), loopF r a0 a1 l x i = x i := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons b l ih =>
    intro x
    show loopF r a0 a1 l _ i = x i
    rw [ih]
    cases b with
    | false => show pushL a0 (upd x r l) i = x i; rw [pushL_notin a0 _ i h0]; exact upd_other x r i l hir
    | true => show pushL a1 (upd x r l) i = x i; rw [pushL_notin a1 _ i h1]; exact upd_other x r i l hir

/-! ## Instances -/

/-- CNT r s: one 1 on s per popped bit. -/
theorem cnt_val (r s : Nat) (hsr : Nat.beq s r = false) : forall (l : List Bool) (x : Nat -> List Bool),
    loopF r [(s, true)] [(s, true)] l x s = tr l.length ++ x s := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons b l ih =>
    intro x
    cases b with
    | false =>
      show loopF r _ _ l (upd (upd x r l) s (true :: upd x r l s)) s = _
      rw [ih, upd_same, upd_other x r s l hsr]
      show tr l.length ++ true :: x s = true :: (tr l.length ++ x s)
      exact (tr_snoc l.length (x s))
    | true =>
      show loopF r _ _ l (upd (upd x r l) s (true :: upd x r l s)) s = _
      rw [ih, upd_same, upd_other x r s l hsr]
      exact (tr_snoc l.length (x s))
where
  tr_snoc : forall (k : Nat) (m : List Bool), tr k ++ true :: m = true :: (tr k ++ m)
    | 0, _ => rfl
    | k + 1, m => congrArg (true :: ·) (tr_snoc k m)

/-- DUP r s t: each popped bit on both s and t (each gets the reverse of l in front). -/
theorem dup_val (r s t : Nat) (hsr : Nat.beq s r = false) (htr : Nat.beq t r = false) (hst : Nat.beq s t = false) :
    forall (l : List Bool) (x : Nat -> List Bool),
      loopF r [(s, false), (t, false)] [(s, true), (t, true)] l x s = revApp l (x s) /\
      loopF r [(s, false), (t, false)] [(s, true), (t, true)] l x t = revApp l (x t) := by
  have hts := Found.Pnp70.nsym s t hst
  intro l
  induction l with
  | nil => intro x; exact And.intro rfl rfl
  | cons b l ih =>
    intro x
    have a := ih (pushL (selA b [(s, true), (t, true)] [(s, false), (t, false)]) (upd x r l))
    refine And.intro (a.1.trans ?_) (a.2.trans ?_)
    · cases b with
      | false =>
        show revApp l (upd (upd (upd x r l) s (false :: upd x r l s)) t _ s) = revApp l (false :: x s)
        rw [upd_other _ t s _ hst, upd_same, upd_other x r s l hsr]
      | true =>
        show revApp l (upd (upd (upd x r l) s (true :: upd x r l s)) t _ s) = revApp l (true :: x s)
        rw [upd_other _ t s _ hst, upd_same, upd_other x r s l hsr]
    · cases b with
      | false =>
        show revApp l (upd (upd (upd x r l) s _) t (false :: upd (upd x r l) s _ t) t) = revApp l (false :: x t)
        rw [upd_same, upd_other _ s t _ hts, upd_other x r t l htr]
      | true =>
        show revApp l (upd (upd (upd x r l) s _) t (true :: upd (upd x r l) s _ t) t) = revApp l (true :: x t)
        rw [upd_same, upd_other _ s t _ hts, upd_other x r t l htr]

/-- The pair encoding of the reverse of l in front of m. -/
def revDbl : List Bool -> List Bool -> List Bool
  | [], m => m
  | b :: l, m => revDbl l (false :: b :: m)

theorem revDbl_eq : forall (a m : List Bool), revDbl (revApp a []) m = dbl a ++ m := by
  intro a
  induction a with
  | nil => intro m; rfl
  | cons b a ih =>
    intro m
    show revDbl (revApp a [b]) m = false :: b :: (dbl a ++ m)
    have g : forall (u v : List Bool) (k : List Bool), revDbl (revApp u v) k = revDbl v (revDbl (revApp u []) k) := by
      intro u
      induction u with
      | nil => intro v k; rfl
      | cons c u ihu =>
        intro v k
        show revDbl (revApp u (c :: v)) k = revDbl v (revDbl (revApp u [c]) k)
        rw [ihu (c :: v) k, ihu [c] k]
        rfl
    rw [g a [b] m, ih m]
    rfl

/-- DBL r s: a popped bit b goes on s as (b, then 0), so s gets the pair encoding of the reverse. -/
theorem dbl_val (r s : Nat) (hsr : Nat.beq s r = false) : forall (l : List Bool) (x : Nat -> List Bool),
    loopF r [(s, false), (s, false)] [(s, true), (s, false)] l x s = revDbl l (x s) := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons b l ih =>
    intro x
    cases b with
    | false =>
      show loopF r _ _ l (upd (upd (upd x r l) s _) s _) s = revDbl l (false :: false :: x s)
      rw [ih, upd_same, upd_same, upd_other x r s l hsr]
    | true =>
      show loopF r _ _ l (upd (upd (upd x r l) s _) s _) s = revDbl l (false :: true :: x s)
      rw [ih, upd_same, upd_same, upd_other x r s l hsr]

theorem cost_le (a0 a1 : List (Nat × Bool)) (c : Nat) (h0 : a0.length <= c) (h1 : a1.length <= c) :
    forall l : List Bool, costL a0 a1 l <= l.length * (c + 2) + 1 := by
  intro l
  induction l with
  | nil => exact Nat.le_add_left 1 _
  | cons b l ih =>
    have hb : (selA b a1 a0).length <= c := by cases b with | false => exact h0 | true => exact h1
    show (1 + (selA b a1 a0).length + 1) + costL a0 a1 l <= (l.length + 1) * (c + 2) + 1
    have e : (l.length + 1) * (c + 2) + 1 = (1 + c + 1) + (l.length * (c + 2) + 1) := by lib_nat
    rw [e]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hb 1) 1) ih

end Found.Owf133

#print axioms Found.Owf133.pushI_len
#print axioms Found.Owf133.sub_tail
#print axioms Found.Owf133.pushes_run
#print axioms Found.Owf133.pushL_other
#print axioms Found.Owf133.loop_run
#print axioms Found.Owf133.loopF_r
#print axioms Found.Owf133.pushL_notin
#print axioms Found.Owf133.loopF_other
#print axioms Found.Owf133.cnt_val
#print axioms Found.Owf133.dup_val
#print axioms Found.Owf133.revDbl_eq
#print axioms Found.Owf133.dbl_val
#print axioms Found.Owf133.cost_le
