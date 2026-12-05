/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 171. found/Owf171 -- the decoder state and the two short token handlers (T332L,
  the Goldreich--Levin law, 4).

  The interpreter keeps: 13 the rest of the stream, 2 the unary n, 4 the reverse of the query
  prefix, 5 the reverse of f x, 7 the counter, 8 the candidate (reversed); all other registers
  empty (gst).
    * gst, gst_frame: the state and its values off the changed registers;
    * AllEq, pt_of: pointwise equality from finitely many registers and a frame;
    * rdbl_val, dbl2_val: two copy loops (reverse pair encoding; pair encoding plus a copy);
    * h_run: the h token (13 holds enc (1^m) T): the counter becomes 1^m;
    * eb_run: the eb token: isNil of the counter goes onto the candidate.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf170

namespace Found.Owf171

open Found.Pnp20 (Ins Cfg upd selR nthI run upd_same upd_other move revApp beq_refl')
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp36 (runs_post)
open Found.Pnp56 (beq_lt beq_gt)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons nsym)
open Found.Owf125 (rev_rev)
open Found.Owf129 (Sub)
open Found.Owf133 (pushL selA loopF)
open Found.Owf147 (len_revApp_nil)
open Found.Owf148 (mvR unR)
open Found.Owf163 (allNe memB an_cons)
open Found.Owf168 (isNil)
open Found.Owf169 (clrA clr_run notmem_allNe)

def gst (r13 N D F cnt cb : List Bool) : Nat -> List Bool := fun i =>
  selR (Nat.beq i 13) r13 (selR (Nat.beq i 2) N (selR (Nat.beq i 4) D (selR (Nat.beq i 5) F
    (selR (Nat.beq i 7) cnt (selR (Nat.beq i 8) cb [])))))

theorem gst_val (r13 N D F cnt cb : List Bool) (i : Nat) : gst r13 N D F cnt cb i =
    selR (Nat.beq i 13) r13 (selR (Nat.beq i 2) N (selR (Nat.beq i 4) D (selR (Nat.beq i 5) F
      (selR (Nat.beq i 7) cnt (selR (Nat.beq i 8) cb []))))) := rfl

def AllEq (y z : Nat -> List Bool) : List Nat -> Prop
  | [] => True
  | r :: rs => y r = z r /\ AllEq y z rs

theorem allEq_mem (y z : Nat -> List Bool) : forall (rs : List Nat) (r : Nat), AllEq y z rs -> memB r rs = true -> y r = z r
  | [], _, _, h => by cases h
  | a :: rs, r, h, hm => by
    cases e : Nat.beq r a with
    | true => rw [Nat.eq_of_beq_eq_true e]; exact h.1
    | false =>
      have hm' : cond (Nat.beq r a) true (memB r rs) = true := hm
      rw [e] at hm'
      exact allEq_mem y z rs r h.2 hm'

theorem pt_of (y z : Nat -> List Bool) (rs : List Nat) (h1 : AllEq y z rs)
    (h2 : forall i, allNe i rs = true -> y i = z i) : forall i, y i = z i := by
  intro i
  cases e : memB i rs with
  | true => exact allEq_mem y z rs i h1 e
  | false => exact h2 i (notmem_allNe i rs e)

/-! ## Copy loops -/

theorem rdbl_val (r s : Nat) (hsr : Nat.beq s r = false) : forall (l : List Bool) (x : Nat -> List Bool),
    loopF r [(s, false), (s, false)] [(s, false), (s, true)] l x s = revApp (dbl l) (x s) := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons b l ih =>
    intro x
    cases b with
    | false =>
      show loopF r _ _ l (upd (upd (upd x r l) s _) s _) s = revApp (dbl l) (false :: false :: x s)
      rw [ih, upd_same, upd_same, upd_other x r s l hsr]
    | true =>
      show loopF r _ _ l (upd (upd (upd x r l) s _) s _) s = revApp (dbl l) (true :: false :: x s)
      rw [ih, upd_same, upd_same, upd_other x r s l hsr]

theorem dbl2_val (r s t : Nat) (hsr : Nat.beq s r = false) (htr : Nat.beq t r = false) (hst : Nat.beq s t = false) :
    forall (l : List Bool) (x : Nat -> List Bool),
      loopF r [(s, false), (s, false), (t, false)] [(s, true), (s, false), (t, true)] l x s =
        Found.Owf133.revDbl l (x s) /\
      loopF r [(s, false), (s, false), (t, false)] [(s, true), (s, false), (t, true)] l x t = revApp l (x t) := by
  have hts := nsym s t hst
  intro l
  induction l with
  | nil => intro x; exact And.intro rfl rfl
  | cons b l ih =>
    intro x
    cases b with
    | false =>
      have a := ih (pushL [(s, false), (s, false), (t, false)] (upd x r l))
      refine And.intro (a.1.trans ?_) (a.2.trans ?_)
      · show Found.Owf133.revDbl l (upd (upd (upd (upd x r l) s _) s _) t _ s) = Found.Owf133.revDbl l (false :: false :: x s)
        rw [upd_other _ t s _ hst, upd_same, upd_same, upd_other x r s l hsr]
      · show revApp l (upd (upd (upd (upd x r l) s _) s _) t (false :: _) t) = revApp l (false :: x t)
        rw [upd_same, upd_other _ s t _ hts, upd_other _ s t _ hts, upd_other x r t l htr]
    | true =>
      have a := ih (pushL [(s, true), (s, false), (t, true)] (upd x r l))
      refine And.intro (a.1.trans ?_) (a.2.trans ?_)
      · show Found.Owf133.revDbl l (upd (upd (upd (upd x r l) s _) s _) t _ s) = Found.Owf133.revDbl l (false :: true :: x s)
        rw [upd_other _ t s _ hst, upd_same, upd_same, upd_other x r s l hsr]
      · show revApp l (upd (upd (upd (upd x r l) s _) s _) t (true :: _) t) = revApp l (true :: x t)
        rw [upd_same, upd_other _ s t _ hts, upd_other _ s t _ hts, upd_other x r t l htr]

/-! ## The h token -/

def hB (m c : Nat) : Nat := (4 * m + 2) + (c + 1) + (3 * m + 1) + 1

theorem h_run (prog : List Ins) (a L0 : Nat) (hf1 : Frag prog a (Found.Pnp71.unencP 13 11))
    (hc : Sub prog (a + 7) (clrA (a + 7) [7])) (hm : Frag prog (a + 8) (move 11 7))
    (hj : nthI prog (a + 13) = some (.jmp L0))
    (m : Nat) (T N D F cnt cb : List Bool) (x : Nat -> List Bool) (hx : forall i, x i = gst (enc (tr m) T) N D F cnt cb i) :
    Exists fun K => Exists fun y => K <= hB m cnt.length /\ Runs prog K a x L0 y /\
      forall i, y i = gst T N D F (tr m) cb i := by
  have s1 := unR prog a 11 hf1 rfl (tr m) T x (hx 13)
  let x1 := Found.Pnp71.unOut 13 11 x (tr m) T
  have x1_11 : x1 11 = revApp (tr m) [] := by
    show upd (upd x 13 T) 11 (revApp (tr m) (upd x 13 T 11)) 11 = _
    rw [upd_same, upd_other x 13 11 T rfl, hx 11]
    rfl
  have x1_o : forall i, Nat.beq i 13 = false -> Nat.beq i 11 = false -> x1 i = x i := by
    intro i h13 h11
    show upd (upd x 13 T) 11 _ i = x i
    rw [upd_other _ 11 i _ h11, upd_other x 13 i T h13]
  have x1_13 : x1 13 = T := by
    show upd (upd x 13 T) 11 _ 13 = T
    rw [upd_other _ 11 13 _ rfl, upd_same]
  cases clr_run prog cnt.length [7] (a + 7) x1 hc (fun r hr => by
      have e : Nat.beq r 7 = true := by
        cases e' : Nat.beq r 7 with
        | true => rfl
        | false =>
          have hr' : cond (Nat.beq r 7) true false = true := hr
          rw [e'] at hr'
          exact hr'
      rw [Nat.eq_of_beq_eq_true e, x1_o 7 rfl rfl, hx 7]
      exact Nat.le_refl _) with
  | intro K2 hK2 =>
    cases hK2 with
    | intro x2 h2 =>
      have x2_7 : x2 7 = [] := h2.2.2.1 7 rfl
      have x2_o : forall i, Nat.beq i 7 = false -> x2 i = x1 i := fun i h =>
        h2.2.2.2 i (show cond (Nat.beq i 7) false true = true by rw [h]; rfl)
      cases mvR prog (a + 8) 11 7 hm rfl (revApp (tr m) []) x2 ((x2_o 11 rfl).trans x1_11) x2_7 with
      | intro x3 h3 =>
        have j := run1_jmp prog (a + 13) L0 hj x3
        refine Exists.intro ((4 * (tr m).length + 2) + K2 + (3 * (revApp (tr m) []).length + 1) + 1)
          (Exists.intro x3 (And.intro ?_ (And.intro ?_ ?_)))
        · rw [len_revApp_nil, Found.Pnp23.tr_len]
          exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left h2.1 _) _) 1
        · exact runs_seq prog _ 1 a (a + 13) L0 x x3 x3
            (runs_seq prog _ _ a (a + 8) (a + 13) x x2 x3 (runs_seq prog _ _ a (a + 7) (a + 8) x x1 x2 s1 h2.2.1) h3.1) j
        · refine pt_of x3 (gst T N D F (tr m) cb) [13, 7, 11] (And.intro ?_ (And.intro ?_ (And.intro ?_ True.intro))) ?_
          · rw [h3.2.2.2 13 rfl rfl, x2_o 13 rfl, x1_13]
            rfl
          · rw [h3.2.1, rev_rev]
            rfl
          · rw [h3.2.2.1]
            rfl
          · intro i hi
            have c1 := an_cons i 13 _ hi
            have c2 := an_cons i 7 _ c1.2
            have c3 := an_cons i 11 _ c2.2
            rw [h3.2.2.2 i c3.1 c2.1, x2_o i c2.1, x1_o i c1.1 c3.1, hx i]
            show selR (Nat.beq i 13) _ _ = selR (Nat.beq i 13) _ _
            rw [c1.1, c2.1]
            rfl

/-! ## The eb token -/

def ebA (a L0 : Nat) : List Ins :=
  [.pop 7 (a + 1) (a + 3) (a + 6), .push 8 true, .jmp L0, .push 7 false, .push 8 false, .jmp L0,
    .push 7 true, .push 8 false, .jmp L0]

theorem eb_run (prog : List Ins) (a L0 : Nat) (hs : Sub prog a (ebA a L0))
    (T N D F cnt cb : List Bool) (x : Nat -> List Bool) (hx : forall i, x i = gst T N D F cnt cb i) :
    Exists fun K => Exists fun y => K <= 4 /\ Runs prog K a x L0 y /\
      forall i, y i = gst T N D F cnt (isNil cnt :: cb) i := by
  have i0 : nthI prog a = some (.pop 7 (a + 1) (a + 3) (a + 6)) := by
    have h := hs 0 _ rfl
    rw [Nat.add_zero] at h
    exact h
  cases cnt with
  | nil =>
    have s0 := run1_pop_nil prog a 7 (a + 1) (a + 3) (a + 6) i0 x (hx 7)
    have s1 := run1_push prog (a + 1) 8 true (hs 1 _ rfl) x
    have s2 := run1_jmp prog (a + 2) L0 (hs 2 _ rfl) (upd x 8 (true :: x 8))
    refine Exists.intro 3 (Exists.intro (upd x 8 (true :: x 8)) (And.intro (Nat.le_succ 3) (And.intro
      (runs_seq prog 2 1 a (a + 2) L0 x _ _ (runs_seq prog 1 1 a (a + 1) (a + 2) x x _ s0 s1) s2) ?_)))
    intro i
    show selR (Nat.beq i 8) (true :: x 8) (x i) = _
    rw [hx 8, hx i]
    cases e8 : Nat.beq i 8 with
    | true =>
      rw [Nat.eq_of_beq_eq_true e8]
      rfl
    | false =>
      rw [gst_val T N D F [] cb i, gst_val T N D F [] (isNil [] :: cb) i, e8]
      rfl
  | cons b l =>
    have s0 := run1_pop_cons prog a 7 (a + 1) (a + 3) (a + 6) i0 x b l (hx 7)
    let x1 := upd x 7 l
    let x2 := upd x1 7 (b :: x1 7)
    let x3 := upd x2 8 (false :: x2 8)
    have s13 : Runs prog 3 (Found.Pnp70.bsel b (a + 6) (a + 3)) x1 L0 x3 := by
      cases b with
      | false =>
        exact runs_seq prog 2 1 _ (a + 5) L0 x1 x3 x3 (runs_seq prog 1 1 (a + 3) (a + 4) (a + 5) x1 x2 x3
          (run1_push prog (a + 3) 7 false (hs 3 _ rfl) x1) (run1_push prog (a + 4) 8 false (hs 4 _ rfl) x2))
          (run1_jmp prog (a + 5) L0 (hs 5 _ rfl) x3)
      | true =>
        exact runs_seq prog 2 1 _ (a + 8) L0 x1 x3 x3 (runs_seq prog 1 1 (a + 6) (a + 7) (a + 8) x1 x2 x3
          (run1_push prog (a + 6) 7 true (hs 6 _ rfl) x1) (run1_push prog (a + 7) 8 false (hs 7 _ rfl) x2))
          (run1_jmp prog (a + 8) L0 (hs 8 _ rfl) x3)
    refine Exists.intro 4 (Exists.intro x3 (And.intro (Nat.le_refl 4) (And.intro
      (runs_seq prog 1 3 a _ L0 x x1 x3 s0 s13) ?_)))
    intro i
    show selR (Nat.beq i 8) (false :: x2 8) (selR (Nat.beq i 7) (b :: x1 7) (selR (Nat.beq i 7) l (x i))) = _
    have x2_8 : x2 8 = x 8 := (upd_other x1 7 8 _ rfl).trans (upd_other x 7 8 l rfl)
    rw [x2_8, hx 8, hx i]
    cases e8 : Nat.beq i 8 with
    | true =>
      rw [Nat.eq_of_beq_eq_true e8]
      rfl
    | false =>
      cases e7 : Nat.beq i 7 with
      | true =>
        rw [Nat.eq_of_beq_eq_true e7]
        show b :: upd x 7 l 7 = b :: l
        rw [upd_same]
      | false =>
        rw [gst_val T N D F (b :: l) cb i, gst_val T N D F (b :: l) (isNil (b :: l) :: cb) i, e8, e7]
        rfl

end Found.Owf171

#print axioms Found.Owf171.gst_val
#print axioms Found.Owf171.allEq_mem
#print axioms Found.Owf171.pt_of
#print axioms Found.Owf171.rdbl_val
#print axioms Found.Owf171.dbl2_val
#print axioms Found.Owf171.h_run
#print axioms Found.Owf171.eb_run
