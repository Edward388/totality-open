/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 147. found/Owf147 -- a register program computing the subset-sum hash (T332L, the
  hash law, 2).

  HX (28 instructions, relative targets, exit 28) works on registers W = 7 (the selector w),
  S = 8 (the seed s), A = 9 (the accumulator), B = 10, C = 11 (block counter), M = 12 (holds
  1^m), T = 14. Each round refills C with 1^m from M (through T), pops one bit of w and
    * on 0 pops min(m, |S|) bits of S (dropF);
    * on 1 pops S and A in step, pushing the XOR on B, until C, S or A runs out (inner, dt),
      then clears C and A and moves B back onto A (fin),
  so A runs through the fold Owf146.hF. Proved, for any placement Frag prog o HX:
    * clr_run: a one-instruction clearing loop;
    * ref1, ref2, refill, dropF, dt, inner, mv, fin: the parts;
    * hx_run: from o with W = w, S = s, A = a, B = C = T = [], M = 1^m the program reaches o + 28
      with A = hF m a w s within (|w| + 1)(13 m + 4 |a| + 8) steps, registers other than
      7, 8, 9, 10, 11, 12, 14 kept.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf143
import found.Owf146

namespace Found.Owf147

open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons)
open Found.Owf19 (xorL)
open Found.Owf146 (hF xorL_nil_r len_xorL_le)
open Found.Owf125 (app_nil' rev_rev revApp_len)

def HX : List Ins :=
  [.pop 12 4 1 1, .push 11 true, .push 14 true, .jmp 0,
   .pop 14 7 5 5, .push 12 true, .jmp 4,
   .pop 7 28 8 11,
   .pop 11 0 9 9, .pop 8 10 8 8, .pop 11 0 10 10,
   .pop 11 21 12 12, .pop 8 21 13 18, .pop 9 19 14 16, .push 10 false, .jmp 11, .push 10 true, .jmp 11,
   .pop 9 19 16 14,
   .pop 11 21 20 20, .pop 8 21 19 19,
   .pop 11 22 21 21, .pop 9 23 22 22, .pop 10 0 24 26, .push 9 false, .jmp 23, .push 9 true, .jmp 23]

theorem tr_snoc : forall (k : Nat) (m : List Bool), tr k ++ true :: m = true :: (tr k ++ m)
  | 0, _ => rfl
  | k + 1, m => congrArg (true :: ·) (tr_snoc k m)

theorem tr_len (n : Nat) : (tr n).length = n := Found.Pnp23.tr_len n

theorem len_revApp_nil (l : List Bool) : (revApp l []).length = l.length := by
  rw [revApp_len]
  rfl

/-! ## Clearing -/

theorem clr_run (prog : List Ins) (p e r : Nat) (h : nthI prog p = some (.pop r e p p)) :
    forall (l : List Bool) (x : Nat -> List Bool), x r = l ->
      Exists fun y => Runs prog (l.length + 1) p x e y /\ y r = [] /\ (forall i, Nat.beq i r = false -> y i = x i)
  | [], x, hx => Exists.intro x (And.intro (run1_pop_nil prog p r e p p h x hx) (And.intro hx (fun _ _ => rfl)))
  | b :: l, x, hx => by
    have s0 := run1_pop_cons prog p r e p p h x b l hx
    have s0' : Runs prog 1 p x p (upd x r l) := by
      cases b with
      | false => exact s0
      | true => exact s0
    cases clr_run prog p e r h l (upd x r l) (upd_same x r l) with
    | intro y hy =>
      refine Exists.intro y (And.intro ?_ (And.intro hy.2.1 (fun i hi => (hy.2.2 i hi).trans (upd_other x r i l hi))))
      have a := runs_seq prog 1 (l.length + 1) p p e x (upd x r l) y s0' hy.1
      rw [Nat.add_comm 1 (l.length + 1)] at a
      exact a

/-! ## Refilling the block counter -/

theorem ref1 (prog : List Ins) (o : Nat) (hf : Frag prog o HX) : forall (k : Nat) (x : Nat -> List Bool), x 12 = tr k ->
    Exists fun y => Runs prog (4 * k + 1) (o + 0) x (o + 4) y /\ y 12 = [] /\ y 11 = tr k ++ x 11 /\
      y 14 = tr k ++ x 14 /\
      (forall i, Nat.beq i 11 = false -> Nat.beq i 12 = false -> Nat.beq i 14 = false -> y i = x i)
  | 0, x, h => Exists.intro x (And.intro (run1_pop_nil prog (o + 0) 12 (o + 4) (o + 1) (o + 1) (hf 0 _ rfl) x h)
      (And.intro h (And.intro rfl (And.intro rfl (fun _ _ _ _ => rfl)))))
  | k + 1, x, h => by
    have s0 := run1_pop_cons prog (o + 0) 12 (o + 4) (o + 1) (o + 1) (hf 0 _ rfl) x true (tr k) h
    let x1 := upd x 12 (tr k)
    have s1 := run1_push prog (o + 1) 11 true (hf 1 _ rfl) x1
    let x2 := upd x1 11 (true :: x1 11)
    have s2 := run1_push prog (o + 2) 14 true (hf 2 _ rfl) x2
    let x3 := upd x2 14 (true :: x2 14)
    have s3 := run1_jmp prog (o + 3) (o + 0) (hf 3 _ rfl) x3
    cases ref1 prog o hf k x3 rfl with
    | intro y hy =>
      refine Exists.intro y (And.intro ?_ (And.intro hy.2.1 (And.intro ?_ (And.intro ?_ ?_))))
      · have a := runs_seq prog _ _ _ _ _ x x3 y (runs_seq prog _ _ _ _ _ x x3 x3 (runs_seq prog _ _ _ _ _ x x2 x3
          (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s2) s3) hy.1
        have e : 1 + 1 + 1 + 1 + (4 * k + 1) = 4 * (k + 1) + 1 := by lib_nat
        rw [e] at a
        exact a
      · rw [hy.2.2.1]
        exact tr_snoc k (x 11)
      · rw [hy.2.2.2.1]
        exact tr_snoc k (x 14)
      · intro i h11 h12 h14
        rw [hy.2.2.2.2 i h11 h12 h14]
        show upd (upd x1 11 _) 14 _ i = x i
        rw [upd_other _ 14 i _ h14, upd_other _ 11 i _ h11]
        exact upd_other x 12 i _ h12

theorem ref2 (prog : List Ins) (o : Nat) (hf : Frag prog o HX) : forall (k : Nat) (x : Nat -> List Bool), x 14 = tr k ->
    Exists fun y => Runs prog (3 * k + 1) (o + 4) x (o + 7) y /\ y 14 = [] /\ y 12 = tr k ++ x 12 /\
      (forall i, Nat.beq i 12 = false -> Nat.beq i 14 = false -> y i = x i)
  | 0, x, h => Exists.intro x (And.intro (run1_pop_nil prog (o + 4) 14 (o + 7) (o + 5) (o + 5) (hf 4 _ rfl) x h)
      (And.intro h (And.intro rfl (fun _ _ _ => rfl))))
  | k + 1, x, h => by
    have s0 := run1_pop_cons prog (o + 4) 14 (o + 7) (o + 5) (o + 5) (hf 4 _ rfl) x true (tr k) h
    let x1 := upd x 14 (tr k)
    have s1 := run1_push prog (o + 5) 12 true (hf 5 _ rfl) x1
    let x2 := upd x1 12 (true :: x1 12)
    have s2 := run1_jmp prog (o + 6) (o + 4) (hf 6 _ rfl) x2
    cases ref2 prog o hf k x2 rfl with
    | intro y hy =>
      refine Exists.intro y (And.intro ?_ (And.intro hy.2.1 (And.intro ?_ ?_)))
      · have a := runs_seq prog _ _ _ _ _ x x2 y (runs_seq prog _ _ _ _ _ x x2 x2
          (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s2) hy.1
        have e : 1 + 1 + 1 + (3 * k + 1) = 3 * (k + 1) + 1 := by lib_nat
        rw [e] at a
        exact a
      · rw [hy.2.2.1]
        exact tr_snoc k (x 12)
      · intro i h12 h14
        rw [hy.2.2.2 i h12 h14]
        show upd (upd x 14 _) 12 _ i = x i
        rw [upd_other _ 12 i _ h12]
        exact upd_other x 14 i _ h14

theorem refill (prog : List Ins) (o : Nat) (hf : Frag prog o HX) (m : Nat) (x : Nat -> List Bool)
    (h12 : x 12 = tr m) (h11 : x 11 = []) (h14 : x 14 = []) :
    Exists fun y => Runs prog (4 * m + 1 + (3 * m + 1)) (o + 0) x (o + 7) y /\ y 12 = tr m /\ y 11 = tr m /\ y 14 = [] /\
      (forall i, Nat.beq i 11 = false -> Nat.beq i 12 = false -> Nat.beq i 14 = false -> y i = x i) := by
  cases ref1 prog o hf m x h12 with
  | intro y1 h1 =>
    have e14 : y1 14 = tr m := by rw [h1.2.2.2.1, h14]; exact app_nil' _
    cases ref2 prog o hf m y1 e14 with
    | intro y h2 =>
      refine Exists.intro y (And.intro (runs_seq prog _ _ _ _ _ x y1 y h1.1 h2.1) (And.intro ?_ (And.intro ?_
        (And.intro h2.2.1 ?_))))
      · rw [h2.2.2.1, h1.2.1]
        exact app_nil' _
      · rw [h2.2.2.2 11 rfl rfl, h1.2.2.1, h11]
        exact app_nil' _
      · intro i a11 a12 a14
        rw [h2.2.2.2 i a12 a14]
        exact h1.2.2.2.2 i a11 a12 a14

/-! ## A 0 bit: drop a block of S -/

theorem dropF (prog : List Ins) (o : Nat) (hf : Frag prog o HX) : forall (c : Nat) (s : List Bool) (x : Nat -> List Bool),
    x 11 = tr c -> x 8 = s ->
    Exists fun N => Exists fun y => N <= 3 * c + 3 /\ Runs prog N (o + 8) x (o + 0) y /\ y 11 = [] /\
      y 8 = List.drop c s /\ (forall i, Nat.beq i 8 = false -> Nat.beq i 11 = false -> y i = x i)
  | 0, s, x, h11, h8 => Exists.intro 1 (Exists.intro x (And.intro (Nat.le_add_left 1 2) (And.intro
      (run1_pop_nil prog (o + 8) 11 (o + 0) (o + 9) (o + 9) (hf 8 _ rfl) x h11) (And.intro h11 (And.intro h8
      (fun _ _ _ => rfl))))))
  | c + 1, s, x, h11, h8 => by
    have s0 := run1_pop_cons prog (o + 8) 11 (o + 0) (o + 9) (o + 9) (hf 8 _ rfl) x true (tr c) h11
    let x1 := upd x 11 (tr c)
    cases s with
    | nil =>
      have s1 := run1_pop_nil prog (o + 9) 8 (o + 10) (o + 8) (o + 8) (hf 9 _ rfl) x1 h8
      cases clr_run prog (o + 10) (o + 0) 11 (hf 10 _ rfl) (tr c) x1 rfl with
      | intro y hy =>
        refine Exists.intro (1 + 1 + ((tr c).length + 1)) (Exists.intro y (And.intro ?_ (And.intro
          (runs_seq prog _ _ _ _ _ x x1 y (runs_seq prog _ _ _ _ _ x x1 x1 s0 s1) hy.1) (And.intro hy.2.1
          (And.intro ?_ ?_)))))
        · rw [tr_len]
          have e : 1 + 1 + (c + 1) = c + 3 := by rw [Nat.add_comm]
          rw [e]
          have e2 : 3 * (c + 1) + 3 = (c + 3) + (2 * c + 3) := by lib_nat
          rw [e2]
          exact Nat.le_add_right _ _
        · rw [hy.2.2 8 rfl]
          exact h8
        · intro i a8 a11
          rw [hy.2.2 i a11]
          exact upd_other x 11 i _ a11
    | cons b s =>
      have s1 := run1_pop_cons prog (o + 9) 8 (o + 10) (o + 8) (o + 8) (hf 9 _ rfl) x1 b s h8
      have s1' : Runs prog 1 (o + 9) x1 (o + 8) (upd x1 8 s) := by
        cases b with
        | false => exact s1
        | true => exact s1
      let x2 := upd x1 8 s
      cases dropF prog o hf c s x2 rfl rfl with
      | intro N hN =>
        cases hN with
        | intro y hy =>
          refine Exists.intro (1 + 1 + N) (Exists.intro y (And.intro ?_ (And.intro
            (runs_seq prog _ _ _ _ _ x x2 y (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1') hy.2.1)
            (And.intro hy.2.2.1 (And.intro hy.2.2.2.1 ?_)))))
          · have e : 3 * (c + 1) + 3 = 3 * c + 3 + 3 := rfl
            rw [e, Nat.add_comm (1 + 1) N]
            exact Nat.add_le_add hy.1 (Nat.le_succ 2)
          · intro i a8 a11
            rw [hy.2.2.2.2 i a8 a11]
            show upd (upd x 11 _) 8 _ i = x i
            rw [upd_other _ 8 i _ a8]
            exact upd_other x 11 i _ a11

/-! ## A 1 bit -/

theorem dt (prog : List Ins) (o : Nat) (hf : Frag prog o HX) : forall (c : Nat) (s : List Bool) (x : Nat -> List Bool),
    x 11 = tr c -> x 8 = s ->
    Exists fun N => Exists fun y => N <= 2 * c + 1 /\ Runs prog N (o + 19) x (o + 21) y /\
      y 8 = List.drop c s /\ (Exists fun c' => c' <= c /\ y 11 = tr c') /\
      (forall i, Nat.beq i 8 = false -> Nat.beq i 11 = false -> y i = x i)
  | 0, s, x, h11, h8 => Exists.intro 1 (Exists.intro x (And.intro (Nat.le_refl 1) (And.intro
      (run1_pop_nil prog (o + 19) 11 (o + 21) (o + 20) (o + 20) (hf 19 _ rfl) x h11) (And.intro h8
      (And.intro (Exists.intro 0 (And.intro (Nat.le_refl 0) h11)) (fun _ _ _ => rfl))))))
  | c + 1, s, x, h11, h8 => by
    have s0 := run1_pop_cons prog (o + 19) 11 (o + 21) (o + 20) (o + 20) (hf 19 _ rfl) x true (tr c) h11
    let x1 := upd x 11 (tr c)
    cases s with
    | nil =>
      have s1 := run1_pop_nil prog (o + 20) 8 (o + 21) (o + 19) (o + 19) (hf 20 _ rfl) x1 h8
      refine Exists.intro (1 + 1) (Exists.intro x1 (And.intro ?_ (And.intro (runs_seq prog _ _ _ _ _ x x1 x1 s0 s1)
        (And.intro h8 (And.intro (Exists.intro c (And.intro (Nat.le_succ c) rfl)) ?_)))))
      · exact Nat.le_add_left 2 (2 * c + 1)
      · intro i _ a11
        exact upd_other x 11 i _ a11
    | cons b s =>
      have s1 := run1_pop_cons prog (o + 20) 8 (o + 21) (o + 19) (o + 19) (hf 20 _ rfl) x1 b s h8
      have s1' : Runs prog 1 (o + 20) x1 (o + 19) (upd x1 8 s) := by
        cases b with
        | false => exact s1
        | true => exact s1
      let x2 := upd x1 8 s
      cases dt prog o hf c s x2 rfl rfl with
      | intro N hN =>
        cases hN with
        | intro y hy =>
          refine Exists.intro (1 + 1 + N) (Exists.intro y (And.intro ?_ (And.intro
            (runs_seq prog _ _ _ _ _ x x2 y (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1') hy.2.1)
            (And.intro hy.2.2.1 (And.intro ?_ ?_)))))
          · have e : 2 * (c + 1) + 1 = 2 * c + 1 + 2 := rfl
            rw [e, Nat.add_comm (1 + 1) N]
            exact Nat.add_le_add_right hy.1 2
          · cases hy.2.2.2.1 with
            | intro c' hc => exact Exists.intro c' (And.intro (Nat.le_trans hc.1 (Nat.le_succ c)) hc.2)
          · intro i a8 a11
            rw [hy.2.2.2.2 i a8 a11]
            show upd (upd x 11 _) 8 _ i = x i
            rw [upd_other _ 8 i _ a8]
            exact upd_other x 11 i _ a11

theorem le_in (c N : Nat) (h : N <= 2 * c + 1) : 1 + 1 + 1 + N <= 5 * (c + 1) + 1 := by
  rw [Nat.add_comm (1 + 1 + 1) N]
  refine Nat.le_trans (Nat.add_le_add_right h 3) ?_
  have e : 5 * (c + 1) + 1 = (2 * c + 1 + 3) + (3 * c + 2) := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem le_in2 (c N : Nat) (h : N <= 5 * c + 1) : 1 + 1 + 1 + 1 + 1 + N <= 5 * (c + 1) + 1 := by
  rw [Nat.add_comm (1 + 1 + 1 + 1 + 1) N]
  exact Nat.add_le_add_right h 5

/-- The XOR round on a 1 bit. -/
theorem inner (prog : List Ins) (o : Nat) (hf : Frag prog o HX) : forall (c : Nat) (s a bb : List Bool) (x : Nat -> List Bool),
    x 11 = tr c -> x 8 = s -> x 9 = a -> x 10 = bb ->
    Exists fun N => Exists fun y => N <= 5 * c + 1 /\ Runs prog N (o + 11) x (o + 21) y /\
      y 8 = List.drop c s /\ y 10 = revApp (xorL a (List.take c s)) bb /\
      (Exists fun c' => c' <= c /\ y 11 = tr c') /\ (y 9).length <= a.length /\
      (forall i, Nat.beq i 8 = false -> Nat.beq i 9 = false -> Nat.beq i 10 = false -> Nat.beq i 11 = false -> y i = x i)
  | 0, s, a, bb, x, h11, h8, h9, h10 => by
    refine Exists.intro 1 (Exists.intro x (And.intro (Nat.le_refl 1) (And.intro
      (run1_pop_nil prog (o + 11) 11 (o + 21) (o + 12) (o + 12) (hf 11 _ rfl) x h11) (And.intro h8 (And.intro ?_
      (And.intro (Exists.intro 0 (And.intro (Nat.le_refl 0) h11)) (And.intro (Nat.le_of_eq (congrArg List.length h9))
      (fun _ _ _ _ _ => rfl))))))))
    show x 10 = revApp (xorL a []) bb
    rw [xorL_nil_r]
    exact h10
  | c + 1, s, a, bb, x, h11, h8, h9, h10 => by
    have s0 := run1_pop_cons prog (o + 11) 11 (o + 21) (o + 12) (o + 12) (hf 11 _ rfl) x true (tr c) h11
    let x1 := upd x 11 (tr c)
    have fr1 : forall i, Nat.beq i 11 = false -> x1 i = x i := fun i a11 => upd_other x 11 i _ a11
    cases s with
    | nil =>
      have s1 := run1_pop_nil prog (o + 12) 8 (o + 21) (o + 13) (o + 18) (hf 12 _ rfl) x1 h8
      refine Exists.intro (1 + 1) (Exists.intro x1 (And.intro ?_ (And.intro (runs_seq prog _ _ _ _ _ x x1 x1 s0 s1)
        (And.intro h8 (And.intro ?_ (And.intro (Exists.intro c (And.intro (Nat.le_succ c) rfl))
        (And.intro (Nat.le_of_eq (congrArg List.length h9)) (fun i _ _ _ a11 => fr1 i a11))))))))
      · exact Nat.le_add_left 2 (5 * c + 4)
      · show x 10 = revApp (xorL a []) bb
        rw [xorL_nil_r]
        exact h10
    | cons sb s =>
      have s1 := run1_pop_cons prog (o + 12) 8 (o + 21) (o + 13) (o + 18) (hf 12 _ rfl) x1 sb s h8
      let x2 := upd x1 8 s
      have fr2 : forall i, Nat.beq i 8 = false -> Nat.beq i 11 = false -> x2 i = x i := fun i a8 a11 =>
        (upd_other x1 8 i _ a8).trans (fr1 i a11)
      have x2_9 : x2 9 = a := h9
      cases a with
      | nil =>
        -- the accumulator is exhausted: drop the rest of the block
        have s2 : Runs prog 1 (Found.Pnp70.bsel sb (o + 18) (o + 13)) x2 (o + 19) x2 := by
          cases sb with
          | false => exact run1_pop_nil prog (o + 13) 9 (o + 19) (o + 14) (o + 16) (hf 13 _ rfl) x2 x2_9
          | true => exact run1_pop_nil prog (o + 18) 9 (o + 19) (o + 16) (o + 14) (hf 18 _ rfl) x2 x2_9
        cases dt prog o hf c s x2 rfl rfl with
        | intro N hN =>
          cases hN with
          | intro y hy =>
            refine Exists.intro (1 + 1 + 1 + N) (Exists.intro y (And.intro (le_in c N hy.1) (And.intro
              (runs_seq prog _ _ _ _ _ x x2 y (runs_seq prog _ _ _ _ _ x x2 x2 (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s2) hy.2.1)
              (And.intro hy.2.2.1 (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
            · show y 10 = revApp [] bb
              rw [hy.2.2.2.2 10 rfl rfl]
              exact h10
            · cases hy.2.2.2.1 with
              | intro c' hc => exact Exists.intro c' (And.intro (Nat.le_trans hc.1 (Nat.le_succ c)) hc.2)
            · rw [hy.2.2.2.2 9 rfl rfl, x2_9]
              exact Nat.le_refl 0
            · intro i a8 _ _ a11
              rw [hy.2.2.2.2 i a8 a11]
              exact fr2 i a8 a11
      | cons ab a =>
        let x3 := upd x2 9 a
        have fr3 : forall i, Nat.beq i 8 = false -> Nat.beq i 9 = false -> Nat.beq i 11 = false -> x3 i = x i :=
          fun i a8 a9 a11 => (upd_other x2 9 i _ a9).trans (fr2 i a8 a11)
        let v := Found.Owf7.xb ab sb
        let x4 := upd x3 10 (v :: x3 10)
        have s23 : Runs prog (1 + 1 + 1) (Found.Pnp70.bsel sb (o + 18) (o + 13)) x2 (o + 11) x4 := by
          cases sb with
          | false =>
            have s2 := run1_pop_cons prog (o + 13) 9 (o + 19) (o + 14) (o + 16) (hf 13 _ rfl) x2 ab a x2_9
            cases ab with
            | false =>
              exact runs_seq prog _ _ _ _ _ x2 x4 x4 (runs_seq prog _ _ _ _ _ x2 x3 x4 s2
                (run1_push prog (o + 14) 10 false (hf 14 _ rfl) x3)) (run1_jmp prog (o + 15) (o + 11) (hf 15 _ rfl) x4)
            | true =>
              exact runs_seq prog _ _ _ _ _ x2 x4 x4 (runs_seq prog _ _ _ _ _ x2 x3 x4 s2
                (run1_push prog (o + 16) 10 true (hf 16 _ rfl) x3)) (run1_jmp prog (o + 17) (o + 11) (hf 17 _ rfl) x4)
          | true =>
            have s2 := run1_pop_cons prog (o + 18) 9 (o + 19) (o + 16) (o + 14) (hf 18 _ rfl) x2 ab a x2_9
            cases ab with
            | false =>
              exact runs_seq prog _ _ _ _ _ x2 x4 x4 (runs_seq prog _ _ _ _ _ x2 x3 x4 s2
                (run1_push prog (o + 16) 10 true (hf 16 _ rfl) x3)) (run1_jmp prog (o + 17) (o + 11) (hf 17 _ rfl) x4)
            | true =>
              exact runs_seq prog _ _ _ _ _ x2 x4 x4 (runs_seq prog _ _ _ _ _ x2 x3 x4 s2
                (run1_push prog (o + 14) 10 false (hf 14 _ rfl) x3)) (run1_jmp prog (o + 15) (o + 11) (hf 15 _ rfl) x4)
        have x4_10 : x4 10 = v :: bb := by
          show v :: x3 10 = v :: bb
          rw [fr3 10 rfl rfl rfl]
          exact congrArg (v :: ·) h10
        cases inner prog o hf c s a (v :: bb) x4 rfl rfl rfl x4_10 with
        | intro N hN =>
          cases hN with
          | intro y hy =>
            refine Exists.intro (1 + 1 + (1 + 1 + 1) + N) (Exists.intro y (And.intro ?_ (And.intro
              (runs_seq prog _ _ _ _ _ x x4 y (runs_seq prog _ _ _ _ _ x x2 x4 (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s23) hy.2.1)
              (And.intro hy.2.2.1 (And.intro hy.2.2.2.1 (And.intro ?_ (And.intro ?_ ?_)))))))
            · exact le_in2 c N hy.1
            · cases hy.2.2.2.2.1 with
              | intro c' hc => exact Exists.intro c' (And.intro (Nat.le_trans hc.1 (Nat.le_succ c)) hc.2)
            · exact Nat.le_trans hy.2.2.2.2.2.1 (Nat.le_succ _)
            · intro i a8 a9 a10 a11
              rw [hy.2.2.2.2.2.2 i a8 a9 a10 a11]
              show upd x3 10 _ i = x i
              rw [upd_other x3 10 i _ a10]
              exact fr3 i a8 a9 a11

/-! ## Closing a 1 round: clear C and A, move B onto A -/

theorem mv (prog : List Ins) (o : Nat) (hf : Frag prog o HX) : forall (l m : List Bool) (x : Nat -> List Bool),
    x 10 = l -> x 9 = m ->
    Exists fun y => Runs prog (3 * l.length + 1) (o + 23) x (o + 0) y /\ y 9 = revApp l m /\ y 10 = [] /\
      (forall i, Nat.beq i 9 = false -> Nat.beq i 10 = false -> y i = x i)
  | [], m, x, h10, h9 => Exists.intro x (And.intro
      (run1_pop_nil prog (o + 23) 10 (o + 0) (o + 24) (o + 26) (hf 23 _ rfl) x h10) (And.intro h9 (And.intro h10
      (fun _ _ _ => rfl))))
  | b :: l, m, x, h10, h9 => by
    have s0 := run1_pop_cons prog (o + 23) 10 (o + 0) (o + 24) (o + 26) (hf 23 _ rfl) x b l h10
    let x1 := upd x 10 l
    let x2 := upd x1 9 (b :: x1 9)
    have s12 : Runs prog (1 + 1) (Found.Pnp70.bsel b (o + 26) (o + 24)) x1 (o + 23) x2 := by
      cases b with
      | false =>
        exact runs_seq prog _ _ _ _ _ x1 x2 x2 (run1_push prog (o + 24) 9 false (hf 24 _ rfl) x1)
          (run1_jmp prog (o + 25) (o + 23) (hf 25 _ rfl) x2)
      | true =>
        exact runs_seq prog _ _ _ _ _ x1 x2 x2 (run1_push prog (o + 26) 9 true (hf 26 _ rfl) x1)
          (run1_jmp prog (o + 27) (o + 23) (hf 27 _ rfl) x2)
    have x2_9 : x2 9 = b :: m := by
      show b :: x1 9 = b :: m
      exact congrArg (b :: ·) h9
    cases mv prog o hf l (b :: m) x2 rfl x2_9 with
    | intro y hy =>
      refine Exists.intro y (And.intro ?_ (And.intro hy.2.1 (And.intro hy.2.2.1 ?_)))
      · have a := runs_seq prog _ _ _ _ _ x x2 y (runs_seq prog _ _ _ _ _ x x1 x2 s0 s12) hy.1
        have e : 1 + (1 + 1) + (3 * l.length + 1) = 3 * (b :: l).length + 1 := by
          show 1 + (1 + 1) + (3 * l.length + 1) = 3 * (l.length + 1) + 1
          generalize l.length = q
          lib_nat
        rw [e] at a
        exact a
      · intro i a9 a10
        rw [hy.2.2.2 i a9 a10]
        show upd x1 9 _ i = x i
        rw [upd_other x1 9 i _ a9]
        exact upd_other x 10 i _ a10

theorem fin (prog : List Ins) (o : Nat) (hf : Frag prog o HX) (x : Nat -> List Bool) :
    Exists fun y => Runs prog ((x 11).length + 1 + ((x 9).length + 1) + (3 * (x 10).length + 1)) (o + 21) x (o + 0) y /\
      y 9 = revApp (x 10) [] /\ y 10 = [] /\ y 11 = [] /\
      (forall i, Nat.beq i 9 = false -> Nat.beq i 10 = false -> Nat.beq i 11 = false -> y i = x i) := by
  cases clr_run prog (o + 21) (o + 22) 11 (hf 21 _ rfl) (x 11) x rfl with
  | intro y1 h1 =>
    have e9 : y1 9 = x 9 := h1.2.2 9 rfl
    cases clr_run prog (o + 22) (o + 23) 9 (hf 22 _ rfl) (y1 9) y1 rfl with
    | intro y2 h2 =>
      have e10 : y2 10 = x 10 := (h2.2.2 10 rfl).trans (h1.2.2 10 rfl)
      cases mv prog o hf (x 10) [] y2 e10 h2.2.1 with
      | intro y h3 =>
        refine Exists.intro y (And.intro ?_ (And.intro h3.2.1 (And.intro h3.2.2.1 (And.intro ?_ ?_))))
        · have a := runs_seq prog _ _ _ _ _ x y2 y (runs_seq prog _ _ _ _ _ x y1 y2 h1.1 h2.1) h3.1
          rw [e9] at a
          exact a
        · rw [h3.2.2.2 11 rfl rfl, h2.2.2 11 rfl]
          exact h1.2.1
        · intro i a9 a10 a11
          rw [h3.2.2.2 i a9 a10, h2.2.2 i a9]
          exact h1.2.2 i a11

/-! ## The whole program -/

theorem ar_true (m A Nin c' u v Q : Nat) (hin : Nin <= 5 * m + 1) (hc : c' <= m) (hu : u <= A) (hv : v <= A)
    (hQ : 13 * m + 4 * A + 8 <= Q) :
    4 * m + 1 + (3 * m + 1) + 1 + Nin + (c' + 1 + (u + 1) + (3 * v + 1)) <= Q := by
  refine Nat.le_trans ?_ hQ
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hin _) (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_right hc 1) (Nat.add_le_add_right hu 1)) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hv) 1))) ?_
  have e : 4 * m + 1 + (3 * m + 1) + 1 + (5 * m + 1) + (m + 1 + (A + 1) + (3 * A + 1)) + 1 = 13 * m + 4 * A + 8 := by
    lib_nat
  rw [← e]
  exact Nat.le_succ _

theorem ar_false (m A Nd Q : Nat) (hd : Nd <= 3 * m + 3) (hQ : 13 * m + 4 * A + 8 <= Q) :
    4 * m + 1 + (3 * m + 1) + 1 + Nd <= Q := by
  refine Nat.le_trans ?_ hQ
  refine Nat.le_trans (Nat.add_le_add_left hd _) ?_
  have e : 4 * m + 1 + (3 * m + 1) + 1 + (3 * m + 3) + (3 * m + 4 * A + 2) = 13 * m + 4 * A + 8 := by
    lib_nat
  rw [← e]
  exact Nat.le_add_right _ _

theorem ar_nil (m A Q : Nat) (hQ : 13 * m + 4 * A + 8 <= Q) : 4 * m + 1 + (3 * m + 1) + 1 <= (0 + 1) * Q := by
  rw [Nat.zero_add, Nat.one_mul]
  refine Nat.le_trans ?_ hQ
  have e : 4 * m + 1 + (3 * m + 1) + 1 + (6 * m + 4 * A + 5) = 13 * m + 4 * A + 8 := by
    lib_nat
  rw [← e]
  exact Nat.le_add_right _ _

theorem ar_comb (it N k Q : Nat) (hi : it <= Q) (hn : N <= (k + 1) * Q) : it + N <= (k + 1 + 1) * Q := by
  rw [Nat.succ_mul, Nat.add_comm it N]
  exact Nat.add_le_add hn hi

theorem hx_run (prog : List Ins) (o : Nat) (hf : Frag prog o HX) (m : Nat) :
    forall (w s a : List Bool) (x : Nat -> List Bool) (Q : Nat), 13 * m + 4 * a.length + 8 <= Q ->
      x 7 = w -> x 8 = s -> x 9 = a -> x 10 = [] -> x 11 = [] -> x 12 = tr m -> x 14 = [] ->
      Exists fun N => Exists fun y => N <= (w.length + 1) * Q /\ Runs prog N (o + 0) x (o + 28) y /\
        y 9 = hF m a w s /\
        (forall i, Nat.beq i 7 = false -> Nat.beq i 8 = false -> Nat.beq i 9 = false -> Nat.beq i 10 = false ->
          Nat.beq i 11 = false -> Nat.beq i 12 = false -> Nat.beq i 14 = false -> y i = x i) := by
  intro w
  induction w with
  | nil =>
    intro s a x Q hQ h7 h8 h9 h10 h11 h12 h14
    cases refill prog o hf m x h12 h11 h14 with
    | intro y1 r1 =>
      have s1 := run1_pop_nil prog (o + 7) 7 (o + 28) (o + 8) (o + 11) (hf 7 _ rfl) y1 ((r1.2.2.2.2 7 rfl rfl rfl).trans h7)
      refine Exists.intro _ (Exists.intro y1 (And.intro (ar_nil m a.length Q hQ) (And.intro
        (runs_seq prog _ _ _ _ _ x y1 y1 r1.1 s1) (And.intro ((r1.2.2.2.2 9 rfl rfl rfl).trans h9) ?_))))
      intro i _ _ _ _ a11 a12 a14
      exact r1.2.2.2.2 i a11 a12 a14
  | cons bw w ih =>
    intro s a x Q hQ h7 h8 h9 h10 h11 h12 h14
    cases refill prog o hf m x h12 h11 h14 with
    | intro y1 r1 =>
      have fr1 : forall i, Nat.beq i 11 = false -> Nat.beq i 12 = false -> Nat.beq i 14 = false -> y1 i = x i := r1.2.2.2.2
      have s1 := run1_pop_cons prog (o + 7) 7 (o + 28) (o + 8) (o + 11) (hf 7 _ rfl) y1 bw w ((fr1 7 rfl rfl rfl).trans h7)
      let x2 := upd y1 7 w
      have fr2 : forall i, Nat.beq i 7 = false -> Nat.beq i 11 = false -> Nat.beq i 12 = false -> Nat.beq i 14 = false ->
          x2 i = x i := fun i a7 a11 a12 a14 => (upd_other y1 7 i _ a7).trans (fr1 i a11 a12 a14)
      cases bw with
      | false =>
        cases dropF prog o hf m s x2 r1.2.2.1 ((fr2 8 rfl rfl rfl rfl).trans h8) with
        | intro Nd hd =>
          cases hd with
          | intro y3 hy3 =>
            have g : forall i, Nat.beq i 7 = false -> Nat.beq i 8 = false -> Nat.beq i 11 = false -> Nat.beq i 12 = false ->
                Nat.beq i 14 = false -> y3 i = x i := fun i a7 a8 a11 a12 a14 =>
              (hy3.2.2.2.2 i a8 a11).trans (fr2 i a7 a11 a12 a14)
            cases ih (List.drop m s) a y3 Q hQ (hy3.2.2.2.2 7 rfl rfl) hy3.2.2.2.1 ((g 9 rfl rfl rfl rfl rfl).trans h9)
                ((g 10 rfl rfl rfl rfl rfl).trans h10) hy3.2.2.1 ((hy3.2.2.2.2 12 rfl rfl).trans r1.2.1)
                ((hy3.2.2.2.2 14 rfl rfl).trans r1.2.2.2.1) with
            | intro N hN =>
              cases hN with
              | intro y hy =>
                refine Exists.intro _ (Exists.intro y (And.intro
                  (ar_comb _ N w.length Q (ar_false m a.length Nd Q hy3.1 hQ) hy.1) (And.intro
                  (runs_seq prog _ _ _ _ _ x y3 y (runs_seq prog _ _ _ _ _ x x2 y3 (runs_seq prog _ _ _ _ _ x y1 x2 r1.1 s1)
                    hy3.2.1) hy.2.1) (And.intro hy.2.2.1 ?_))))
                intro i a7 a8 a9 a10 a11 a12 a14
                rw [hy.2.2.2 i a7 a8 a9 a10 a11 a12 a14]
                exact g i a7 a8 a11 a12 a14
      | true =>
        cases inner prog o hf m s a [] x2 r1.2.2.1 ((fr2 8 rfl rfl rfl rfl).trans h8) ((fr2 9 rfl rfl rfl rfl).trans h9)
            ((fr2 10 rfl rfl rfl rfl).trans h10) with
        | intro Nin hin =>
          cases hin with
          | intro y3 hy3 =>
            cases fin prog o hf y3 with
            | intro y4 hy4 =>
              let X := xorL a (List.take m s)
              have g3 : forall i, Nat.beq i 7 = false -> Nat.beq i 8 = false -> Nat.beq i 9 = false ->
                  Nat.beq i 10 = false -> Nat.beq i 11 = false -> Nat.beq i 12 = false -> Nat.beq i 14 = false ->
                  y3 i = x i := fun i a7 a8 a9 a10 a11 a12 a14 =>
                (hy3.2.2.2.2.2.2 i a8 a9 a10 a11).trans (fr2 i a7 a11 a12 a14)
              have g4 : forall i, Nat.beq i 9 = false -> Nat.beq i 10 = false -> Nat.beq i 11 = false -> y4 i = y3 i :=
                hy4.2.2.2.2
              have y4_9 : y4 9 = X := by
                rw [hy4.2.1, hy3.2.2.2.1]
                exact rev_rev X
              have hX : X.length <= a.length := len_xorL_le a _
              have hQ' : 13 * m + 4 * X.length + 8 <= Q :=
                Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hX) _) 8) hQ
              cases ih (List.drop m s) X y4 Q hQ' ((g4 7 rfl rfl rfl).trans (hy3.2.2.2.2.2.2 7 rfl rfl rfl rfl))
                  ((g4 8 rfl rfl rfl).trans hy3.2.2.1) y4_9 hy4.2.2.1 hy4.2.2.2.1
                  ((g4 12 rfl rfl rfl).trans ((hy3.2.2.2.2.2.2 12 rfl rfl rfl rfl).trans r1.2.1))
                  ((g4 14 rfl rfl rfl).trans ((hy3.2.2.2.2.2.2 14 rfl rfl rfl rfl).trans r1.2.2.2.1)) with
              | intro N hN =>
                cases hN with
                | intro y hy =>
                  have hit : 4 * m + 1 + (3 * m + 1) + 1 + Nin +
                      ((y3 11).length + 1 + ((y3 9).length + 1) + (3 * (y3 10).length + 1)) <= Q := by
                    cases hy3.2.2.2.2.1 with
                    | intro c' hc =>
                      have l11 : (y3 11).length = c' := by rw [hc.2]; exact tr_len c'
                      have l10 : (y3 10).length <= a.length := by
                        rw [hy3.2.2.2.1, len_revApp_nil]
                        exact hX
                      rw [l11]
                      exact ar_true m a.length Nin c' _ _ Q hy3.1 hc.1 hy3.2.2.2.2.2.1 l10 hQ
                  refine Exists.intro _ (Exists.intro y (And.intro
                    (ar_comb _ N w.length Q hit hy.1) (And.intro
                    (runs_seq prog _ _ _ _ _ x y4 y (runs_seq prog _ _ _ _ _ x y3 y4 (runs_seq prog _ _ _ _ _ x x2 y3
                      (runs_seq prog _ _ _ _ _ x y1 x2 r1.1 s1) hy3.2.1) hy4.1) hy.2.1) (And.intro hy.2.2.1 ?_))))
                  intro i a7 a8 a9 a10 a11 a12 a14
                  rw [hy.2.2.2 i a7 a8 a9 a10 a11 a12 a14, g4 i a9 a10 a11]
                  exact g3 i a7 a8 a9 a10 a11 a12 a14

end Found.Owf147

#print axioms Found.Owf147.tr_snoc
#print axioms Found.Owf147.tr_len
#print axioms Found.Owf147.len_revApp_nil
#print axioms Found.Owf147.clr_run
#print axioms Found.Owf147.ref1
#print axioms Found.Owf147.ref2
#print axioms Found.Owf147.refill
#print axioms Found.Owf147.dropF
#print axioms Found.Owf147.dt
#print axioms Found.Owf147.le_in
#print axioms Found.Owf147.le_in2
#print axioms Found.Owf147.inner
#print axioms Found.Owf147.mv
#print axioms Found.Owf147.fin
#print axioms Found.Owf147.ar_true
#print axioms Found.Owf147.ar_false
#print axioms Found.Owf147.ar_nil
#print axioms Found.Owf147.ar_comb
#print axioms Found.Owf147.hx_run
