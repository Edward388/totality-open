/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 142. found/Owf142 -- a counter-bounded streaming block (T332L, the
  rearrangement laws, 4).

  STR (29 instructions, relative targets, exit 29) reads register 13 = enc p R and register
  4 = w and appends to register 5, one bit per unit of the counter on register 3, the
  stream dbl p ++ dbl w ++ R; it stops at 29 as soon as the counter is empty or the stream
  ends:
    * c3_run: raw copy of register 13;
    * c2_run: the pairs of w, then c3;
    * c1_run: the pairs of p up to the separator, then c2;
  in each case register 5 gets the reverse of tk c (stream) in front, within 10 c + 7 steps,
  and every register other than 3, 4, 5, 13 is kept.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf141

namespace Found.Owf142

open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons)
open Found.Owf141 (tk)

def STR : List Ins :=
  [.pop 13 29 1 10, .pop 3 29 2 2, .push 5 false, .pop 13 29 4 7, .pop 3 29 5 5, .push 5 false, .jmp 0,
   .pop 3 29 8 8, .push 5 true, .jmp 0, .pop 13 11 11 11,
   .pop 4 22 12 17, .pop 3 29 13 13, .push 5 false, .pop 3 29 15 15, .push 5 false, .jmp 11,
   .pop 3 29 18 18, .push 5 false, .pop 3 29 20 20, .push 5 true, .jmp 11,
   .pop 13 29 23 26, .pop 3 29 24 24, .push 5 false, .jmp 22, .pop 3 29 27 27, .push 5 true, .jmp 22]

theorem tk_nil : forall c : Nat, tk c [] = []
  | 0 => rfl
  | _ + 1 => rfl

def Keep (x y : Nat -> List Bool) : Prop :=
  forall i, Nat.beq i 13 = false -> Nat.beq i 3 = false -> Nat.beq i 5 = false -> Nat.beq i 4 = false -> y i = x i

theorem keep_refl (x : Nat -> List Bool) : Keep x x := fun _ _ _ _ _ => rfl

theorem keep_upd (x y : Nat -> List Bool) (r : Nat) (v : List Bool) (hr : Nat.beq r 13 = true \/ Nat.beq r 3 = true \/
    Nat.beq r 5 = true \/ Nat.beq r 4 = true) (h : Keep (upd x r v) y) : Keep x y := by
  intro i h13 h3 h5 h4
  refine (h i h13 h3 h5 h4).trans ?_
  have hir : Nat.beq i r = false := by
    cases e : Nat.beq i r with
    | false => rfl
    | true =>
      have eir : i = r := Found.Pnp2.beq_eq i r e
      rw [eir] at h13 h3 h5 h4
      cases hr with
      | inl a => rw [a] at h13; cases h13
      | inr hr => cases hr with
        | inl a => rw [a] at h3; cases h3
        | inr hr => cases hr with
          | inl a => rw [a] at h5; cases h5
          | inr a => rw [a] at h4; cases h4
  exact upd_other x r i v hir

theorem c3_run (prog : List Ins) (o : Nat) (hf : Frag prog o STR) :
    forall (L : List Bool) (c : Nat) (x : Nat -> List Bool), x 13 = L -> x 3 = tr c ->
      Exists fun N => Exists fun y => N <= 4 * c + 2 /\ Runs prog N (o + 22) x (o + 29) y /\
        y 5 = revApp (tk c L) (x 5) /\ Keep x y := by
  intro L
  induction L with
  | nil =>
    intro c x h13 _
    refine Exists.intro 1 (Exists.intro x (And.intro (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _)) (And.intro
      (run1_pop_nil prog (o + 22) 13 (o + 29) (o + 23) (o + 26) (hf 22 _ rfl) x h13) (And.intro ?_ (keep_refl x)))))
    rw [tk_nil]; rfl
  | cons b L ih =>
    intro c x h13 h3
    have s0 := run1_pop_cons prog (o + 22) 13 (o + 29) (o + 23) (o + 26) (hf 22 _ rfl) x b L h13
    let x1 := upd x 13 L
    cases c with
    | zero =>
      have s1 : Runs prog 1 (Found.Pnp70.bsel b (o + 26) (o + 23)) x1 (o + 29) x1 := by
        cases b with
        | false => exact run1_pop_nil prog (o + 23) 3 (o + 29) (o + 24) (o + 24) (hf 23 _ rfl) x1 h3
        | true => exact run1_pop_nil prog (o + 26) 3 (o + 29) (o + 27) (o + 27) (hf 26 _ rfl) x1 h3
      refine Exists.intro 2 (Exists.intro x1 (And.intro (Nat.le_add_left 2 _) (And.intro (runs_seq prog 1 1 _ _ _ x x1 x1 s0 s1)
        (And.intro rfl (keep_upd x x1 13 L (Or.inl rfl) (keep_refl x1))))))
    | succ c =>
      have h3' : x1 3 = true :: tr c := h3
      let x2 := upd x1 3 (tr c)
      cases b with
      | false =>
        have s1 := run1_pop_cons prog (o + 23) 3 (o + 29) (o + 24) (o + 24) (hf 23 _ rfl) x1 true (tr c) h3'
        have s2 := run1_push prog (o + 24) 5 false (hf 24 _ rfl) x2
        let x3 := upd x2 5 (false :: x2 5)
        have s3 := run1_jmp prog (o + 25) (o + 22) (hf 25 _ rfl) x3
        cases ih c x3 rfl rfl with
        | intro N hN =>
          cases hN with
          | intro y hy =>
            refine Exists.intro (1 + 1 + 1 + 1 + N) (Exists.intro y (And.intro ?_ (And.intro
              (runs_seq prog _ _ _ _ _ x x3 y (runs_seq prog _ _ _ _ _ x x3 x3 (runs_seq prog _ _ _ _ _ x x2 x3
                (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s2) s3) hy.2.1) (And.intro ?_ ?_))))
            · have e : 1 + 1 + 1 + 1 + N = N + 4 := by rw [Nat.add_comm]
              rw [e]
              exact Nat.add_le_add_right hy.1 4
            · exact hy.2.2.1
            · exact keep_upd x y 13 L (Or.inl rfl) (keep_upd x1 y 3 _ (Or.inr (Or.inl rfl))
                (keep_upd x2 y 5 _ (Or.inr (Or.inr (Or.inl rfl))) hy.2.2.2))
      | true =>
        have s1 := run1_pop_cons prog (o + 26) 3 (o + 29) (o + 27) (o + 27) (hf 26 _ rfl) x1 true (tr c) h3'
        have s2 := run1_push prog (o + 27) 5 true (hf 27 _ rfl) x2
        let x3 := upd x2 5 (true :: x2 5)
        have s3 := run1_jmp prog (o + 28) (o + 22) (hf 28 _ rfl) x3
        cases ih c x3 rfl rfl with
        | intro N hN =>
          cases hN with
          | intro y hy =>
            refine Exists.intro (1 + 1 + 1 + 1 + N) (Exists.intro y (And.intro ?_ (And.intro
              (runs_seq prog _ _ _ _ _ x x3 y (runs_seq prog _ _ _ _ _ x x3 x3 (runs_seq prog _ _ _ _ _ x x2 x3
                (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s2) s3) hy.2.1) (And.intro ?_ ?_))))
            · have e : 1 + 1 + 1 + 1 + N = N + 4 := by rw [Nat.add_comm]
              rw [e]
              exact Nat.add_le_add_right hy.1 4
            · exact hy.2.2.1
            · exact keep_upd x y 13 L (Or.inl rfl) (keep_upd x1 y 3 _ (Or.inr (Or.inl rfl))
                (keep_upd x2 y 5 _ (Or.inr (Or.inr (Or.inl rfl))) hy.2.2.2))

theorem le4 (N c : Nat) (h : N <= 4 * c + 2) : N <= 10 * c + 5 :=
  Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul_right c (Nat.le_add_right 4 6)) (Nat.le_add_right 2 3))

theorem c2_run (prog : List Ins) (o : Nat) (hf : Frag prog o STR) (L : List Bool) :
    forall (w : List Bool) (c : Nat) (x : Nat -> List Bool), x 4 = w -> x 3 = tr c -> x 13 = L ->
      Exists fun N => Exists fun y => N <= 10 * c + 5 /\ Runs prog N (o + 11) x (o + 29) y /\
        y 5 = revApp (tk c (dbl w ++ L)) (x 5) /\ Keep x y := by
  intro w
  induction w with
  | nil =>
    intro c x h4 h3 h13
    have s0 := run1_pop_nil prog (o + 11) 4 (o + 22) (o + 12) (o + 17) (hf 11 _ rfl) x h4
    cases c3_run prog o hf L c x h13 h3 with
    | intro N hN =>
      cases hN with
      | intro y hy =>
        refine Exists.intro (1 + N) (Exists.intro y (And.intro ?_ (And.intro (runs_seq prog _ _ _ _ _ x x y s0 hy.2.1)
          (And.intro hy.2.2.1 hy.2.2.2))))
        rw [Nat.add_comm]
        exact Nat.le_trans (Nat.add_le_add_right hy.1 1) (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right c
          (Nat.le_add_right 4 6)) 3) (Nat.add_le_add_left (Nat.le_add_right 3 2) _))
  | cons b w ih =>
    intro c x h4 h3 h13
    have s0 := run1_pop_cons prog (o + 11) 4 (o + 22) (o + 12) (o + 17) (hf 11 _ rfl) x b w h4
    let x1 := upd x 4 w
    have k1 : forall y, Keep x1 y -> Keep x y := fun y h => keep_upd x y 4 w (Or.inr (Or.inr (Or.inr rfl))) h
    cases c with
    | zero =>
      have s1 : Runs prog 1 (Found.Pnp70.bsel b (o + 17) (o + 12)) x1 (o + 29) x1 := by
        cases b with
        | false => exact run1_pop_nil prog (o + 12) 3 (o + 29) (o + 13) (o + 13) (hf 12 _ rfl) x1 h3
        | true => exact run1_pop_nil prog (o + 17) 3 (o + 29) (o + 18) (o + 18) (hf 17 _ rfl) x1 h3
      exact Exists.intro 2 (Exists.intro x1 (And.intro (Nat.le_trans (Nat.le_add_right 2 3) (Nat.le_add_left 5 _))
        (And.intro (runs_seq prog 1 1 _ _ _ x x1 x1 s0 s1) (And.intro rfl (k1 x1 (keep_refl x1))))))
    | succ c =>
      have h3' : x1 3 = true :: tr c := h3
      let x2 := upd x1 3 (tr c)
      have k2 : forall y, Keep x2 y -> Keep x1 y := fun y h => keep_upd x1 y 3 _ (Or.inr (Or.inl rfl)) h
      have s1 : Runs prog 1 (Found.Pnp70.bsel b (o + 17) (o + 12)) x1 (Found.Pnp70.bsel b (o + 18) (o + 13)) x2 := by
        cases b with
        | false => exact run1_pop_cons prog (o + 12) 3 (o + 29) (o + 13) (o + 13) (hf 12 _ rfl) x1 true (tr c) h3'
        | true => exact run1_pop_cons prog (o + 17) 3 (o + 29) (o + 18) (o + 18) (hf 17 _ rfl) x1 true (tr c) h3'
      have s2 : Runs prog 1 (Found.Pnp70.bsel b (o + 18) (o + 13)) x2 (Found.Pnp70.bsel b (o + 19) (o + 14))
          (upd x2 5 (false :: x2 5)) := by
        cases b with
        | false => exact run1_push prog (o + 13) 5 false (hf 13 _ rfl) x2
        | true => exact run1_push prog (o + 18) 5 false (hf 18 _ rfl) x2
      let x3 := upd x2 5 (false :: x2 5)
      have k3 : forall y, Keep x3 y -> Keep x2 y := fun y h => keep_upd x2 y 5 _ (Or.inr (Or.inr (Or.inl rfl))) h
      cases c with
      | zero =>
        have h3'' : x3 3 = [] := rfl
        have s3 : Runs prog 1 (Found.Pnp70.bsel b (o + 19) (o + 14)) x3 (o + 29) x3 := by
          cases b with
          | false => exact run1_pop_nil prog (o + 14) 3 (o + 29) (o + 15) (o + 15) (hf 14 _ rfl) x3 h3''
          | true => exact run1_pop_nil prog (o + 19) 3 (o + 29) (o + 20) (o + 20) (hf 19 _ rfl) x3 h3''
        refine Exists.intro (1 + 1 + 1 + 1) (Exists.intro x3 (And.intro ?_ (And.intro
          (runs_seq prog _ _ _ _ _ x x3 x3 (runs_seq prog _ _ _ _ _ x x2 x3 (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s2) s3)
          (And.intro rfl (k1 x3 (k2 x3 (k3 x3 (keep_refl x3))))))))
        exact Nat.le_trans (Nat.le_add_right 4 1) (Nat.le_add_left 5 _)
      | succ c =>
        have h3'' : x3 3 = true :: tr c := rfl
        let x4 := upd x3 3 (tr c)
        have k4 : forall y, Keep x4 y -> Keep x3 y := fun y h => keep_upd x3 y 3 _ (Or.inr (Or.inl rfl)) h
        have s3 : Runs prog 1 (Found.Pnp70.bsel b (o + 19) (o + 14)) x3 (Found.Pnp70.bsel b (o + 20) (o + 15)) x4 := by
          cases b with
          | false => exact run1_pop_cons prog (o + 14) 3 (o + 29) (o + 15) (o + 15) (hf 14 _ rfl) x3 true (tr c) h3''
          | true => exact run1_pop_cons prog (o + 19) 3 (o + 29) (o + 20) (o + 20) (hf 19 _ rfl) x3 true (tr c) h3''
        have s4 : Runs prog 1 (Found.Pnp70.bsel b (o + 20) (o + 15)) x4 (Found.Pnp70.bsel b (o + 21) (o + 16))
            (upd x4 5 (b :: x4 5)) := by
          cases b with
          | false => exact run1_push prog (o + 15) 5 false (hf 15 _ rfl) x4
          | true => exact run1_push prog (o + 20) 5 true (hf 20 _ rfl) x4
        let x5 := upd x4 5 (b :: x4 5)
        have k5 : forall y, Keep x5 y -> Keep x4 y := fun y h => keep_upd x4 y 5 _ (Or.inr (Or.inr (Or.inl rfl))) h
        have s5 : Runs prog 1 (Found.Pnp70.bsel b (o + 21) (o + 16)) x5 (o + 11) x5 := by
          cases b with
          | false => exact run1_jmp prog (o + 16) (o + 11) (hf 16 _ rfl) x5
          | true => exact run1_jmp prog (o + 21) (o + 11) (hf 21 _ rfl) x5
        cases ih c x5 rfl rfl h13 with
        | intro N hN =>
          cases hN with
          | intro y hy =>
            refine Exists.intro (1 + 1 + 1 + 1 + 1 + 1 + N) (Exists.intro y (And.intro ?_ (And.intro
              (runs_seq prog _ _ _ _ _ x x5 y (runs_seq prog _ _ _ _ _ x x5 x5 (runs_seq prog _ _ _ _ _ x x4 x5
                (runs_seq prog _ _ _ _ _ x x3 x4 (runs_seq prog _ _ _ _ _ x x2 x3 (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s2) s3) s4) s5)
                hy.2.1) (And.intro hy.2.2.1 (k1 y (k2 y (k3 y (k4 y (k5 y hy.2.2.2)))))))))
            have e : 1 + 1 + 1 + 1 + 1 + 1 + N = N + 6 := by rw [Nat.add_comm]
            rw [e]
            have e2 : 10 * (c + 1 + 1) + 5 = 10 * c + 5 + 20 := by lib_nat
            rw [e2]
            exact Nat.add_le_add hy.1 (Nat.le_add_right 6 14)

theorem c1_run (prog : List Ins) (o : Nat) (hf : Frag prog o STR) (w R : List Bool) :
    forall (p : List Bool) (c : Nat) (x : Nat -> List Bool), x 13 = enc p R -> x 3 = tr c -> x 4 = w ->
      Exists fun N => Exists fun y => N <= 10 * c + 7 /\ Runs prog N o x (o + 29) y /\
        y 5 = revApp (tk c (dbl p ++ (dbl w ++ R))) (x 5) /\ Keep x y := by
  intro p
  induction p with
  | nil =>
    intro c x h13 h3 h4
    have s0 := run1_pop_cons prog o 13 (o + 29) (o + 1) (o + 10) (by have a := hf 0 _ rfl; rw [Nat.add_zero] at a; exact a) x true _ h13
    let x1 := upd x 13 (true :: R)
    have s1 := run1_pop_cons prog (o + 10) 13 (o + 11) (o + 11) (o + 11) (hf 10 _ rfl) x1 true R rfl
    let x2 := upd x1 13 R
    cases c2_run prog o hf R w c x2 h4 h3 rfl with
    | intro N hN =>
      cases hN with
      | intro y hy =>
        refine Exists.intro (1 + 1 + N) (Exists.intro y (And.intro ?_ (And.intro
          (runs_seq prog _ _ _ _ _ x x2 y (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) hy.2.1) (And.intro hy.2.2.1
            (keep_upd x y 13 _ (Or.inl rfl) (keep_upd x1 y 13 _ (Or.inl rfl) hy.2.2.2))))))
        have e : 1 + 1 + N = N + 2 := by rw [Nat.add_comm]
        rw [e]
        exact Nat.add_le_add_right hy.1 2
  | cons b p ih =>
    intro c x h13 h3 h4
    have s0 := run1_pop_cons prog o 13 (o + 29) (o + 1) (o + 10) (by have a := hf 0 _ rfl; rw [Nat.add_zero] at a; exact a) x false
      (b :: enc p R) h13
    let x1 := upd x 13 (b :: enc p R)
    have k1 : forall y, Keep x1 y -> Keep x y := fun y h => keep_upd x y 13 _ (Or.inl rfl) h
    cases c with
    | zero =>
      have s1 := run1_pop_nil prog (o + 1) 3 (o + 29) (o + 2) (o + 2) (hf 1 _ rfl) x1 h3
      exact Exists.intro 2 (Exists.intro x1 (And.intro (Nat.le_trans (Nat.le_add_right 2 5) (Nat.le_add_left 7 _))
        (And.intro (runs_seq prog 1 1 _ _ _ x x1 x1 s0 s1) (And.intro rfl (k1 x1 (keep_refl x1))))))
    | succ c =>
      have s1 := run1_pop_cons prog (o + 1) 3 (o + 29) (o + 2) (o + 2) (hf 1 _ rfl) x1 true (tr c) h3
      let x2 := upd x1 3 (tr c)
      have k2 : forall y, Keep x2 y -> Keep x1 y := fun y h => keep_upd x1 y 3 _ (Or.inr (Or.inl rfl)) h
      have s2 := run1_push prog (o + 2) 5 false (hf 2 _ rfl) x2
      let x3 := upd x2 5 (false :: x2 5)
      have k3 : forall y, Keep x3 y -> Keep x2 y := fun y h => keep_upd x2 y 5 _ (Or.inr (Or.inr (Or.inl rfl))) h
      have s3 := run1_pop_cons prog (o + 3) 13 (o + 29) (o + 4) (o + 7) (hf 3 _ rfl) x3 b (enc p R) rfl
      let x4 := upd x3 13 (enc p R)
      have k4 : forall y, Keep x4 y -> Keep x3 y := fun y h => keep_upd x3 y 13 _ (Or.inl rfl) h
      cases c with
      | zero =>
        have h3'' : x4 3 = [] := rfl
        have s4 : Runs prog 1 (Found.Pnp70.bsel b (o + 7) (o + 4)) x4 (o + 29) x4 := by
          cases b with
          | false => exact run1_pop_nil prog (o + 4) 3 (o + 29) (o + 5) (o + 5) (hf 4 _ rfl) x4 h3''
          | true => exact run1_pop_nil prog (o + 7) 3 (o + 29) (o + 8) (o + 8) (hf 7 _ rfl) x4 h3''
        refine Exists.intro (1 + 1 + 1 + 1 + 1) (Exists.intro x4 (And.intro ?_ (And.intro
          (runs_seq prog _ _ _ _ _ x x4 x4 (runs_seq prog _ _ _ _ _ x x3 x4 (runs_seq prog _ _ _ _ _ x x2 x3
            (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s2) s3) s4)
          (And.intro rfl (k1 x4 (k2 x4 (k3 x4 (k4 x4 (keep_refl x4)))))))))
        exact Nat.le_trans (Nat.le_add_right 5 2) (Nat.le_add_left 7 _)
      | succ c =>
        have h3'' : x4 3 = true :: tr c := rfl
        let x5 := upd x4 3 (tr c)
        have k5 : forall y, Keep x5 y -> Keep x4 y := fun y h => keep_upd x4 y 3 _ (Or.inr (Or.inl rfl)) h
        have s4 : Runs prog 1 (Found.Pnp70.bsel b (o + 7) (o + 4)) x4 (Found.Pnp70.bsel b (o + 8) (o + 5)) x5 := by
          cases b with
          | false => exact run1_pop_cons prog (o + 4) 3 (o + 29) (o + 5) (o + 5) (hf 4 _ rfl) x4 true (tr c) h3''
          | true => exact run1_pop_cons prog (o + 7) 3 (o + 29) (o + 8) (o + 8) (hf 7 _ rfl) x4 true (tr c) h3''
        have s5 : Runs prog 1 (Found.Pnp70.bsel b (o + 8) (o + 5)) x5 (Found.Pnp70.bsel b (o + 9) (o + 6))
            (upd x5 5 (b :: x5 5)) := by
          cases b with
          | false => exact run1_push prog (o + 5) 5 false (hf 5 _ rfl) x5
          | true => exact run1_push prog (o + 8) 5 true (hf 8 _ rfl) x5
        let x6 := upd x5 5 (b :: x5 5)
        have k6 : forall y, Keep x6 y -> Keep x5 y := fun y h => keep_upd x5 y 5 _ (Or.inr (Or.inr (Or.inl rfl))) h
        have s6 : Runs prog 1 (Found.Pnp70.bsel b (o + 9) (o + 6)) x6 o x6 := by
          cases b with
          | false => exact run1_jmp prog (o + 6) o (hf 6 _ rfl) x6
          | true => exact run1_jmp prog (o + 9) o (hf 9 _ rfl) x6
        cases ih c x6 rfl rfl (by show x 4 = w; exact h4) with
        | intro N hN =>
          cases hN with
          | intro y hy =>
            refine Exists.intro (1 + 1 + 1 + 1 + 1 + 1 + 1 + N) (Exists.intro y (And.intro ?_ (And.intro
              (runs_seq prog _ _ _ _ _ x x6 y (runs_seq prog _ _ _ _ _ x x6 x6 (runs_seq prog _ _ _ _ _ x x5 x6
                (runs_seq prog _ _ _ _ _ x x4 x5 (runs_seq prog _ _ _ _ _ x x3 x4 (runs_seq prog _ _ _ _ _ x x2 x3
                  (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s2) s3) s4) s5) s6)
                hy.2.1) (And.intro hy.2.2.1 (k1 y (k2 y (k3 y (k4 y (k5 y (k6 y hy.2.2.2))))))))))
            have e : 1 + 1 + 1 + 1 + 1 + 1 + 1 + N = N + 7 := by rw [Nat.add_comm]
            rw [e]
            have e2 : 10 * (c + 1 + 1) + 7 = 10 * c + 7 + 20 := by lib_nat
            rw [e2]
            exact Nat.add_le_add hy.1 (Nat.le_add_right 7 13)

end Found.Owf142

#print axioms Found.Owf142.tk_nil
#print axioms Found.Owf142.keep_refl
#print axioms Found.Owf142.keep_upd
#print axioms Found.Owf142.c3_run
#print axioms Found.Owf142.le4
#print axioms Found.Owf142.c2_run
#print axioms Found.Owf142.c1_run
