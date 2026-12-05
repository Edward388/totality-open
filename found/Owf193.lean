/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 193. found/Owf193 -- a binary logarithm block (T332L, computing FG, 9).

  LG (10 instructions, relative targets, exit 10) works on D = 1 (unary rest), O = 2 (holds
  1^(2^k)), T = 3 and K = 4 (holds 1^k). Each round takes 2^k marks off D (through T; T is
  moved back onto O twice, so O doubles) and adds one mark to K; the round that cannot finish
  ends the block. With Q = d + 2^k fixed along the rounds, from D = 1^d, O = 1^(2^k), K = 1^k it
  ends with K = 1^(k+j), 2^(k+j) <= Q < 2^(k+j+1).
    * inner_ok, inner_fail, back, round: the parts;
    * lg_run: the block, within (d + 1)(8 (d + 2^k) + 12) steps, registers other than 1-4 kept;
    * lgC_eq: 2^j <= n + 1 < 2^(j+1) gives lgC n = j + 1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf192

namespace Found.Owf193

open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp23 (tr)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons)
open Found.Owf73 (clog clog_up)
open Found.Owf77 (clog_le)
open Found.Owf123 (lgC)

def LG : List Ins :=
  [.pop 2 4 1 1, .pop 1 10 2 2, .push 3 true, .jmp 0,
   .pop 3 8 5 5, .push 2 true, .push 2 true, .jmp 4,
   .push 4 true, .jmp 0]

theorem inner_ok (prog : List Ins) (o : Nat) (hf : Frag prog o LG) (d' : Nat) :
    forall (a c : Nat) (x : Nat -> List Bool), x 2 = tr a -> x 1 = tr (d' + a) -> x 3 = tr c ->
      Exists fun y => Runs prog (4 * a + 1) (o + 0) x (o + 4) y /\ y 2 = [] /\ y 1 = tr d' /\ y 3 = tr (c + a) /\
        (forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> y i = x i)
  | 0, c, x, h2, h1, h3 => Exists.intro x (And.intro (run1_pop_nil prog (o + 0) 2 (o + 4) (o + 1) (o + 1) (hf 0 _ rfl) x h2)
      (And.intro h2 (And.intro h1 (And.intro h3 (fun _ _ _ _ => rfl)))))
  | a + 1, c, x, h2, h1, h3 => by
    have s0 := run1_pop_cons prog (o + 0) 2 (o + 4) (o + 1) (o + 1) (hf 0 _ rfl) x true (tr a) h2
    let x1 := upd x 2 (tr a)
    have e1 : x1 1 = true :: tr (d' + a) := (upd_other x 2 1 _ rfl).trans h1
    have s1 := run1_pop_cons prog (o + 1) 1 (o + 10) (o + 2) (o + 2) (hf 1 _ rfl) x1 true (tr (d' + a)) e1
    let x2 := upd x1 1 (tr (d' + a))
    have s2 := run1_push prog (o + 2) 3 true (hf 2 _ rfl) x2
    let x3 := upd x2 3 (true :: x2 3)
    have s3 := run1_jmp prog (o + 3) (o + 0) (hf 3 _ rfl) x3
    have g2 : x3 2 = tr a := (upd_other x2 3 2 _ rfl).trans ((upd_other x1 1 2 _ rfl).trans (upd_same x 2 _))
    have g1 : x3 1 = tr (d' + a) := (upd_other x2 3 1 _ rfl).trans (upd_same x1 1 _)
    have g3 : x3 3 = tr (c + 1) := by
      show upd x2 3 (true :: x2 3) 3 = true :: tr c
      rw [upd_same]
      exact congrArg (true :: ·) ((upd_other x1 1 3 _ rfl).trans ((upd_other x 2 3 _ rfl).trans h3))
    have ⟨y, hy⟩ := inner_ok prog o hf d' a (c + 1) x3 g2 g1 g3
    refine Exists.intro y (And.intro ?_ (And.intro hy.2.1 (And.intro hy.2.2.1 (And.intro ?_ ?_))))
    · have r := runs_seq prog _ _ _ _ _ x x3 y (runs_seq prog _ _ _ _ _ x x3 x3 (runs_seq prog _ _ _ _ _ x x2 x3
        (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s2) s3) hy.1
      have e : 1 + 1 + 1 + 1 + (4 * a + 1) = 4 * (a + 1) + 1 := by lib_nat
      rw [e] at r
      exact r
    · rw [hy.2.2.2.1]
      exact congrArg tr (by lib_nat)
    · intro i i1 i2 i3
      rw [hy.2.2.2.2 i i1 i2 i3]
      exact (upd_other x2 3 i _ i3).trans ((upd_other x1 1 i _ i1).trans (upd_other x 2 i _ i2))

theorem inner_fail (prog : List Ins) (o : Nat) (hf : Frag prog o LG) (e : Nat) :
    forall (d : Nat) (x : Nat -> List Bool), x 2 = tr ((e + 1) + d) -> x 1 = tr d ->
      Exists fun y => Runs prog (4 * d + 2) (o + 0) x (o + 10) y /\
        (forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> y i = x i)
  | 0, x, h2, h1 => by
    have h2' : x 2 = true :: tr e := h2
    have s0 := run1_pop_cons prog (o + 0) 2 (o + 4) (o + 1) (o + 1) (hf 0 _ rfl) x true (tr e) h2'
    have g1 : upd x 2 (tr e) 1 = [] := (upd_other x 2 1 _ rfl).trans h1
    have s1 := run1_pop_nil prog (o + 1) 1 (o + 10) (o + 2) (o + 2) (hf 1 _ rfl) (upd x 2 (tr e)) g1
    have r := runs_seq prog _ _ _ _ _ x _ _ s0 s1
    refine Exists.intro (upd x 2 (tr e)) (And.intro r ?_)
    intro i _ i2 _
    exact upd_other x 2 i _ i2
  | d + 1, x, h2, h1 => by
    have h2' : x 2 = true :: tr ((e + 1) + d) := h2
    have s0 := run1_pop_cons prog (o + 0) 2 (o + 4) (o + 1) (o + 1) (hf 0 _ rfl) x true _ h2'
    let x1 := upd x 2 (tr ((e + 1) + d))
    have e1 : x1 1 = true :: tr d := (upd_other x 2 1 _ rfl).trans h1
    have s1 := run1_pop_cons prog (o + 1) 1 (o + 10) (o + 2) (o + 2) (hf 1 _ rfl) x1 true (tr d) e1
    let x2 := upd x1 1 (tr d)
    have s2 := run1_push prog (o + 2) 3 true (hf 2 _ rfl) x2
    let x3 := upd x2 3 (true :: x2 3)
    have s3 := run1_jmp prog (o + 3) (o + 0) (hf 3 _ rfl) x3
    have g2 : x3 2 = tr ((e + 1) + d) := (upd_other x2 3 2 _ rfl).trans ((upd_other x1 1 2 _ rfl).trans (upd_same x 2 _))
    have g1 : x3 1 = tr d := (upd_other x2 3 1 _ rfl).trans (upd_same x1 1 _)
    have ⟨y, hy⟩ := inner_fail prog o hf e d x3 g2 g1
    refine Exists.intro y (And.intro ?_ ?_)
    · have r := runs_seq prog _ _ _ _ _ x x3 y (runs_seq prog _ _ _ _ _ x x3 x3 (runs_seq prog _ _ _ _ _ x x2 x3
        (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s2) s3) hy.1
      have e' : 1 + 1 + 1 + 1 + (4 * d + 2) = 4 * (d + 1) + 2 := by lib_nat
      rw [e'] at r
      exact r
    · intro i i1 i2 i3
      rw [hy.2 i i1 i2 i3]
      exact (upd_other x2 3 i _ i3).trans ((upd_other x1 1 i _ i1).trans (upd_other x 2 i _ i2))

theorem back (prog : List Ins) (o : Nat) (hf : Frag prog o LG) :
    forall (c q : Nat) (x : Nat -> List Bool), x 3 = tr c -> x 2 = tr q ->
      Exists fun y => Runs prog (4 * c + 1) (o + 4) x (o + 8) y /\ y 3 = [] /\ y 2 = tr (q + (c + c)) /\
        (forall i, Nat.beq i 2 = false -> Nat.beq i 3 = false -> y i = x i)
  | 0, q, x, h3, h2 => Exists.intro x (And.intro (run1_pop_nil prog (o + 4) 3 (o + 8) (o + 5) (o + 5) (hf 4 _ rfl) x h3)
      (And.intro h3 (And.intro h2 (fun _ _ _ => rfl))))
  | c + 1, q, x, h3, h2 => by
    have s0 := run1_pop_cons prog (o + 4) 3 (o + 8) (o + 5) (o + 5) (hf 4 _ rfl) x true (tr c) h3
    let x1 := upd x 3 (tr c)
    have s1 := run1_push prog (o + 5) 2 true (hf 5 _ rfl) x1
    let x2 := upd x1 2 (true :: x1 2)
    have s2 := run1_push prog (o + 6) 2 true (hf 6 _ rfl) x2
    let x3 := upd x2 2 (true :: x2 2)
    have s3 := run1_jmp prog (o + 7) (o + 4) (hf 7 _ rfl) x3
    have g3 : x3 3 = tr c := (upd_other x2 2 3 _ rfl).trans ((upd_other x1 2 3 _ rfl).trans (upd_same x 3 _))
    have g2 : x3 2 = tr (q + 2) := by
      show upd x2 2 (true :: x2 2) 2 = true :: true :: tr q
      rw [upd_same]
      show true :: upd x1 2 (true :: x1 2) 2 = _
      rw [upd_same]
      exact congrArg (fun l => true :: true :: l) ((upd_other x 3 2 _ rfl).trans h2)
    have ⟨y, hy⟩ := back prog o hf c (q + 2) x3 g3 g2
    refine Exists.intro y (And.intro ?_ (And.intro hy.2.1 (And.intro ?_ ?_)))
    · have r := runs_seq prog _ _ _ _ _ x x3 y (runs_seq prog _ _ _ _ _ x x3 x3 (runs_seq prog _ _ _ _ _ x x2 x3
        (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s2) s3) hy.1
      have e : 1 + 1 + 1 + 1 + (4 * c + 1) = 4 * (c + 1) + 1 := by lib_nat
      rw [e] at r
      exact r
    · rw [hy.2.2.1]
      exact congrArg tr (by lib_nat)
    · intro i i2 i3
      rw [hy.2.2.2 i i2 i3]
      exact (upd_other x2 2 i _ i2).trans ((upd_other x1 2 i _ i2).trans (upd_other x 3 i _ i3))

/-- One full round. -/
theorem round (prog : List Ins) (o : Nat) (hf : Frag prog o LG) (k d' : Nat) (x : Nat -> List Bool)
    (h1 : x 1 = tr (d' + pow2 k)) (h2 : x 2 = tr (pow2 k)) (h3 : x 3 = []) (h4 : x 4 = tr k) :
    Exists fun y => Runs prog (8 * pow2 k + 4) (o + 0) x (o + 0) y /\ y 1 = tr d' /\ y 2 = tr (pow2 (k + 1)) /\
      y 3 = [] /\ y 4 = tr (k + 1) /\
      (forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false -> y i = x i) := by
  have ⟨y1, hy1⟩ := inner_ok prog o hf d' (pow2 k) 0 x h2 h1 h3
  have ⟨y2, hy2⟩ := back prog o hf (0 + pow2 k) 0 y1 hy1.2.2.2.1 hy1.2.1
  have s8 := run1_push prog (o + 8) 4 true (hf 8 _ rfl) y2
  let z1 := upd y2 4 (true :: y2 4)
  have s9 := run1_jmp prog (o + 9) (o + 0) (hf 9 _ rfl) z1
  have kz : forall i, Nat.beq i 4 = false -> z1 i = y2 i := fun i b => upd_other y2 4 i _ b
  refine Exists.intro z1 (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
  · have r := runs_seq prog _ _ _ _ _ x z1 z1 (runs_seq prog _ _ _ _ _ x y2 z1
      (runs_seq prog _ _ _ _ _ x y1 y2 hy1.1 hy2.1) s8) s9
    have e : 4 * pow2 k + 1 + (4 * (0 + pow2 k) + 1) + 1 + 1 = 8 * pow2 k + 4 := by
      generalize pow2 k = P
      lib_nat
    rw [e] at r
    exact r
  · exact (kz 1 rfl).trans ((hy2.2.2.2 1 rfl rfl).trans hy1.2.2.1)
  · rw [kz 2 rfl, hy2.2.2.1]
    exact congrArg tr (show 0 + ((0 + pow2 k) + (0 + pow2 k)) = pow2 k + pow2 k by
      generalize pow2 k = P
      lib_nat)
  · exact (kz 3 rfl).trans hy2.2.1
  · show upd y2 4 (true :: y2 4) 4 = true :: tr k
    rw [upd_same, hy2.2.2.2 4 rfl rfl, hy1.2.2.2.2 4 rfl rfl rfl, h4]
  · intro i i1 i2 i3 i4
    rw [kz i i4, hy2.2.2.2 i i2 i3, hy1.2.2.2.2 i i1 i2 i3]

theorem lg_fail (prog : List Ins) (o : Nat) (hf : Frag prog o LG) (d k : Nat) (x : Nat -> List Bool)
    (hlt : d < pow2 k) (h1 : x 1 = tr d) (h2 : x 2 = tr (pow2 k)) (h4 : x 4 = tr k) :
    Exists fun j => Exists fun N => Exists fun y => N <= (d + 1) * (8 * (d + pow2 k) + 12) /\
      Runs prog N (o + 0) x (o + 10) y /\ y 4 = tr (k + j) /\
      pow2 (k + j) <= d + pow2 k /\ d + pow2 k < pow2 (k + j + 1) /\
      (forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false -> y i = x i) := by
  have ⟨e, he⟩ := Found.Pnp85.le_dest (n := d + 1) hlt
  have h2' : x 2 = tr ((e + 1) + d) := by
    rw [h2]
    exact congrArg tr (by rw [<- he]; lib_nat)
  have ⟨y, hy⟩ := inner_fail prog o hf e d x h2' h1
  refine Exists.intro 0 (Exists.intro (4 * d + 2) (Exists.intro y (And.intro ?_ (And.intro hy.1
    (And.intro ((hy.2 4 rfl rfl rfl).trans h4) (And.intro (Nat.le_add_left _ d) (And.intro ?_ ?_)))))))
  · refine Nat.le_trans (Nat.le.intro (k := 8 * d + 10) (show 4 * d + 2 + (8 * d + 10) = (d + 1) * 12 by lib_nat)) ?_
    exact Nat.mul_le_mul_left (d + 1) (Nat.le_add_left 12 _)
  · show d + pow2 k < pow2 k + pow2 k
    exact Nat.add_lt_add_right hlt _
  · intro i i1 i2 i3 _
    exact hy.2 i i1 i2 i3

theorem cost_ar (P d' N : Nat) (hP : 1 <= P) (hN : N <= (d' + 1) * (8 * (d' + (P + P)) + 12)) :
    8 * P + 4 + N <= (d' + P + 1) * (8 * ((d' + P) + P) + 12) := by
  have eQ : d' + (P + P) = (d' + P) + P := by lib_nat
  rw [eQ] at hN
  let X := 8 * ((d' + P) + P) + 12
  have hc : 8 * P + 4 <= X := Nat.le.intro (k := 8 * d' + 8 * P + 8)
    (by show 8 * P + 4 + (8 * d' + 8 * P + 8) = 8 * ((d' + P) + P) + 12; lib_nat)
  refine Nat.le_trans (Nat.add_le_add hc hN) ?_
  have e : X + (d' + 1) * X = (d' + 2) * X := by lib_nat
  rw [e]
  have h2 : d' + 2 <= d' + P + 1 :=
    Nat.le_trans (Nat.add_le_add_left hP (d' + 1)) (Nat.le_of_eq (show d' + 1 + P = d' + P + 1 by lib_nat))
  exact Nat.mul_le_mul_right X h2

theorem lg_run (prog : List Ins) (o : Nat) (hf : Frag prog o LG) :
    forall (F d k : Nat) (x : Nat -> List Bool), d <= F -> x 1 = tr d -> x 2 = tr (pow2 k) -> x 3 = [] -> x 4 = tr k ->
      Exists fun j => Exists fun N => Exists fun y => N <= (d + 1) * (8 * (d + pow2 k) + 12) /\
        Runs prog N (o + 0) x (o + 10) y /\ y 4 = tr (k + j) /\
        pow2 (k + j) <= d + pow2 k /\ d + pow2 k < pow2 (k + j + 1) /\
        (forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false -> y i = x i)
  | 0, d, k, x, hF, h1, h2, _, h4 => by
    cases Nat.lt_or_ge d (pow2 k) with
    | inl hlt => exact lg_fail prog o hf d k x hlt h1 h2 h4
    | inr hge =>
      have a : 1 <= 0 := Nat.le_trans (Nat.le_trans (Found.Owf1.pow2_pos k) hge) hF
      exact absurd a (Nat.not_succ_le_zero _)
  | F + 1, d, k, x, hF, h1, h2, h3, h4 => by
    cases Nat.lt_or_ge d (pow2 k) with
    | inl hlt => exact lg_fail prog o hf d k x hlt h1 h2 h4
    | inr hge =>
      have ⟨d', hd⟩ := Found.Pnp85.le_dest hge
      have hP := Found.Owf1.pow2_pos k
      have h1' : x 1 = tr (d' + pow2 k) := by
        rw [h1, <- hd, Nat.add_comm (pow2 k) d']
      have ⟨y1, hy1⟩ := round prog o hf k d' x h1' h2 h3 h4
      have hF' : d' <= F := by
        have a : d' + 1 <= F + 1 := by
          refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_of_eq hd) hF)
          rw [Nat.add_comm (pow2 k) d']
          exact Nat.add_le_add_left hP d'
        exact Nat.le_of_succ_le_succ a
      have ⟨j', N', y, hy⟩ := lg_run prog o hf F d' (k + 1) y1 hF' hy1.2.1 hy1.2.2.1 hy1.2.2.2.1 hy1.2.2.2.2.1
      have eQ : d' + pow2 (k + 1) = d + pow2 k := by
        rw [<- hd]
        show d' + (pow2 k + pow2 k) = _
        generalize pow2 k = P
        lib_nat
      have eK : k + 1 + j' = k + (j' + 1) := by lib_nat
      refine Exists.intro (j' + 1) (Exists.intro (8 * pow2 k + 4 + N') (Exists.intro y (And.intro ?_ (And.intro
        (runs_seq prog _ _ _ _ _ x y1 y hy1.1 hy.2.1) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
      · rw [<- hd, Nat.add_comm (pow2 k) d']
        exact cost_ar (pow2 k) d' N' hP hy.1
      · rw [hy.2.2.1, eK]
      · rw [<- eQ, <- eK]
        exact hy.2.2.2.1
      · rw [<- eQ, <- eK]
        exact hy.2.2.2.2.1
      · intro i i1 i2 i3 i4
        rw [hy.2.2.2.2.2 i i1 i2 i3 i4]
        exact hy1.2.2.2.2.2 i i1 i2 i3 i4

/-- The block computes lgC n: started from D = 1^n, O = 1, K = [] it ends with K = 1^j, j + 1 = lgC n. -/
theorem lgC_eq (n j : Nat) (h1 : pow2 j <= n + 1) (h2 : n + 1 < pow2 (j + 1)) : lgC n = j + 1 := by
  refine Nat.le_antisymm (clog_le (n + 2) (j + 1) h2) ?_
  cases Nat.lt_or_ge (lgC n) (j + 1) with
  | inr h => exact h
  | inl h =>
    have a : n + 2 <= pow2 j :=
      Nat.le_trans (clog_up (n + 2)) (Found.Owf95.pow2_le _ _ (Nat.le_of_succ_le_succ h))
    exact absurd (Nat.le_trans a h1) (Nat.not_succ_le_self _)

end Found.Owf193

#print axioms Found.Owf193.inner_ok
#print axioms Found.Owf193.inner_fail
#print axioms Found.Owf193.back
#print axioms Found.Owf193.round
#print axioms Found.Owf193.lg_fail
#print axioms Found.Owf193.cost_ar
#print axioms Found.Owf193.lg_run
#print axioms Found.Owf193.lgC_eq
