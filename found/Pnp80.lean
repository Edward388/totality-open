/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece (T330 file series) 80. found/Pnp80 -- calling a decider on a built query and
  emptying its block again (toward search-to-decision on the register machine, open lemma
  O5rm).

  callP D: bldP (Pnp79) builds q = enc z (enc p (tr k)) in register 45; D relocated by 32
  (Pnp69) decides q; RD pushes the first bit of D's output (register 48) on register 22;
  clrAll 32 (sumR D + 17) (Pnp77) empties the block of D. Proved:
    * rd_run: RD = [pop 48 (empty -> 3, 0 -> 3, 1 -> 1), push 22 true, jmp 4, push 22 false];
    * calld_run: if D decides L within pe eD steps (Owf4.DecRM) and every register >= 32 is
      empty, then callP D ends with 22 = L q :: 22, registers 17, 18, 19, 21 as they were,
      every register >= 32 empty again and every other register below 32 kept, within
      8 Bn (2 S) + pe eD |q| + 3 + n (|q| + pe eD |q| + 1) steps (n = sumR D + 17).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp79
import found.Pnp76

namespace Found.Pnp80

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg upd upd_same upd_other nthI revApp run selR)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13 inpR_other sumR)
open Found.Pnp67 (relocP)
open Found.Pnp69 (relocP_len call_run)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons bsel)
open Found.Pnp74 (seqI fragHT Bn hi_lt e45 lt32)
open Found.Pnp77 (run_hi len_run clrAll clrAll_run)
open Found.Pnp79 (bldP bld_run)
open Found.Owf4 (DecRM outBit)

def rdP : List Ins := [.pop 48 3 3 1, .push 22 true, .jmp 4, .push 22 false]

def tl : List Bool -> List Bool
  | [] => []
  | _ :: t => t

theorem rd_run (prog : List Ins) (o : Nat) (hf : Frag prog o rdP) (x : Nat -> List Bool) :
    Exists fun N => Exists fun y => N <= 3 /\ Runs prog N o x (o + 4) y /\ y 22 = outBit (x 48) :: x 22 /\
      y 48 = tl (x 48) /\ (forall i, Nat.beq i 22 = false -> Nat.beq i 48 = false -> y i = x i) := by
  cases h : x 48 with
  | nil =>
    have s0 := run1_pop_nil prog o 48 (o + 3) (o + 3) (o + 1) (hf 0 _ rfl) x h
    have s1 := run1_push prog (o + 3) 22 false (hf 3 _ rfl) x
    refine Exists.intro 2 (Exists.intro _ (And.intro (Nat.le_succ 2) (And.intro
      (runs_seq prog 1 1 o (o + 3) (o + 4) x x _ s0 s1) (And.intro (upd_same _ _ _) (And.intro ?_ ?_)))))
    · rw [upd_other x 22 48 _ rfl, h]; rfl
    · intro i hi _; exact upd_other x 22 i _ hi
  | cons b t =>
    cases b with
    | false =>
      have s0 := run1_pop_cons prog o 48 (o + 3) (o + 3) (o + 1) (hf 0 _ rfl) x false t h
      have s1 := run1_push prog (o + 3) 22 false (hf 3 _ rfl) (upd x 48 t)
      refine Exists.intro 2 (Exists.intro _ (And.intro (Nat.le_succ 2) (And.intro
        (runs_seq prog 1 1 o (o + 3) (o + 4) x _ _ s0 s1) (And.intro ?_ (And.intro ?_ ?_)))))
      · rw [upd_same, upd_other x 48 22 t rfl]; rfl
      · rw [upd_other _ 22 48 _ rfl, upd_same]; rfl
      · intro i h1 h2; rw [upd_other _ 22 i _ h1, upd_other x 48 i t h2]
    | true =>
      have s0 := run1_pop_cons prog o 48 (o + 3) (o + 3) (o + 1) (hf 0 _ rfl) x true t h
      have s1 := run1_push prog (o + 1) 22 true (hf 1 _ rfl) (upd x 48 t)
      have s2 := run1_jmp prog (o + 2) (o + 4) (hf 2 _ rfl) (upd (upd x 48 t) 22 (true :: upd x 48 t 22))
      refine Exists.intro 3 (Exists.intro _ (And.intro (Nat.le_refl 3) (And.intro
        (runs_seq prog 2 1 o (o + 2) (o + 4) x _ _ (runs_seq prog 1 1 o (o + 1) (o + 2) x _ _ s0 s1) s2)
        (And.intro ?_ (And.intro ?_ ?_)))))
      · rw [upd_same, upd_other x 48 22 t rfl]; rfl
      · rw [upd_other _ 22 48 _ rfl, upd_same]; rfl
      · intro i h1 h2; rw [upd_other _ 22 i _ h1, upd_other x 48 i t h2]

theorem tl_len (l : List Bool) : (tl l).length <= l.length := by
  cases l with
  | nil => exact Nat.le_refl 0
  | cons b t => exact Nat.le_succ _

def nB (D : List Ins) : Nat := sumR D + 17

def callP (D : List Ins) : List Ins := seqI bldP (seqI (relocP 32 D) (seqI rdP (clrAll 32 (nB D))))

theorem inpR_len (q : List Bool) (j : Nat) : (inpR q j).length <= q.length := by
  show (selR (Nat.beq j 13) q []).length <= q.length
  cases Nat.beq j 13 with
  | true => exact Nat.le_refl _
  | false => exact Nat.zero_le _

theorem lt_of_ble' (a b : Nat) (h : Nat.ble (a + 1) b = true) : a < b := Nat.le_of_ble_eq_true h

theorem calld_run (prog : List Ins) (o : Nat) (D : List Ins) (eD : PE) (L : List Bool -> Bool)
    (hD : DecRM D eD L) (hf : Frag prog o (callP D)) (k : Nat) (p z : List Bool) (x : Nat -> List Bool)
    (h17 : x 17 = tr k) (h18 : x 18 = revApp p []) (h19 : x 19 = revApp z []) (h21 : x 21 = [])
    (hblk : forall i, x (i + 32) = []) :
    Exists fun N => Exists fun y =>
      N <= 8 * Bn ((k + p.length + z.length) + (k + p.length + z.length)) + 0 +
        pe eD (enc z (enc p (tr k))).length + 3 +
        nB D * ((enc z (enc p (tr k))).length + pe eD (enc z (enc p (tr k))).length + 1) /\
      Runs prog N o x (o + 44 + D.length + 4 + nB D) y /\
      y 22 = L (enc z (enc p (tr k))) :: x 22 /\ y 17 = tr k /\ y 18 = revApp p [] /\ y 19 = revApp z [] /\
      y 21 = [] /\ (forall i, y (i + 32) = []) /\
      (forall i, i < 32 -> Nat.beq i 17 = false -> Nat.beq i 18 = false -> Nat.beq i 19 = false ->
        Nat.beq i 21 = false -> Nat.beq i 22 = false -> y i = x i) := by
  have g1 := fragHT prog o bldP _ hf
  have g2 := fragHT prog (o + 44) (relocP 32 D) _ g1.2
  have g2' : Frag prog (o + 44 + D.length) (seqI rdP (clrAll 32 (nB D))) := by
    have e := g2.2; rw [relocP_len] at e; exact e
  have g3 := fragHT prog (o + 44 + D.length) rdP _ g2'
  cases bld_run prog o g1.1 k p z x h17 h18 h19 h21 (hblk 13) with
  | intro Nb hb =>
  cases hb with
  | intro y1 h1 =>
  -- the block holds the query only
  have hi1 : forall i, y1 (i + 32) = inpR (enc z (enc p (tr k))) i := by
    intro i
    cases e : Nat.beq i 13 with
    | true =>
      rw [Found.Pnp2.beq_eq i 13 e, inpR_13]
      exact h1.2.2.1
    | false =>
      rw [inpR_other _ i e]
      rw [h1.2.2.2.2.2.2.2 (i + 32) (hi_lt 17 i (lt32 17 rfl)) (hi_lt 18 i (lt32 18 rfl))
        (hi_lt 19 i (lt32 19 rfl)) (hi_lt 21 i (lt32 21 rfl)) (e45 i e)]
      exact hblk i
  cases hD (enc z (enc p (tr k))) with
  | intro ND hND =>
  cases hND with
  | intro yD hyD =>
  cases call_run prog (o + 44) 32 D g2.1 ND _ yD y1 y1 (And.intro hi1 (fun _ _ => rfl)) hyD.2.1 hyD.2.2.1 with
  | intro zz hz =>
  cases rd_run prog (o + 44 + D.length) g3.1 zz with
  | intro Nr hr =>
  cases hr with
  | intro w hw =>
  -- the block after the call: bounded, and empty beyond n
  have hzD : forall j, zz (j + 32) = (run D ND (Cfg.mk 0 (inpR (enc z (enc p (tr k)))))).regs j :=
    fun j => (hz.2.1 j).trans (hyD.2.1.2 j).symm
  have hM : forall j, j < nB D -> (w (32 + j)).length <=
      (enc z (enc p (tr k))).length + pe eD (enc z (enc p (tr k))).length := by
    intro j _
    have b0 : (zz (32 + j)).length <= (enc z (enc p (tr k))).length + pe eD (enc z (enc p (tr k))).length := by
      rw [Nat.add_comm 32 j, hzD j]
      exact Nat.le_trans (len_run D j ND _) (Nat.add_le_add (inpR_len _ j) hyD.1)
    cases e48 : Nat.beq (32 + j) 48 with
    | true =>
      rw [Found.Pnp2.beq_eq _ 48 e48, hw.2.2.2.1]
      rw [Found.Pnp2.beq_eq _ 48 e48] at b0
      exact Nat.le_trans (tl_len _) b0
    | false =>
      rw [hw.2.2.2.2 (32 + j) (Found.Pnp56.beq_gt _ 22 (Nat.lt_of_lt_of_le (lt32 22 rfl) (Nat.le_add_right 32 j))) e48]
      exact b0
  cases clrAll_run prog ((enc z (enc p (tr k))).length + pe eD (enc z (enc p (tr k))).length)
    (nB D) 32 (o + 44 + D.length + 4) w g3.2 hM with
  | intro Nc hc =>
  cases hc with
  | intro y hy =>
  have s := runs_seq prog _ Nc o (o + 44 + D.length + 4) (o + 44 + D.length + 4 + nB D) x w y
    (runs_seq prog _ Nr o (o + 44 + D.length) (o + 44 + D.length + 4) x zz w
      (runs_seq prog Nb ND o (o + 44) (o + 44 + D.length) x y1 zz h1.2.1 hz.1) hw.2.1) hy.2.1
  -- registers below 32
  have low : forall i, i < 32 -> Nat.beq i 22 = false -> y i = zz i := by
    intro i hi h22
    rw [hy.2.2.2 i (Or.inl hi)]
    exact hw.2.2.2.2 i h22 (Found.Pnp56.beq_lt i 48 (Nat.lt_trans hi (lt_of_ble' 32 48 rfl)))
  have low1 : forall i, i < 32 -> Nat.beq i 22 = false -> y i = y1 i :=
    fun i hi h22 => (low i hi h22).trans (hz.2.2 i hi)
  refine Exists.intro _ (Exists.intro y (And.intro ?_ (And.intro s ?_)))
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1.1 hyD.1) hw.1) hy.1
  · refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
    · rw [hy.2.2.2 22 (Or.inl (lt32 22 rfl)), hw.2.2.1, hz.2.2 22 (lt32 22 rfl), hz.2.1 16, hyD.2.2.2,
        h1.2.2.2.2.2.2.2 22 rfl rfl rfl rfl rfl]
    · exact (low1 17 (lt32 17 rfl) rfl).trans h1.2.2.2.1
    · exact (low1 18 (lt32 18 rfl) rfl).trans h1.2.2.2.2.1
    · exact (low1 19 (lt32 19 rfl) rfl).trans h1.2.2.2.2.2.1
    · exact (low1 21 (lt32 21 rfl) rfl).trans h1.2.2.2.2.2.2.1
    · intro i
      rw [Nat.add_comm i 32]
      cases Found.Pnp76.lt_or_le' i (nB D) with
      | inl h => exact hy.2.2.1 i h
      | inr h =>
        have h17 : 17 <= i := Nat.le_trans (Nat.le_add_left 17 (sumR D)) h
        rw [hy.2.2.2 (32 + i) (Or.inr (Nat.add_le_add_left h 32))]
        have n22 : Nat.beq (32 + i) 22 = false :=
          Found.Pnp56.beq_gt _ 22 (Nat.lt_of_lt_of_le (lt32 22 rfl) (Nat.le_add_right 32 i))
        have n48 : Nat.beq (32 + i) 48 = false := by
          rw [Nat.add_comm 32 i]
          exact (Found.Pnp56.beq_add_r i 16 32).trans (Found.Pnp56.beq_gt i 16 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) h17))
        rw [hw.2.2.2.2 (32 + i) n22 n48, Nat.add_comm 32 i, hzD i,
          run_hi D i (Nat.le_trans (Nat.le_add_right (sumR D) 17) h) ND _]
        exact inpR_other _ i (Found.Pnp56.beq_gt i 13 (Nat.lt_of_lt_of_le (lt_of_ble' 13 17 rfl) h17))
    · intro i hi a b c d e
      rw [low1 i hi e]
      exact h1.2.2.2.2.2.2.2 i a b c d (Found.Pnp56.beq_lt i 45 (Nat.lt_trans hi (lt_of_ble' 32 45 rfl)))

end Found.Pnp80

#print axioms Found.Pnp80.rd_run
#print axioms Found.Pnp80.tl_len
#print axioms Found.Pnp80.inpR_len
#print axioms Found.Pnp80.lt_of_ble'
#print axioms Found.Pnp80.calld_run
