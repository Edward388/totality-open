/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece (T330 file series) 79. found/Pnp79 -- building a query for the decider of L_f
  (toward search-to-decision on the register machine, open lemma O5rm).

  Inverter registers: 17 = k in unary (tr k), 18 = p reversed, 19 = z reversed, 21 = scratch,
  45 = the input register of the decider block (13 + 32). bldP builds the query
  enc z (enc p (tr k)) (Pnp76 lf_yes, lf_sound) in register 45 and gives 17, 18, 19 back:
    COPY 17 45 21; MOVE 21 17; push 45 true (twice); DCOPY 18 45 21; MOVE 21 18;
    push 45 true (twice); DCOPY 19 45 21; MOVE 21 19.
  Proved:
    * bld_run: from o with 17 = tr k, 18 = revApp p [], 19 = revApp z [], 21 = [], 45 = [],
      bldP ends at o + 44 within 8 (4 (2 S) + 4) steps (S = k + |p| + |z|) with
      45 = enc z (enc p (tr k)), 17, 18, 19, 21 as they were, other registers kept.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp78
import found.Pnp75

namespace Found.Pnp79

open Found.Pnp20 (Ins Cfg upd upd_same upd_other nthI revApp move)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len revApp_tr app_nil'')
open Found.Pnp4 (dbl enc)
open Found.Pnp70 (run1_push)
open Found.Pnp74 (seqI fragHT move_spec Bn bB bC acc acc1 four revApp_len)
open Found.Pnp75 (revApp_nil2)
open Found.Pnp78 (copyP dcopyP dblRev dblRev_rev copy_run dcopy_run)

def two45 : List Ins := [.push 45 true, .push 45 true]

def bldP : List Ins :=
  seqI (copyP 17 45 21) (seqI (move 21 17) (seqI two45 (seqI (dcopyP 18 45 21) (seqI (move 21 18)
    (seqI two45 (seqI (dcopyP 19 45 21) (move 21 19)))))))

theorem two_run (prog : List Ins) (o : Nat) (hf : Frag prog o two45) (x : Nat -> List Bool) (q : List Bool)
    (hq : x 45 = q) : Exists fun y => Runs prog 2 o x (o + 2) y /\ y 45 = true :: true :: q /\
      (forall i, Nat.beq i 45 = false -> y i = x i) := by
  have s1 := run1_push prog o 45 true (hf 0 _ rfl) x
  have s2 := run1_push prog (o + 1) 45 true (hf 1 _ rfl) (upd x 45 (true :: x 45))
  have s := runs_seq prog 1 1 o (o + 1) (o + 2) x _ _ s1 s2
  refine Exists.intro _ (And.intro s (And.intro ?_ ?_))
  · rw [upd_same, upd_same, hq]
  · intro i hi
    rw [upd_other _ 45 i _ hi, upd_other _ 45 i _ hi]

theorem five_le (m : Nat) : 5 * m <= 4 * (m + m) := by
  rw [Nat.succ_mul 4 m, Nat.left_distrib]
  exact Nat.add_le_add_left (by rw [four]; exact Nat.le_add_left m _) _

theorem bF (m S : Nat) (h : m <= S) : 5 * m + 1 <= Bn (S + S) :=
  Nat.le_trans (Nat.add_le_add_right (five_le m) 1) (bC (m + m) (S + S) (Nat.add_le_add h h))

theorem b2 (n : Nat) : 2 <= Bn n := Nat.le_trans (Nat.le_add_left 2 2) (Nat.le_add_left 4 _)

theorem leSS (m S : Nat) (h : m <= S) : m <= S + S := Nat.le_trans h (Nat.le_add_right S S)

theorem bld_run (prog : List Ins) (o : Nat) (hf : Frag prog o bldP) (k : Nat) (p z : List Bool)
    (x : Nat -> List Bool) (h17 : x 17 = tr k) (h18 : x 18 = revApp p []) (h19 : x 19 = revApp z [])
    (h21 : x 21 = []) (h45 : x 45 = []) :
    Exists fun N => Exists fun y => N <= 8 * Bn ((k + p.length + z.length) + (k + p.length + z.length)) + 0 /\
      Runs prog N o x (o + 44) y /\ y 45 = enc z (enc p (tr k)) /\ y 17 = tr k /\ y 18 = revApp p [] /\
      y 19 = revApp z [] /\ y 21 = [] /\
      (forall i, Nat.beq i 17 = false -> Nat.beq i 18 = false -> Nat.beq i 19 = false ->
        Nat.beq i 21 = false -> Nat.beq i 45 = false -> y i = x i) := by
  have g1 := fragHT prog o (copyP 17 45 21) _ hf
  have g2 := fragHT prog (o + 7) (move 21 17) _ g1.2
  have g3 := fragHT prog (o + 12) two45 _ g2.2
  have g4 := fragHT prog (o + 14) (dcopyP 18 45 21) _ g3.2
  have g5 := fragHT prog (o + 23) (move 21 18) _ g4.2
  have g6 := fragHT prog (o + 28) two45 _ g5.2
  have g7 := fragHT prog (o + 30) (dcopyP 19 45 21) (move 21 19) g6.2
  -- COPY 17 45 21
  cases copy_run prog o 17 45 21 g1.1 rfl rfl rfl (tr k) [] [] x h17 h45 h21 with
  | intro y1 h1 =>
  -- MOVE 21 17
  cases move_spec prog (o + 7) 21 17 g2.1 rfl _ [] y1 h1.2.2.2.1 h1.2.1 with
  | intro y2 h2 =>
  -- push twice
  cases two_run prog (o + 12) g3.1 y2 _ ((h2.2.2.2 45 rfl rfl).trans h1.2.2.1) with
  | intro y3 h3 =>
  -- DCOPY 18 45 21
  have r18 : y3 18 = revApp p [] :=
    (h3.2.2 18 rfl).trans ((h2.2.2.2 18 rfl rfl).trans ((h1.2.2.2.2 18 rfl rfl rfl).trans h18))
  have r21 : y3 21 = [] := (h3.2.2 21 rfl).trans h2.2.1
  cases dcopy_run prog (o + 14) 18 45 21 g4.1 rfl rfl rfl _ _ [] y3 r18 h3.2.1 r21 with
  | intro y4 h4 =>
  -- MOVE 21 18
  cases move_spec prog (o + 23) 21 18 g5.1 rfl _ [] y4 h4.2.2.2.1 h4.2.1 with
  | intro y5 h5 =>
  cases two_run prog (o + 28) g6.1 y5 _ ((h5.2.2.2 45 rfl rfl).trans h4.2.2.1) with
  | intro y6 h6 =>
  have r19 : y6 19 = revApp z [] :=
    (h6.2.2 19 rfl).trans ((h5.2.2.2 19 rfl rfl).trans ((h4.2.2.2.2 19 rfl rfl rfl).trans ((h3.2.2 19 rfl).trans
      ((h2.2.2.2 19 rfl rfl).trans ((h1.2.2.2.2 19 rfl rfl rfl).trans h19)))))
  have r21' : y6 21 = [] := (h6.2.2 21 rfl).trans h5.2.1
  cases dcopy_run prog (o + 30) 19 45 21 g7.1 rfl rfl rfl _ _ [] y6 r19 h6.2.1 r21' with
  | intro y7 h7 =>
  cases move_spec prog (o + 39) 21 19 g7.2 rfl _ [] y7 h7.2.2.2.1 h7.2.1 with
  | intro y8 h8 =>
  have s := runs_seq prog _ _ o (o + 39) (o + 44) x y7 y8
    (runs_seq prog _ _ o (o + 30) (o + 39) x y6 y7
      (runs_seq prog _ _ o (o + 28) (o + 30) x y5 y6
        (runs_seq prog _ _ o (o + 23) (o + 28) x y4 y5
          (runs_seq prog _ _ o (o + 14) (o + 23) x y3 y4
            (runs_seq prog _ _ o (o + 12) (o + 14) x y2 y3
              (runs_seq prog _ _ o (o + 7) (o + 12) x y1 y2 h1.1 h2.1) h3.1) h4.1) h5.1) h6.1) h7.1) h8.1
  have mk : k <= k + p.length + z.length := Nat.le_trans (Nat.le_add_right k p.length) (Nat.le_add_right _ _)
  have mp : p.length <= k + p.length + z.length := Nat.le_trans (Nat.le_add_left p.length k) (Nat.le_add_right _ _)
  have mz : z.length <= k + p.length + z.length := Nat.le_add_left _ _
  have lk : (revApp (tr k) []).length = k := by rw [revApp_len, tr_len]; rfl
  have lp : (revApp (revApp p []) []).length = p.length := by rw [revApp_nil2]
  have lz : (revApp (revApp z []) []).length = z.length := by rw [revApp_nil2]
  have lpr : (revApp p []).length = p.length := by rw [revApp_len]; rfl
  have lzr : (revApp z []).length = z.length := by rw [revApp_len]; rfl
  refine Exists.intro _ (Exists.intro y8 (And.intro ?_ (And.intro s ?_)))
  · refine acc _ _ 7 _ 0 (acc _ _ 6 _ 0 (acc _ _ 5 _ 0 (acc _ _ 4 _ 0 (acc _ _ 3 _ 0 (acc _ _ 2 _ 0 (acc _ _ 1 _ 0
      (acc1 _ _ ?_) ?_) (b2 _)) ?_) ?_) (b2 _)) ?_) ?_
    · rw [tr_len]; exact Nat.le_trans (bC k _ (leSS _ _ mk)) (Nat.le_refl _)
    · rw [lk]; exact bB k _ (leSS _ _ mk)
    · rw [lpr]; exact bF _ _ mp
    · rw [lp]; exact bB _ _ (leSS _ _ mp)
    · rw [lzr]; exact bF _ _ mz
    · rw [lz]; exact bB _ _ (leSS _ _ mz)
  · have e45 : y8 45 = enc z (enc p (tr k)) := by
      show y8 45 = dbl z ++ true :: true :: (dbl p ++ true :: true :: tr k)
      rw [h8.2.2.2 45 rfl rfl, h7.2.2.1, dblRev_rev, dblRev_rev, revApp_tr, app_nil'']
    refine And.intro e45 (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro h8.2.1 ?_))))
    · rw [h8.2.2.2 17 rfl rfl, h7.2.2.2.2 17 rfl rfl rfl, h6.2.2 17 rfl, h5.2.2.2 17 rfl rfl,
        h4.2.2.2.2 17 rfl rfl rfl, h3.2.2 17 rfl, h2.2.2.1, revApp_nil2]
    · rw [h8.2.2.2 18 rfl rfl, h7.2.2.2.2 18 rfl rfl rfl, h6.2.2 18 rfl, h5.2.2.1, revApp_nil2]
    · rw [h8.2.2.1, revApp_nil2]
    · intro i a b c d e
      rw [h8.2.2.2 i d c, h7.2.2.2.2 i c e d, h6.2.2 i e, h5.2.2.2 i d b, h4.2.2.2.2 i b e d, h3.2.2 i e,
        h2.2.2.2 i d a, h1.2.2.2.2 i a e d]

end Found.Pnp79

#print axioms Found.Pnp79.two_run
#print axioms Found.Pnp79.five_le
#print axioms Found.Pnp79.bF
#print axioms Found.Pnp79.b2
#print axioms Found.Pnp79.leSS
#print axioms Found.Pnp79.bld_run
