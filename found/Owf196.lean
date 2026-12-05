/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 196. found/Owf196 -- reading a bit string as a unary number, and the unary minimum
  (T332L, computing FG, 12).

    * horner: horner (b :: g) v = horner g (2 v + b); hr_rev: horner (revApp g m) v =
      horner m (valB g + 2^|g| v), so a register holding revApp g [] is read to valB g;
      horner_ge, valB_lt;
    * hn_run: the loop (G = 14, V = 15, T = 17) "pop a bit of G; move V onto T; move T back
      onto V twice; on 1 push one more mark" placed at p turns V = 1^v into V = 1^(horner g v);
    * cl_succ, mn_run: the loop (15, 18 into 19) "pop both, push one" writes 1^(cl v c).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf195

namespace Found.Owf196

open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins nthI upd revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons)
open Found.Owf2 (bv)
open Found.Owf99 (valB cl cl_le cl_eq)
open Found.Owf129 (Sub sub_frag)
open Found.Owf133 (pushL loopF costL loop_run loopF_r loopF_other)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf148 (mvR)
open Found.Owf195 (tr_app cost_tr dd_val)

def horner : List Bool -> Nat -> Nat
  | [], v => v
  | false :: g, v => horner g (v + v)
  | true :: g, v => horner g (v + v + 1)

theorem hr_rev : forall (g m : List Bool) (v : Nat), horner (revApp g m) v = horner m (valB g + pow2 g.length * v)
  | [], m, v => by
    show horner m v = horner m (0 + 1 * v)
    rw [Found.Pnp115.one_mul' v, Nat.zero_add v]
  | false :: g, m, v => by
    show horner (revApp g (false :: m)) v = _
    rw [hr_rev g (false :: m) v]
    show horner m ((valB g + pow2 g.length * v) + (valB g + pow2 g.length * v)) =
      horner m ((0 + 2 * valB g) + (pow2 g.length + pow2 g.length) * v)
    exact congrArg (horner m) (by
      generalize valB g = A
      generalize pow2 g.length = P
      lib_nat)
  | true :: g, m, v => by
    show horner (revApp g (true :: m)) v = _
    rw [hr_rev g (true :: m) v]
    show horner m ((valB g + pow2 g.length * v) + (valB g + pow2 g.length * v) + 1) =
      horner m ((1 + 2 * valB g) + (pow2 g.length + pow2 g.length) * v)
    exact congrArg (horner m) (by
      generalize valB g = A
      generalize pow2 g.length = P
      lib_nat)

theorem horner_val (g : List Bool) : horner (revApp g []) 0 = valB g := hr_rev g [] 0

theorem horner_ge : forall (g : List Bool) (v : Nat), v <= horner g v
  | [], _ => Nat.le_refl _
  | false :: g, v => Nat.le_trans (Nat.le_add_right v v) (horner_ge g (v + v))
  | true :: g, v => Nat.le_trans (Nat.le_trans (Nat.le_add_right v v) (Nat.le_succ _)) (horner_ge g (v + v + 1))

theorem valB_lt : forall g : List Bool, valB g + 1 <= pow2 g.length
  | [] => Nat.le_refl 1
  | b :: g => by
    have ih := valB_lt g
    show bv b + 2 * valB g + 1 <= pow2 g.length + pow2 g.length
    have hb : bv b <= 1 := by cases b <;> exact Nat.le_of_ble_eq_true rfl
    refine Nat.le_trans ?_ (Nat.add_le_add ih ih)
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hb _) 1) (Nat.le_of_eq ?_)
    lib_nat

def DD0 : List (Nat × Bool) := [(15, false), (15, false)]
def DD1 : List (Nat × Bool) := [(15, true), (15, true)]

theorem ar_hn (v H G N' e : Nat) (hv : v <= H) (he : e <= 1) (hN : N' <= G * (7 * H + 6) + 1) :
    1 + (3 * v + 1) + (v * (2 + 2) + 1) + e + 1 + N' <= (G + 1) * (7 * H + 6) + 1 := by
  have a : 1 + (3 * v + 1) + (v * (2 + 2) + 1) + e + 1 <= 7 * H + 6 := by
    have b : 1 + (3 * v + 1) + (v * (2 + 2) + 1) + e + 1 <= 7 * v + 5 := by
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left he _) 1) (Nat.le_of_eq ?_)
      lib_nat
    exact Nat.le_trans b (Nat.add_le_add (Nat.mul_le_mul_left 7 hv) (Nat.le_succ 5))
  refine Nat.le_trans (Nat.add_le_add a hN) (Nat.le_of_eq ?_)
  generalize 7 * H + 6 = K
  lib_nat

/-- One round: double V through T. -/
theorem dbl_round (prog : List Ins) (q : Nat) (h1 : Sub prog q ((move 15 17).map (shift q)))
    (h2 : Sub prog (q + 5) ((loopP 17 DD0 DD1).map (shift (q + 5)))) (v : Nat) (x : Nat -> List Bool)
    (h15 : x 15 = tr v) (h17 : x 17 = []) :
    Exists fun y => Runs prog ((3 * v + 1) + (v * (2 + 2) + 1)) q x (q + 12) y /\ y 15 = tr (v + v) /\ y 17 = [] /\
      (forall i, Nat.beq i 15 = false -> Nat.beq i 17 = false -> y i = x i) := by
  have ⟨y1, hy1⟩ := mvR prog q 15 17 (sub_frag _ _ _ h1) rfl (tr v) x h15 h17
  have e17 : y1 17 = tr v := hy1.2.1.trans (Found.Owf137.revApp_tr v)
  have lp := loop_run prog (q + 5) 17 DD0 DD1 (lpAt_of prog _ 17 DD0 DD1 h2)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr v) y1 e17
  have r := runs_seq prog _ _ _ _ _ x y1 _ hy1.1 lp
  rw [Found.Owf147.tr_len, cost_tr] at r
  refine Exists.intro _ (And.intro r (And.intro ?_ (And.intro ?_ ?_)))
  · have a := dd_val 17 15 rfl v y1
    rw [hy1.2.2.1] at a
    exact a.trans (tr_app (v + v) 0)
  · exact loopF_r 17 DD0 DD1 (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr v) y1 e17
  · intro i i15 i17
    rw [loopF_other 17 DD0 DD1 i i17 (And.intro i15 (And.intro i15 True.intro)) (And.intro i15 (And.intro i15 True.intro)) _ y1]
    exact hy1.2.2.2 i i15 i17

theorem hn_run (prog : List Ins) (p E : Nat)
    (h0 : nthI prog p = some (.pop 14 E (p + 1) (p + 14)))
    (h1 : Sub prog (p + 1) ((move 15 17).map (shift (p + 1))))
    (h2 : Sub prog (p + 1 + 5) ((loopP 17 DD0 DD1).map (shift (p + 1 + 5))))
    (h3 : nthI prog (p + 1 + 12) = some (.jmp p))
    (h4 : Sub prog (p + 14) ((move 15 17).map (shift (p + 14))))
    (h5 : Sub prog (p + 14 + 5) ((loopP 17 DD0 DD1).map (shift (p + 14 + 5))))
    (h6 : nthI prog (p + 14 + 12) = some (.push 15 true))
    (h7 : nthI prog (p + 14 + 12 + 1) = some (.jmp p)) :
    forall (g : List Bool) (v : Nat) (x : Nat -> List Bool), x 14 = g -> x 15 = tr v -> x 17 = [] ->
      Exists fun N => Exists fun y => N <= g.length * (7 * horner g v + 6) + 1 /\ Runs prog N p x E y /\
        y 15 = tr (horner g v) /\ y 14 = [] /\ y 17 = [] /\
        (forall i, Nat.beq i 14 = false -> Nat.beq i 15 = false -> Nat.beq i 17 = false -> y i = x i)
  | [], v, x, h14, h15, h17 =>
    Exists.intro 1 (Exists.intro x (And.intro (Nat.le_add_left 1 _) (And.intro (run1_pop_nil prog p 14 E _ _ h0 x h14)
      (And.intro h15 (And.intro h14 (And.intro h17 (fun _ _ _ _ => rfl)))))))
  | false :: g, v, x, h14, h15, h17 => by
    have s0 := run1_pop_cons prog p 14 E (p + 1) (p + 14) h0 x false g h14
    let x1 := upd x 14 g
    have ⟨y1, hy1⟩ := dbl_round prog (p + 1) h1 h2 v x1 ((upd_other x 14 15 _ rfl).trans h15)
      ((upd_other x 14 17 _ rfl).trans h17)
    have s3 := run1_jmp prog (p + 1 + 12) p h3 y1
    have ⟨N', y, hy⟩ := hn_run prog p E h0 h1 h2 h3 h4 h5 h6 h7 g (v + v) y1
      ((hy1.2.2.2 14 rfl rfl).trans (upd_same x 14 g)) hy1.2.1 hy1.2.2.1
    have r := runs_seq prog _ _ _ _ _ x y1 y (runs_seq prog _ _ _ _ _ x y1 y1 (runs_seq prog _ _ _ _ _ x x1 y1 s0 hy1.1) s3) hy.2.1
    refine Exists.intro _ (Exists.intro y (And.intro ?_ (And.intro r (And.intro hy.2.2.1 (And.intro hy.2.2.2.1
      (And.intro hy.2.2.2.2.1 ?_))))))
    · have a := ar_hn v (horner g (v + v)) g.length N' 0 (Nat.le_trans (Nat.le_add_right v v) (horner_ge g (v + v)))
        (Nat.zero_le 1) hy.1
      exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) a
    · intro i i14 i15 i17
      rw [hy.2.2.2.2.2 i i14 i15 i17, hy1.2.2.2 i i15 i17]
      exact upd_other x 14 i _ i14
  | true :: g, v, x, h14, h15, h17 => by
    have s0 := run1_pop_cons prog p 14 E (p + 1) (p + 14) h0 x true g h14
    let x1 := upd x 14 g
    have ⟨y1, hy1⟩ := dbl_round prog (p + 14) h4 h5 v x1 ((upd_other x 14 15 _ rfl).trans h15)
      ((upd_other x 14 17 _ rfl).trans h17)
    have s6 := run1_push prog (p + 14 + 12) 15 true h6 y1
    let y2 := upd y1 15 (true :: y1 15)
    have s7 := run1_jmp prog (p + 14 + 12 + 1) p h7 y2
    have y2_15 : y2 15 = tr (v + v + 1) := by
      show upd y1 15 (true :: y1 15) 15 = true :: tr (v + v)
      rw [upd_same, hy1.2.1]
    have ⟨N', y, hy⟩ := hn_run prog p E h0 h1 h2 h3 h4 h5 h6 h7 g (v + v + 1) y2
      ((upd_other y1 15 14 _ rfl).trans ((hy1.2.2.2 14 rfl rfl).trans (upd_same x 14 g))) y2_15
      ((upd_other y1 15 17 _ rfl).trans hy1.2.2.1)
    have r := runs_seq prog _ _ _ _ _ x y2 y (runs_seq prog _ _ _ _ _ x y2 y2 (runs_seq prog _ _ _ _ _ x y1 y2
      (runs_seq prog _ _ _ _ _ x x1 y1 s0 hy1.1) s6) s7) hy.2.1
    refine Exists.intro _ (Exists.intro y (And.intro ?_ (And.intro r (And.intro hy.2.2.1 (And.intro hy.2.2.2.1
      (And.intro hy.2.2.2.2.1 ?_))))))
    · have a := ar_hn v (horner g (v + v + 1)) g.length N' 1
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right v v) (Nat.le_succ _)) (horner_ge g (v + v + 1)))
        (Nat.le_refl 1) hy.1
      exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) a
    · intro i i14 i15 i17
      exact (hy.2.2.2.2.2 i i14 i15 i17).trans ((upd_other y1 15 i _ i15).trans
        ((hy1.2.2.2 i i15 i17).trans (upd_other x 14 i _ i14)))

theorem cl_succ (v c : Nat) : cl (v + 1) (c + 1) = cl v c + 1 := by
  unfold cl
  have e : Nat.ble (v + 1) (c + 1) = Nat.ble v c := rfl
  rw [e]
  cases Nat.ble v c with
  | true => rfl
  | false => rfl

theorem mn_run (prog : List Ins) (p E : Nat)
    (m0 : nthI prog p = some (.pop 15 E (p + 1) (p + 1)))
    (m1 : nthI prog (p + 1) = some (.pop 18 E (p + 2) (p + 2)))
    (m2 : nthI prog (p + 2) = some (.push 19 true))
    (m3 : nthI prog (p + 3) = some (.jmp p)) :
    forall (v c q : Nat) (x : Nat -> List Bool), x 15 = tr v -> x 18 = tr c -> x 19 = tr q ->
      Exists fun N => Exists fun y => N <= 4 * c + 2 /\ Runs prog N p x E y /\ y 19 = tr (cl v c + q) /\
        (forall i, Nat.beq i 15 = false -> Nat.beq i 18 = false -> Nat.beq i 19 = false -> y i = x i)
  | 0, c, q, x, h15, _, h19 => by
    refine Exists.intro 1 (Exists.intro x (And.intro (Nat.le_add_left 1 _) (And.intro
      (run1_pop_nil prog p 15 E _ _ m0 x h15) (And.intro ?_ (fun _ _ _ _ => rfl)))))
    rw [cl_eq 0 c (Nat.zero_le c), Nat.zero_add q]
    exact h19
  | v + 1, 0, q, x, h15, h18, h19 => by
    have s0 := run1_pop_cons prog p 15 E (p + 1) (p + 1) m0 x true (tr v) h15
    have s1 := run1_pop_nil prog (p + 1) 18 E (p + 2) (p + 2) m1 (upd x 15 (tr v)) ((upd_other x 15 18 _ rfl).trans h18)
    refine Exists.intro 2 (Exists.intro (upd x 15 (tr v)) (And.intro (Nat.le_add_left 2 _) (And.intro
      (runs_seq prog _ _ _ _ _ x _ _ s0 s1) (And.intro ?_ ?_))))
    · rw [Nat.le_antisymm (cl_le (v + 1) 0) (Nat.zero_le _), Nat.zero_add q]
      exact (upd_other x 15 19 _ rfl).trans h19
    · intro i i15 _ _
      exact upd_other x 15 i _ i15
  | v + 1, c + 1, q, x, h15, h18, h19 => by
    have s0 := run1_pop_cons prog p 15 E (p + 1) (p + 1) m0 x true (tr v) h15
    let x1 := upd x 15 (tr v)
    have s1 := run1_pop_cons prog (p + 1) 18 E (p + 2) (p + 2) m1 x1 true (tr c) ((upd_other x 15 18 _ rfl).trans h18)
    let x2 := upd x1 18 (tr c)
    have s2 := run1_push prog (p + 2) 19 true m2 x2
    let x3 := upd x2 19 (true :: x2 19)
    have s3 := run1_jmp prog (p + 3) p m3 x3
    have g19 : x3 19 = tr (q + 1) := by
      show upd x2 19 (true :: x2 19) 19 = true :: tr q
      rw [upd_same]
      exact congrArg (true :: ·) ((upd_other x1 18 19 _ rfl).trans ((upd_other x 15 19 _ rfl).trans h19))
    have ⟨N', y, hy⟩ := mn_run prog p E m0 m1 m2 m3 v c (q + 1) x3
      ((upd_other x2 19 15 _ rfl).trans ((upd_other x1 18 15 _ rfl).trans (upd_same x 15 _)))
      ((upd_other x2 19 18 _ rfl).trans (upd_same x1 18 _)) g19
    have r := runs_seq prog _ _ _ _ _ x x3 y (runs_seq prog _ _ _ _ _ x x3 x3 (runs_seq prog _ _ _ _ _ x x2 x3
      (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s2) s3) hy.2.1
    refine Exists.intro _ (Exists.intro y (And.intro ?_ (And.intro r (And.intro ?_ ?_))))
    · refine Nat.le_trans (Nat.add_le_add_left hy.1 _) (Nat.le_of_eq ?_)
      lib_nat
    · rw [hy.2.2.1, cl_succ]
      exact congrArg tr (by lib_nat)
    · intro i i15 i18 i19
      rw [hy.2.2.2 i i15 i18 i19]
      exact (upd_other x2 19 i _ i19).trans ((upd_other x1 18 i _ i18).trans (upd_other x 15 i _ i15))

end Found.Owf196

#print axioms Found.Owf196.hr_rev
#print axioms Found.Owf196.horner_val
#print axioms Found.Owf196.horner_ge
#print axioms Found.Owf196.valB_lt
#print axioms Found.Owf196.ar_hn
#print axioms Found.Owf196.dbl_round
#print axioms Found.Owf196.hn_run
#print axioms Found.Owf196.cl_succ
#print axioms Found.Owf196.mn_run
