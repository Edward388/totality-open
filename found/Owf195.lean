/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 195. found/Owf195 -- unary helpers and a multiplication loop (T332L, computing FG, 11).

    * tr_app, revApp_trm, cost_tr: unary lists;
    * dd_val: the doubling loop loopF r [(s,0),(s,0)] [(s,1),(s,1)] on 1^c puts 1^(2c) on s;
    * mul_run: the loop "pop A; copy B onto T and M; move T back onto B; repeat" (A = 2, B = 3,
      T = 4, M = 11) placed at p turns M = 1^m, A = 1^a, B = 1^b into M = 1^(a b + m) within
      a (7 b + 4) + 1 steps, keeping B.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf194

namespace Found.Owf195

open Found.Pnp20 (Ins nthI upd revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons)
open Found.Owf129 (Sub sub_frag)
open Found.Owf133 (pushL loopF costL loop_run dup_val loopF_r loopF_other)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf148 (mvR)

theorem tr_app : forall (a b : Nat), tr a ++ tr b = tr (a + b)
  | 0, b => congrArg tr (Nat.zero_add b).symm
  | a + 1, b => by
    show true :: (tr a ++ tr b) = tr (a + 1 + b)
    rw [tr_app a b]
    exact congrArg tr (show a + b + 1 = a + 1 + b by lib_nat)

theorem revApp_trm : forall (c : Nat) (m : List Bool), revApp (tr c) m = tr c ++ m
  | 0, _ => rfl
  | c + 1, m => by
    show revApp (tr c) (true :: m) = true :: (tr c ++ m)
    rw [revApp_trm c, Found.Owf147.tr_snoc]

theorem cost_tr (a0 a1 : List (Nat × Bool)) : forall c : Nat, costL a0 a1 (tr c) = c * (a1.length + 2) + 1
  | 0 => (congrArg (· + 1) (Found.Pnp97.zero_mul' _)).symm
  | c + 1 => by
    show (1 + a1.length + 1) + costL a0 a1 (tr c) = _
    rw [cost_tr a0 a1 c]
    generalize a1.length = L
    lib_nat

theorem dd_val (r s : Nat) (hsr : Nat.beq s r = false) :
    forall (c : Nat) (x : Nat -> List Bool), loopF r [(s, false), (s, false)] [(s, true), (s, true)] (tr c) x s = tr (c + c) ++ x s
  | 0, _ => rfl
  | c + 1, x => by
    show loopF r [(s, false), (s, false)] [(s, true), (s, true)] (tr c) (pushL [(s, true), (s, true)] (upd x r (tr c))) s = _
    rw [dd_val r s hsr c]
    show tr (c + c) ++ upd (upd (upd x r (tr c)) s (true :: upd x r (tr c) s)) s
      (true :: upd (upd x r (tr c)) s (true :: upd x r (tr c) s) s) s = _
    rw [upd_same, upd_same, upd_other x r s _ hsr, Found.Owf147.tr_snoc, Found.Owf147.tr_snoc]
    show true :: true :: (tr (c + c) ++ x s) = tr (c + 1 + (c + 1)) ++ x s
    rw [show c + 1 + (c + 1) = c + c + 1 + 1 by lib_nat]
    rfl

def MA0 : List (Nat × Bool) := [(4, false), (11, false)]
def MA1 : List (Nat × Bool) := [(4, true), (11, true)]

theorem mul_run (prog : List Ins) (p E b : Nat)
    (h0 : nthI prog p = some (.pop 2 E (p + 1) (p + 1)))
    (h1 : Sub prog (p + 1) ((loopP 3 MA0 MA1).map (shift (p + 1))))
    (h2 : Sub prog (p + 8) ((move 4 3).map (shift (p + 8))))
    (h3 : nthI prog (p + 13) = some (.jmp p)) :
    forall (a m : Nat) (x : Nat -> List Bool), x 2 = tr a -> x 3 = tr b -> x 4 = [] -> x 11 = tr m ->
      Exists fun N => Exists fun y => N <= a * (7 * b + 4) + 1 /\ Runs prog N p x E y /\ y 11 = tr (a * b + m) /\
        y 3 = tr b /\ y 4 = [] /\
        (forall i, Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false -> Nat.beq i 11 = false -> y i = x i)
  | 0, m, x, hA, hB, hT, hM => by
    have s0 := run1_pop_nil prog p 2 E (p + 1) (p + 1) h0 x hA
    refine Exists.intro 1 (Exists.intro x (And.intro ?_ (And.intro s0 (And.intro ?_ (And.intro hB (And.intro hT
      (fun _ _ _ _ _ => rfl)))))))
    · exact Nat.le_add_left 1 _
    · rw [hM, Found.Pnp97.zero_mul' b, Nat.zero_add m]
  | a + 1, m, x, hA, hB, hT, hM => by
    have s0 := run1_pop_cons prog p 2 E (p + 1) (p + 1) h0 x true (tr a) hA
    let x1 := upd x 2 (tr a)
    have lp := loop_run prog (p + 1) 3 MA0 MA1 (lpAt_of prog _ 3 MA0 MA1 h1)
      (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr b) x1
      ((upd_other x 2 3 _ rfl).trans hB)
    let x2 := loopF 3 MA0 MA1 (tr b) x1
    have dv := dup_val 3 4 11 rfl rfl rfl (tr b) x1
    have x2_4 : x2 4 = tr b := dv.1.trans ((congrArg (revApp (tr b)) ((upd_other x 2 4 _ rfl).trans hT)).trans
      (Found.Owf137.revApp_tr b))
    have x2_11 : x2 11 = tr (b + m) := dv.2.trans ((congrArg (revApp (tr b)) ((upd_other x 2 11 _ rfl).trans hM)).trans
      ((revApp_trm b _).trans (tr_app b m)))
    have x2_3 : x2 3 = [] := loopF_r 3 MA0 MA1 (And.intro rfl (And.intro rfl True.intro))
      (And.intro rfl (And.intro rfl True.intro)) (tr b) x1 ((upd_other x 2 3 _ rfl).trans hB)
    have k2 : forall i, Nat.beq i 3 = false -> Nat.beq i 4 = false -> Nat.beq i 11 = false -> x2 i = x1 i :=
      fun i a c d => loopF_other 3 MA0 MA1 i a (And.intro c (And.intro d True.intro)) (And.intro c (And.intro d True.intro)) _ x1
    have ⟨y1, hy1⟩ := mvR prog (p + 8) 4 3 (sub_frag _ _ _ h2) rfl (tr b) x2 x2_4 x2_3
    have s3 := run1_jmp prog (p + 13) p h3 y1
    have y1_3 : y1 3 = tr b := hy1.2.1.trans (Found.Owf137.revApp_tr b)
    have k1 : forall i, Nat.beq i 3 = false -> Nat.beq i 4 = false -> Nat.beq i 11 = false -> Nat.beq i 2 = false ->
        y1 i = x i := fun i a c d e => (hy1.2.2.2 i c a).trans ((k2 i a c d).trans (upd_other x 2 i _ e))
    have ⟨N', y, hy⟩ := mul_run prog p E b h0 h1 h2 h3 a (b + m) y1
      ((hy1.2.2.2 2 rfl rfl).trans ((k2 2 rfl rfl rfl).trans (upd_same x 2 _))) y1_3 hy1.2.2.1
      ((hy1.2.2.2 11 rfl rfl).trans x2_11)
    have r := runs_seq prog _ _ _ _ _ x y1 y (runs_seq prog _ _ _ _ _ x y1 y1 (runs_seq prog _ _ _ _ _ x x2 y1
      (runs_seq prog _ _ _ _ _ x x1 x2 s0 lp) hy1.1) s3) hy.2.1
    refine Exists.intro _ (Exists.intro y (And.intro ?_ (And.intro r (And.intro ?_ (And.intro hy.2.2.2.1
      (And.intro hy.2.2.2.2.1 ?_))))))
    · rw [cost_tr]
      have a1 := Nat.add_le_add_left hy.1 (1 + (b * ((MA1).length + 2) + 1) + (3 * (tr b).length + 1) + 1)
      refine Nat.le_trans a1 (Nat.le_of_eq ?_)
      rw [Found.Owf147.tr_len]
      show 1 + (b * (2 + 2) + 1) + (3 * b + 1) + 1 + (a * (7 * b + 4) + 1) = (a + 1) * (7 * b + 4) + 1
      lib_nat
    · rw [hy.2.2.1]
      exact congrArg tr (by lib_nat)
    · intro i i2 i3 i4 i11
      rw [hy.2.2.2.2.2 i i2 i3 i4 i11]
      exact k1 i i3 i4 i11 i2

end Found.Owf195

#print axioms Found.Owf195.tr_app
#print axioms Found.Owf195.revApp_trm
#print axioms Found.Owf195.cost_tr
#print axioms Found.Owf195.dd_val
#print axioms Found.Owf195.mul_run
