/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 126. found/Owf126 -- clocked simulation of a register machine (T332L, the clock
  tool for the bounded laws).

  A program I is instrumented at offset o with a unary counter register C (not used by I):
  instruction i of I sits at o + 2i as "pop C (to the loop when empty) next", followed at
  o + 2i + 1 by i with every jump target l sent to o + 2l (or to the loop when l > |I|).
  At o + 2|I| a jump goes to the end o + 2|I| + 2; at o + 2|I| + 1 a jump to itself (the loop).
  Proved (CkAt: the layout inside a larger program):
    * sim1: one step of I is two steps of the instrumented code, using one tick;
    * fwd: if I reaches its end in n steps and C holds at least n ticks, the instrumented
      code reaches o + 2|I| + 2 within 2n + 1 steps, registers other than C as in I;
    * bwd: if the instrumented code with m ticks ever reaches o + 2|I| + 2, then I reaches
      its end within m steps, with the same registers other than C.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf125

namespace Found.Owf126

open Found.Pnp20 (Ins Cfg upd selR nthI step exec popTo run run_eqv run_add upd_same upd_other)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons bsel nsym)

def onesC : Nat -> List Bool
  | 0 => []
  | n + 1 => true :: onesC n

def selN : Bool -> Nat -> Nat -> Nat
  | true, a, _ => a
  | false, _, b => b

/-- Target map: o + 2l inside, the loop outside. -/
def tg (o L l : Nat) : Nat := selN (Nat.ble l L) (o + (l + l)) (o + (L + L) + 1)

def ckI (o L : Nat) : Ins -> Ins
  | .push r b => .push r b
  | .pop r e z w => .pop r (tg o L e) (tg o L z) (tg o L w)
  | .jmp l => .jmp (tg o L l)

def regOk (C : Nat) : Ins -> Prop
  | .push r _ => Nat.beq r C = false
  | .pop r _ _ _ => Nat.beq r C = false
  | .jmp _ => True

structure CkAt (prog : List Ins) (o C : Nat) (I : List Ins) : Prop where
  ins : forall i ins, nthI I i = some ins ->
    nthI prog (o + (i + i)) = some (.pop C (o + (I.length + I.length) + 1) (o + (i + i) + 1) (o + (i + i) + 1)) /\
    nthI prog (o + (i + i) + 1) = some (ckI o I.length ins)
  fin : nthI prog (o + (I.length + I.length)) = some (.jmp (o + (I.length + I.length) + 2))
  lp : nthI prog (o + (I.length + I.length) + 1) = some (.jmp (o + (I.length + I.length) + 1))
  en : nthI prog (o + (I.length + I.length) + 2) = none
  noC : forall i ins, nthI I i = some ins -> regOk C ins

def Agree (C : Nat) (x y : Nat -> List Bool) : Prop := forall i, Nat.beq i C = false -> y i = x i

/-! ## Small facts -/

theorem ble_of_le : forall a b : Nat, a <= b -> Nat.ble a b = true
  | 0, _, _ => rfl
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => ble_of_le a b (Nat.le_of_succ_le_succ h)

theorem ble_false_of_lt : forall a b : Nat, b < a -> Nat.ble a b = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => ble_false_of_lt a b (Nat.lt_of_succ_lt_succ h)

theorem tg_le (o L l : Nat) (h : l <= L) : tg o L l = o + (l + l) := by
  show selN (Nat.ble l L) _ _ = _
  rw [ble_of_le l L h]; rfl

theorem tg_gt (o L l : Nat) (h : L < l) : tg o L l = o + (L + L) + 1 := by
  show selN (Nat.ble l L) _ _ = _
  rw [ble_false_of_lt l L h]; rfl

theorem nth_some : forall (I : List Ins) (pc : Nat), pc < I.length -> Exists fun ins => nthI I pc = some ins
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | i :: _, 0, _ => Exists.intro i rfl
  | _ :: I, pc + 1, h => nth_some I pc (Nat.lt_of_succ_lt_succ h)

theorem nth_none : forall (I : List Ins) (pc : Nat), I.length <= pc -> nthI I pc = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: I, pc + 1, h => nth_none I pc (Nat.le_of_succ_le_succ h)

theorem agree_upd (C : Nat) (x y : Nat -> List Bool) (h : Agree C x y) (r : Nat)
    (v : List Bool) : Agree C (upd x r v) (upd y r v) := by
  intro i hi
  show selR (Nat.beq i r) v (y i) = selR (Nat.beq i r) v (x i)
  rw [h i hi]

theorem agree_updC (C : Nat) (x y : Nat -> List Bool) (h : Agree C x y) (v : List Bool) :
    Agree C x (upd y C v) := by
  intro i hi
  rw [upd_other y C i v hi]
  exact h i hi

theorem pos_lt (o L pc : Nat) (h : pc <= L) : o + (pc + pc) < o + (L + L) + 2 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add h h) o) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))

theorem pos1_lt (o L pc : Nat) (h : pc < L) : o + (pc + pc) + 1 < o + (L + L) + 2 := by
  have a : pc + pc + 1 < L + L := by
    have b := Nat.add_le_add h h
    have e : pc + 1 + (pc + 1) = pc + pc + 1 + 1 := by lib_nat
    rw [e] at b
    exact b
  have e2 : o + (pc + pc) + 1 = o + (pc + pc + 1) := rfl
  rw [e2]
  exact Nat.lt_trans (Nat.add_lt_add_left a o) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))

/-! ## One step -/

theorem sim1 (prog : List Ins) (o C : Nat) (I : List Ins) (hc : CkAt prog o C I) (pc : Nat) (ins : Ins)
    (h : nthI I pc = some ins) (hlt : pc < I.length) (x y : Nat -> List Bool) (ha : Agree C x y) (k : List Bool)
    (hy : y C = true :: k) :
    Exists fun y1 => Runs prog 2 (o + (pc + pc)) y (tg o I.length (step I (Cfg.mk pc x)).pc) y1 /\
      Agree C (step I (Cfg.mk pc x)).regs y1 /\ y1 C = k := by
  have a := hc.ins pc ins h
  have hok := hc.noC pc ins h
  have s1 := run1_pop_cons prog (o + (pc + pc)) C _ _ _ a.1 y true k hy
  have ha0 : Agree C x (upd y C k) := agree_updC C x y ha k
  have hC0 : upd y C k C = k := upd_same y C k
  have hs : step I (Cfg.mk pc x) = exec (Cfg.mk pc x) (some ins) := by
    show exec (Cfg.mk pc x) (nthI I pc) = _
    rw [h]
  rw [hs]
  cases ins with
  | push r b =>
    have hr : Nat.beq r C = false := hok
    have s2 := run1_push prog (o + (pc + pc) + 1) r b a.2 (upd y C k)
    refine Exists.intro (upd (upd y C k) r (b :: upd y C k r)) (And.intro ?_ (And.intro ?_ ?_))
    · have e : tg o I.length (pc + 1) = o + (pc + pc) + 1 + 1 := by
        rw [tg_le o I.length (pc + 1) hlt]
        lib_nat
      show Runs prog (1 + 1) (o + (pc + pc)) y (tg o I.length (pc + 1)) _
      rw [e]
      exact runs_seq prog 1 1 _ _ _ y _ _ s1 s2
    · show Agree C (upd x r (b :: x r)) (upd (upd y C k) r (b :: upd y C k r))
      rw [ha0 r hr]
      exact agree_upd C x _ ha0 r _
    · show upd (upd y C k) r (b :: upd y C k r) C = k
      rw [upd_other _ r C _ (nsym r C hr)]
      exact hC0
  | pop r e z w =>
    have hr : Nat.beq r C = false := hok
    show Exists fun y1 => Runs prog 2 (o + (pc + pc)) y (tg o I.length (popTo (Cfg.mk pc x) r e z w (x r)).pc) y1 /\
      Agree C (popTo (Cfg.mk pc x) r e z w (x r)).regs y1 /\ y1 C = k
    have exr : upd y C k r = x r := ha0 r hr
    cases hx : x r with
    | nil =>
      have s2 := run1_pop_nil prog (o + (pc + pc) + 1) r _ _ _ a.2 (upd y C k) (exr.trans hx)
      exact Exists.intro _ (And.intro (runs_seq prog 1 1 _ _ _ y _ _ s1 s2) (And.intro ha0 hC0))
    | cons b t =>
      have s2 := run1_pop_cons prog (o + (pc + pc) + 1) r _ _ _ a.2 (upd y C k) b t (exr.trans hx)
      have ag : Agree C (upd x r t) (upd (upd y C k) r t) := agree_upd C x _ ha0 r t
      have hc2 : upd (upd y C k) r t C = k := by rw [upd_other _ r C _ (nsym r C hr)]; exact hC0
      cases b with
      | false => exact Exists.intro _ (And.intro (runs_seq prog 1 1 _ _ _ y _ _ s1 s2) (And.intro ag hc2))
      | true => exact Exists.intro _ (And.intro (runs_seq prog 1 1 _ _ _ y _ _ s1 s2) (And.intro ag hc2))
  | jmp l =>
    have s2 := run1_jmp prog (o + (pc + pc) + 1) _ a.2 (upd y C k)
    exact Exists.intro _ (And.intro (runs_seq prog 1 1 _ _ _ y _ _ s1 s2) (And.intro ha0 hC0))

/-! ## Forward: I ends in n steps -/

theorem stuck (I : List Ins) (c : Cfg) (h : I.length < c.pc) (n : Nat) : (run I n c).pc = c.pc := by
  rw [Found.Pnp72.run_halt I c (nth_none I c.pc (Nat.le_of_lt h)) n]

theorem fwd (prog : List Ins) (o C : Nat) (I : List Ins) (hc : CkAt prog o C I) :
    forall n pc x y m, pc <= I.length -> Agree C x y -> y C = onesC (n + m) ->
      (run I n (Cfg.mk pc x)).pc = I.length ->
      Exists fun N => Exists fun y' => N <= n + n + 1 /\
        Runs prog N (o + (pc + pc)) y (o + (I.length + I.length) + 2) y' /\
        Agree C (run I n (Cfg.mk pc x)).regs y' := by
  intro n
  induction n with
  | zero =>
    intro pc x y m _ ha _ hr
    have e : pc = I.length := hr
    subst e
    exact Exists.intro 1 (Exists.intro y (And.intro (Nat.le_refl 1) (And.intro (run1_jmp prog _ _ hc.fin y) ha)))
  | succ n ih =>
    intro pc x y m hpc ha hy hr
    cases Nat.lt_or_ge pc I.length with
    | inr hge =>
      have e : pc = I.length := Nat.le_antisymm hpc hge
      subst e
      have st := Found.Pnp72.run_halt I (Cfg.mk I.length x) (Found.Pnp85.nthI_len I) (n + 1)
      rw [st]
      exact Exists.intro 1 (Exists.intro y (And.intro (Nat.succ_le_succ (Nat.zero_le _))
        (And.intro (run1_jmp prog _ _ hc.fin y) ha)))
    | inl hlt =>
      cases nth_some I pc hlt with
      | intro ins h =>
        have hy' : y C = true :: onesC (n + m) := by rw [hy, Found.Owf124.succ_add']; rfl
        cases sim1 prog o C I hc pc ins h hlt x y ha _ hy' with
        | intro y1 hy1 =>
          cases Nat.lt_or_ge I.length (step I (Cfg.mk pc x)).pc with
          | inl hgt =>
            exfalso
            have a := stuck I (step I (Cfg.mk pc x)) hgt n
            have hr' : (run I n (step I (Cfg.mk pc x))).pc = I.length := hr
            rw [a] at hr'
            rw [hr'] at hgt
            exact Nat.lt_irrefl _ hgt
          | inr hle =>
            have r1 := hy1.1
            rw [tg_le o I.length _ hle] at r1
            cases ih (step I (Cfg.mk pc x)).pc (step I (Cfg.mk pc x)).regs y1 m hle hy1.2.1 hy1.2.2 hr with
            | intro N hN =>
              cases hN with
              | intro y' hy' =>
                refine Exists.intro (2 + N) (Exists.intro y' (And.intro ?_ (And.intro ?_ hy'.2.2)))
                · have e : n + 1 + (n + 1) + 1 = 2 + (n + n + 1) := by lib_nat
                  rw [e]
                  exact Nat.add_le_add_left hy'.1 2
                · exact runs_seq prog 2 N _ _ _ y y1 y' r1 hy'.2.1

/-! ## Backward: the instrumented code ends -/

theorem loop_stay (prog : List Ins) (o C : Nat) (I : List Ins) (hc : CkAt prog o C I) (y : Nat -> List Bool) :
    forall N, (run prog N (Cfg.mk (o + (I.length + I.length) + 1) y)).pc = o + (I.length + I.length) + 1 := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
    have st : step prog (Cfg.mk (o + (I.length + I.length) + 1) y) = Cfg.mk (o + (I.length + I.length) + 1) y := by
      show exec _ (nthI prog _) = _
      rw [hc.lp]
      rfl
    show (run prog N (step prog _)).pc = _
    rw [st]
    exact ih

theorem loop_ne (o L : Nat) : (o + (L + L) + 1 = o + (L + L) + 2) -> False :=
  fun e => Nat.ne_of_lt (Nat.lt_succ_self _) e

theorem fin_case (prog : List Ins) (o C : Nat) (I : List Ins) (hc : CkAt prog o C I) (x y : Nat -> List Bool)
    (ha : Agree C x y) (N : Nat)
    (hN : (run prog N (Cfg.mk (o + (I.length + I.length)) y)).pc = o + (I.length + I.length) + 2) :
    Exists fun n => n <= 0 /\ (run I n (Cfg.mk I.length x)).pc = I.length /\
      Agree C (run I n (Cfg.mk I.length x)).regs (run prog N (Cfg.mk (o + (I.length + I.length)) y)).regs := by
  cases N with
  | zero => exact absurd hN (Nat.ne_of_lt (pos_lt o I.length I.length (Nat.le_refl _)))
  | succ N =>
    have st : step prog (Cfg.mk (o + (I.length + I.length)) y) = Cfg.mk (o + (I.length + I.length) + 2) y := by
      show exec _ (nthI prog _) = _
      rw [hc.fin]
      rfl
    have e : run prog (N + 1) (Cfg.mk (o + (I.length + I.length)) y) = Cfg.mk (o + (I.length + I.length) + 2) y := by
      show run prog N (step prog _) = _
      rw [st]
      exact Found.Pnp72.run_halt prog _ hc.en N
    rw [e]
    exact Exists.intro 0 (And.intro (Nat.le_refl 0) (And.intro rfl ha))

theorem bwd (prog : List Ins) (o C : Nat) (I : List Ins) (hc : CkAt prog o C I) :
    forall m N pc x y, pc <= I.length -> Agree C x y -> y C = onesC m ->
      (run prog N (Cfg.mk (o + (pc + pc)) y)).pc = o + (I.length + I.length) + 2 ->
      Exists fun n => n <= m /\ (run I n (Cfg.mk pc x)).pc = I.length /\
        Agree C (run I n (Cfg.mk pc x)).regs (run prog N (Cfg.mk (o + (pc + pc)) y)).regs := by
  intro m
  induction m with
  | zero =>
    intro N pc x y hpc ha hy hN
    cases Nat.lt_or_ge pc I.length with
    | inr hge =>
      have e : pc = I.length := Nat.le_antisymm hpc hge
      subst e
      exact fin_case prog o C I hc x y ha N hN
    | inl hlt =>
      exfalso
      cases nth_some I pc hlt with
      | intro ins h =>
        cases N with
        | zero => exact Nat.ne_of_lt (pos_lt o I.length pc hpc) hN
        | succ N =>
          have st : step prog (Cfg.mk (o + (pc + pc)) y) = Cfg.mk (o + (I.length + I.length) + 1) y := by
            show exec _ (nthI prog _) = _
            rw [(hc.ins pc ins h).1]
            show popTo _ C _ _ _ (y C) = _
            rw [hy]
            rfl
          have hN' : (run prog N (step prog (Cfg.mk (o + (pc + pc)) y))).pc = _ := hN
          rw [st, loop_stay prog o C I hc y N] at hN'
          exact loop_ne o I.length hN'
  | succ m ih =>
    intro N pc x y hpc ha hy hN
    cases Nat.lt_or_ge pc I.length with
    | inr hge =>
      have e : pc = I.length := Nat.le_antisymm hpc hge
      subst e
      cases fin_case prog o C I hc x y ha N hN with
      | intro n hn => exact Exists.intro n (And.intro (Nat.le_trans hn.1 (Nat.zero_le _)) hn.2)
    | inl hlt =>
      cases nth_some I pc hlt with
      | intro ins h =>
        cases sim1 prog o C I hc pc ins h hlt x y ha (onesC m) hy with
        | intro y1 hy1 =>
          cases N with
          | zero => exact absurd hN (Nat.ne_of_lt (pos_lt o I.length pc hpc))
          | succ N =>
            cases N with
            | zero =>
              exfalso
              have st : step prog (Cfg.mk (o + (pc + pc)) y) = Cfg.mk (o + (pc + pc) + 1) (upd y C (onesC m)) := by
                show exec _ (nthI prog _) = _
                rw [(hc.ins pc ins h).1]
                show popTo _ C _ _ _ (y C) = _
                rw [hy]
                rfl
              have hN' : (step prog (Cfg.mk (o + (pc + pc)) y)).pc = _ := hN
              rw [st] at hN'
              exact Nat.ne_of_lt (pos1_lt o I.length pc hlt) hN'
            | succ N =>
              have eq2 := hy1.1
              have ev : Found.Pnp20.Eqv (run prog 2 (Cfg.mk (o + (pc + pc)) y))
                  (Cfg.mk (tg o I.length (step I (Cfg.mk pc x)).pc) y1) := And.intro eq2.1 eq2.2
              have ev2 := run_eqv prog N _ _ ev
              have eR : run prog (N + 1 + 1) (Cfg.mk (o + (pc + pc)) y) =
                  run prog N (run prog 2 (Cfg.mk (o + (pc + pc)) y)) := rfl
              rw [eR] at hN
              rw [eR]
              cases Nat.lt_or_ge I.length (step I (Cfg.mk pc x)).pc with
              | inl hgt =>
                exfalso
                rw [ev2.1, tg_gt o I.length _ hgt, loop_stay prog o C I hc y1 N] at hN
                exact loop_ne o I.length hN
              | inr hle =>
                rw [ev2.1, tg_le o I.length _ hle] at hN
                cases ih N (step I (Cfg.mk pc x)).pc (step I (Cfg.mk pc x)).regs y1 hle hy1.2.1 hy1.2.2 hN with
                | intro n hn =>
                  refine Exists.intro (n + 1) (And.intro (Nat.succ_le_succ hn.1) (And.intro hn.2.1 ?_))
                  intro i hi
                  refine (ev2.2 i).trans ?_
                  rw [tg_le o I.length _ hle]
                  exact hn.2.2 i hi

end Found.Owf126

#print axioms Found.Owf126.ble_of_le
#print axioms Found.Owf126.ble_false_of_lt
#print axioms Found.Owf126.tg_le
#print axioms Found.Owf126.tg_gt
#print axioms Found.Owf126.nth_some
#print axioms Found.Owf126.nth_none
#print axioms Found.Owf126.agree_upd
#print axioms Found.Owf126.agree_updC
#print axioms Found.Owf126.pos_lt
#print axioms Found.Owf126.pos1_lt
#print axioms Found.Owf126.sim1
#print axioms Found.Owf126.stuck
#print axioms Found.Owf126.fwd
#print axioms Found.Owf126.loop_stay
#print axioms Found.Owf126.loop_ne
#print axioms Found.Owf126.fin_case
#print axioms Found.Owf126.bwd
