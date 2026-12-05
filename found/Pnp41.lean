/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 41. found/Pnp41 -- step bounds of the boundary, layout and input loops (CL3b, 22).

  Proved:
    * a block bound for a concatenation is the pair of bounds (unBd_app);
    * the boundary loop from t = 0 over T + 1 rounds, with W in register 9, runs in at most
      (T + 1) (Bb + 2) + 1 steps, Bb = esum (bdOps 3 9 k) + |bdOps 3 9 k| KK (W + T) + 1;
    * the layout pin loop over r cells from cell a runs in at most r (Bc + 2) + 1 steps,
      Bc = esum (fcOps m) + |fcOps m| KK (a + r) + 1, and leaves a + r ones in register 14;
    * the branching input loop over the input l from cell s runs in at most
      |l| (Bp + 2) + 1 steps, Bp = 6 + 3 KK (s + |l|) + 1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp40

namespace Found.Pnp41

open Found.Pnp20
open Found.Pnp21
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr tr_len)
open Found.Pnp24 (Op cost)
open Found.Pnp26 (cntOf)
open Found.Pnp31 (bdOps uOps fb nbb)
open Found.Pnp32 (steps2 pOps fp nbp)
open Found.Pnp33 (fcOps uo fcF nbc)
open Found.Pnp38 (esum UnBd cost_le)
open Found.Pnp39 (KK steps_le_inv)

theorem unBd_app (cnt : Nat -> Nat) (M : Nat) :
    forall (A B : List Op), UnBd cnt M A -> UnBd cnt M B -> UnBd cnt M (A ++ B) := by
  intro A
  induction A with
  | nil => intro B _ hB; exact hB
  | cons op A ih =>
    intro B hA hB
    cases op with
    | emit w => exact ih B hA hB
    | un R => exact And.intro hA.1 (ih B hA.2 hB)

theorem le_of_add_le_l (a b c : Nat) (h : a + b <= c) : a <= c := Nat.le_trans (Nat.le_add_right a b) h
theorem le_of_add_le_r (a b c : Nat) (h : a + b <= c) : b <= c := Nat.le_trans (Nat.le_add_left b a) h

/-- From "a + (l + 1) <= C" (a counter entry) to "a <= C" and its successor form. -/
theorem shift_le (a L C : Nat) (h : a + (L + 1) <= C) : (a + 1) + L <= C :=
  Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm a 1 L)) h

/-! ## The boundary loop -/

theorem unBd_bd (cnt : Nat -> Nat) (M : Nat) (h3 : cnt 3 <= M) (h9 : cnt 9 <= M) :
    forall n, UnBd cnt M (bdOps 3 9 n) := by
  intro n
  induction n with
  | zero => exact True.intro
  | succ n ih => exact unBd_app cnt M _ _ ih (And.intro h3 (And.intro h9 True.intro))

def Bb (k W T : Nat) : Nat := esum (bdOps 3 9 k) + (bdOps 3 9 k).length * KK (W + T) + 1

def PB (W T : Nat) (y : Nat -> List Bool) : Prop := (y 3).length + (y 12).length <= T + 1 /\ y 9 = tr W

theorem bloop_steps_le (k W T : Nat) (x : Nat -> List Bool) (hx : PB W T x) (h12 : x 12 = tr (T + 1)) :
    steps 12 (nbb k) (fb k) (tr (T + 1)) x <= (T + 1) * (Bb k W T + 2) + 1 := by
  have L := steps_le_inv 12 (nbb k) (fb k) (PB W T) (Bb k W T)
    (fun y b l hy hy12 => by
      have e : (y 3).length + (l.length + 1) <= T + 1 := by
        have q := hy.1
        rw [hy12] at q
        exact q
      have h3 : (y 3).length <= W + T :=
        Nat.le_trans (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 l.length) _) e))
          (Nat.le_add_left T W)
      have h9 : cntOf (upd y 12 l) 9 <= W + T := by
        show (y 9).length <= W + T
        rw [hy.2, tr_len]; exact Nat.le_add_right W T
      exact Nat.add_le_add_right (cost_le (cntOf (upd y 12 l)) (W + T) _ (unBd_bd _ _ h3 h9 k)) 1)
    (fun y b l hy hy12 => by
      have e : (y 3).length + (l.length + 1) <= T + 1 := by
        have q := hy.1
        rw [hy12] at q
        exact q
      exact And.intro (shift_le _ _ _ e) hy.2)
    (fun y => Found.Pnp31.fb_keep k y 12 rfl rfl) (tr (T + 1)) x h12 hx
  rw [tr_len] at L
  exact L

/-! ## The layout pin loop -/

theorem unBd_fc (cnt : Nat -> Nat) (M : Nat) (h : cnt 14 <= M) : forall i, UnBd cnt M (fcOps i) := by
  intro i
  induction i with
  | zero => exact And.intro h True.intro
  | succ i ih => exact unBd_app cnt M _ _ ih (And.intro h True.intro)

def Bc (m a r : Nat) : Nat := esum (fcOps m) + (fcOps m).length * KK (a + r) + 1

def PC (a r : Nat) (y : Nat -> List Bool) : Prop := (y 14).length + (y 12).length <= a + r

theorem cloop_steps_le (m a r : Nat) (x : Nat -> List Bool) (hx : PC a r x) (h12 : x 12 = tr r) :
    steps 12 (nbc m) (fcF m) (tr r) x <= r * (Bc m a r + 2) + 1 := by
  have L := steps_le_inv 12 (nbc m) (fcF m) (PC a r) (Bc m a r)
    (fun y b l hy hy12 => by
      have e : (y 14).length + (l.length + 1) <= a + r := by
        have q := hy
        unfold PC at q
        rw [hy12] at q
        exact q
      have h14 : cntOf (upd y 12 l) 14 <= a + r := le_of_add_le_l _ _ _ e
      exact Nat.add_le_add_right (cost_le (cntOf (upd y 12 l)) (a + r) _ (unBd_fc _ _ h14 m)) 1)
    (fun y b l hy hy12 => by
      have e : (y 14).length + (l.length + 1) <= a + r := by
        have q := hy
        unfold PC at q
        rw [hy12] at q
        exact q
      exact shift_le _ _ _ e)
    (fun y => Found.Pnp33.fcF_keep m y 12 rfl rfl) (tr r) x h12 hx
  rw [tr_len] at L
  exact L

theorem cIter_14 (m : Nat) : forall r a (x : Nat -> List Bool), x 14 = tr a -> iter 12 (fcF m) (tr r) x 14 = tr (a + r) := by
  intro r
  induction r with
  | zero => intro a x h; exact h
  | succ r ih =>
    intro a x h
    show iter 12 (fcF m) (tr r) (fcF m (upd x 12 (tr r))) 14 = tr (a + (r + 1))
    rw [ih (a + 1) _ (congrArg (fun l => true :: l) h), Nat.add_right_comm a 1 r]
    rfl

/-! ## The input loop -/

theorem steps2_le_inv (c : Nat) (nb : Bool -> (Nat -> List Bool) -> Nat) (f : Bool -> (Nat -> List Bool) -> (Nat -> List Bool))
    (P : (Nat -> List Bool) -> Prop) (B : Nat)
    (hB : forall y b l, P y -> y c = b :: l -> nb b (upd y c l) <= B)
    (hP : forall y b l, P y -> y c = b :: l -> P (f b (upd y c l)))
    (hk : forall b y, f b y c = y c) :
    forall (l : List Bool) (x : Nat -> List Bool), x c = l -> P x -> steps2 c nb f l x <= l.length * (B + 2) + 1 := by
  intro l
  induction l with
  | nil => intro x _ _; show 1 <= 0 * (B + 2) + 1; rw [Nat.zero_mul]; exact Nat.le_refl 1
  | cons b l ih =>
    intro x hx hPx
    show ((1 + nb b (upd x c l)) + 1) + steps2 c nb f l (f b (upd x c l)) <= (l.length + 1) * (B + 2) + 1
    have h1 : (1 + nb b (upd x c l)) + 1 <= B + 2 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (hB x b l hPx hx) 1) 1)
        (Nat.le_of_eq ((Nat.add_right_comm 1 B 1).trans (Nat.add_comm (1 + 1) B)))
    have hc : f b (upd x c l) c = l := (hk b _).trans (upd_same x c l)
    have h2 := Nat.add_le_add h1 (ih (f b (upd x c l)) hc (hP x b l hPx hx))
    have e : (B + 2) + (l.length * (B + 2) + 1) = (l.length + 1) * (B + 2) + 1 := by
      rw [Nat.succ_mul, Nat.add_comm (B + 2), Nat.add_right_comm]
    exact Nat.le_trans h2 (Nat.le_of_eq e)

def Bp (s L : Nat) : Nat := 6 + 3 * KK (s + L) + 1

def PI (s L : Nat) (y : Nat -> List Bool) : Prop := (y 14).length + (y 13).length <= s + L

theorem inLoop_steps_le (s : Nat) (l : List Bool) (x : Nat -> List Bool) (hx : PI s l.length x) (h13 : x 13 = l) :
    steps2 13 nbp fp l x <= l.length * (Bp s l.length + 2) + 1 :=
  steps2_le_inv 13 nbp fp (PI s l.length) (Bp s l.length)
    (fun y b l' hy hy13 => by
      have e : (y 14).length + (l'.length + 1) <= s + l.length := by
        have q := hy
        unfold PI at q
        rw [hy13] at q
        exact q
      have h14 : cntOf (upd y 13 l') 14 <= s + l.length := le_of_add_le_l _ _ _ e
      exact Nat.add_le_add_right (cost_le (cntOf (upd y 13 l')) (s + l.length) (pOps b) (And.intro h14 True.intro)) 1)
    (fun y b l' hy hy13 => by
      have e : (y 14).length + (l'.length + 1) <= s + l.length := by
        have q := hy
        unfold PI at q
        rw [hy13] at q
        exact q
      exact shift_le _ _ _ e)
    (fun b y => Found.Pnp32.fp_keep b y 13 rfl rfl) l x h13 hx

end Found.Pnp41

#print axioms Found.Pnp41.unBd_app
#print axioms Found.Pnp41.le_of_add_le_l
#print axioms Found.Pnp41.le_of_add_le_r
#print axioms Found.Pnp41.shift_le
#print axioms Found.Pnp41.unBd_bd
#print axioms Found.Pnp41.bloop_steps_le
#print axioms Found.Pnp41.unBd_fc
#print axioms Found.Pnp41.cloop_steps_le
#print axioms Found.Pnp41.cIter_14
#print axioms Found.Pnp41.steps2_le_inv
#print axioms Found.Pnp41.inLoop_steps_le
