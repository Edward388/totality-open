/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 134. found/Owf134 -- placing the pop loop and its general value (T332L, data
  movement tools, 2).

    * loopP: the loop as a list of instructions (relative targets); lpAt_of: placed with
      shift o inside a program, it satisfies Owf133.LpAt;
    * bitsTo, pushL_val: a block of pushes puts on register s the bits it pushes there;
    * loopF_val: after the loop, register s (not r) holds, in front of what it had, the
      reversed concatenation of the bits pushed to s for each popped bit;
    * move_val, cnt3_val: MOVE-with-count and three-way copies as instances.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf133

namespace Found.Owf134

open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other)
open Found.Pnp21 (Runs shift)
open Found.Pnp23 (tr)
open Found.Owf129 (Sub sub_app_l sub_app_r nthI_map optF)
open Found.Owf130 (len_app map_len)
open Found.Owf133 (pushI pushL selA loopF costL AllNe LpAt pushI_len)

def loopP (r : Nat) (a0 a1 : List (Nat × Bool)) : List Ins :=
  .pop r (a0.length + a1.length + 3) 1 (a0.length + 2) :: (pushI a0 ++ (Ins.jmp 0 :: (pushI a1 ++ [Ins.jmp 0])))

theorem loopP_len (r : Nat) (a0 a1 : List (Nat × Bool)) : (loopP r a0 a1).length = a0.length + a1.length + 3 := by
  show (pushI a0 ++ (Ins.jmp 0 :: (pushI a1 ++ [Ins.jmp 0]))).length + 1 = _
  rw [len_app]
  show (pushI a0).length + ((pushI a1 ++ [Ins.jmp 0]).length + 1) + 1 = _
  rw [len_app, pushI_len, pushI_len]
  show a0.length + (a1.length + 1 + 1) + 1 = _
  lib_nat

theorem shift_push (o : Nat) : forall a : List (Nat × Bool), (pushI a).map (shift o) = pushI a
  | [] => rfl
  | _ :: a => congrArg (_ :: ·) (shift_push o a)

theorem map_app (f : Ins -> Ins) : forall (P Q : List Ins), (P ++ Q).map f = P.map f ++ Q.map f
  | [], _ => rfl
  | _ :: P, Q => congrArg (_ :: ·) (map_app f P Q)

theorem lpAt_of (prog : List Ins) (o r : Nat) (a0 a1 : List (Nat × Bool))
    (h : Sub prog o ((loopP r a0 a1).map (shift o))) : LpAt prog o r a0 a1 := by
  have hs : Sub prog o (shift o (.pop r (a0.length + a1.length + 3) 1 (a0.length + 2)) ::
      (pushI a0 ++ (Ins.jmp o :: (pushI a1 ++ [Ins.jmp o])))) := by
    intro i ins hi
    apply h i ins
    show nthI (shift o (.pop r (a0.length + a1.length + 3) 1 (a0.length + 2)) ::
      ((pushI a0 ++ (Ins.jmp 0 :: (pushI a1 ++ [Ins.jmp 0]))).map (shift o))) i = some ins
    rw [map_app, shift_push]
    show nthI (_ :: (pushI a0 ++ (shift o (Ins.jmp 0) :: ((pushI a1 ++ [Ins.jmp 0]).map (shift o))))) i = some ins
    rw [map_app, shift_push]
    exact hi
  have t := Found.Owf133.sub_tail prog o _ _ hs
  have hp0 := sub_app_l _ _ _ _ t
  have t2 := sub_app_r _ _ _ _ t
  rw [pushI_len] at t2
  have t3 := Found.Owf133.sub_tail prog _ _ _ t2
  have hp1 := sub_app_l _ _ _ _ t3
  have t4 := sub_app_r _ _ _ _ t3
  rw [pushI_len] at t4
  refine LpAt.mk ?_ hp0 ?_ ?_ ?_
  · have a := hs 0 _ rfl
    exact a
  · exact t2 0 _ rfl
  · have e : o + 1 + a0.length + 1 = o + (a0.length + 2) := by lib_nat
    rw [e] at hp1
    exact hp1
  · have a := t4 0 _ rfl
    have e : o + 1 + a0.length + 1 + a1.length + 0 = o + (a0.length + 2) + a1.length := by lib_nat
    rw [e] at a
    exact a

/-! ## The value of a register after the loop -/

def bitsTo (s : Nat) : List (Nat × Bool) -> List Bool
  | [] => []
  | p :: a => selR (Nat.beq s p.1) (p.2 :: bitsTo s a) (bitsTo s a)

theorem revApp_app : forall (u v m : List Bool), revApp (u ++ v) m = revApp v (revApp u m)
  | [], _, _ => rfl
  | _ :: u, v, _ => revApp_app u v _

theorem pushL_val (s : Nat) : forall (a : List (Nat × Bool)) (x : Nat -> List Bool),
    pushL a x s = revApp (bitsTo s a) (x s)
  | [], _ => rfl
  | p :: a, x => by
    show pushL a (upd x p.1 (p.2 :: x p.1)) s = revApp (selR (Nat.beq s p.1) (p.2 :: bitsTo s a) (bitsTo s a)) (x s)
    rw [pushL_val s a]
    cases h : Nat.beq s p.1 with
    | true =>
      have e : s = p.1 := Found.Pnp2.beq_eq s p.1 h
      show revApp (bitsTo s a) (upd x p.1 (p.2 :: x p.1) s) = revApp (bitsTo s a) (p.2 :: x s)
      rw [e, upd_same]
    | false =>
      show revApp (bitsTo s a) (upd x p.1 (p.2 :: x p.1) s) = revApp (bitsTo s a) (x s)
      rw [upd_other x p.1 s _ h]

def flatB (s : Nat) (a0 a1 : List (Nat × Bool)) : List Bool -> List Bool
  | [] => []
  | b :: l => bitsTo s (selA b a1 a0) ++ flatB s a0 a1 l

theorem loopF_val (r s : Nat) (a0 a1 : List (Nat × Bool)) (hsr : Nat.beq s r = false) :
    forall (l : List Bool) (x : Nat -> List Bool), loopF r a0 a1 l x s = revApp (flatB s a0 a1 l) (x s) := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons b l ih =>
    intro x
    show loopF r a0 a1 l (pushL (selA b a1 a0) (upd x r l)) s = _
    rw [ih, pushL_val, upd_other x r s l hsr]
    show _ = revApp (bitsTo s (selA b a1 a0) ++ flatB s a0 a1 l) (x s)
    rw [revApp_app]

/-! ## Instances -/

/-- MOVE r s while counting on c: s gets the reverse of l, c gets |l| ones. -/
theorem movecnt_val (r s c : Nat) (hsr : Nat.beq s r = false) (hcr : Nat.beq c r = false) (hsc : Nat.beq s c = false) :
    forall (l : List Bool) (x : Nat -> List Bool),
      loopF r [(s, false), (c, true)] [(s, true), (c, true)] l x s = revApp l (x s) /\
      loopF r [(s, false), (c, true)] [(s, true), (c, true)] l x c = revApp (tr l.length) (x c) := by
  have hcs := Found.Pnp70.nsym s c hsc
  have fs : forall l : List Bool, flatB s [(s, false), (c, true)] [(s, true), (c, true)] l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      show bitsTo s (selA b _ _) ++ _ = b :: l
      rw [ih]
      cases b with
      | false =>
        show selR (Nat.beq s s) (false :: bitsTo s [(c, true)]) _ ++ l = false :: l
        rw [Found.Pnp20.beq_refl']
        show false :: selR (Nat.beq s c) _ [] ++ l = false :: l
        rw [hsc]; rfl
      | true =>
        show selR (Nat.beq s s) (true :: bitsTo s [(c, true)]) _ ++ l = true :: l
        rw [Found.Pnp20.beq_refl']
        show true :: selR (Nat.beq s c) _ [] ++ l = true :: l
        rw [hsc]; rfl
  have fc : forall l : List Bool, flatB c [(s, false), (c, true)] [(s, true), (c, true)] l = tr l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      show bitsTo c (selA b _ _) ++ _ = true :: tr l.length
      rw [ih]
      cases b with
      | false =>
        show selR (Nat.beq c s) _ (bitsTo c [(c, true)]) ++ _ = _
        rw [hcs]
        show selR (Nat.beq c c) _ [] ++ _ = _
        rw [Found.Pnp20.beq_refl']; rfl
      | true =>
        show selR (Nat.beq c s) _ (bitsTo c [(c, true)]) ++ _ = _
        rw [hcs]
        show selR (Nat.beq c c) _ [] ++ _ = _
        rw [Found.Pnp20.beq_refl']; rfl
  intro l x
  rw [loopF_val r s _ _ hsr, loopF_val r c _ _ hcr, fs, fc]
  exact And.intro rfl rfl

end Found.Owf134

#print axioms Found.Owf134.loopP_len
#print axioms Found.Owf134.shift_push
#print axioms Found.Owf134.map_app
#print axioms Found.Owf134.lpAt_of
#print axioms Found.Owf134.revApp_app
#print axioms Found.Owf134.pushL_val
#print axioms Found.Owf134.loopF_val
#print axioms Found.Owf134.movecnt_val
