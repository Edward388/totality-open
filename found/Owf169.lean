/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 169. found/Owf169 -- clearing registers (T332L, the Goldreich--Levin law, 2).

  A program that calls a subroutine many times must empty the registers the subroutine used
  before the next call.  clrA o rs (at address o, absolute jumps) empties the registers of rs
  one after the other: pop r (o + 1) o o loops until r is empty.
    * pop_clear: one register in |x r| + 1 steps;
    * notmem_allNe: a register not in the list is not named by it;
    * clr_run: every register of rs is emptied, the others are kept, within clrC M rs steps
      when every register of rs holds at most M bits; clrC_eq: clrC M rs = (M + 1) |rs|;
    * rng s K = [s, ..., s + K - 1]: rng_mem, rng_lt, rng_ge.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf168

namespace Found.Owf169

open Found.Pnp20 (Ins Cfg upd selR nthI run upd_same upd_other beq_refl')
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp36 (runs_post runs_cnt upd_self)
open Found.Pnp56 (beq_lt beq_gt)
open Found.Pnp70 (run1_pop_nil run1_pop_cons)
open Found.Owf129 (Sub)
open Found.Owf133 (sub_tail)
open Found.Owf163 (allNe memB an_cons)

def clrA (o : Nat) : List Nat -> List Ins
  | [] => []
  | r :: rs => .pop r (o + 1) o o :: clrA (o + 1) rs

def clrC (M : Nat) : List Nat -> Nat
  | [] => 0
  | _ :: rs => (M + 1) + clrC M rs

theorem clrA_len : forall (o : Nat) (rs : List Nat), (clrA o rs).length = rs.length
  | _, [] => rfl
  | o, _ :: rs => congrArg Nat.succ (clrA_len (o + 1) rs)

theorem clrC_eq (M : Nat) : forall rs : List Nat, clrC M rs = (M + 1) * rs.length
  | [] => rfl
  | _ :: rs => by
    show (M + 1) + clrC M rs = (M + 1) * rs.length + (M + 1)
    rw [clrC_eq M rs, Nat.add_comm]

theorem pop_clear (prog : List Ins) (o r : Nat) (h : nthI prog o = some (.pop r (o + 1) o o)) :
    forall (l : List Bool) (x : Nat -> List Bool), x r = l -> Runs prog (l.length + 1) o x (o + 1) (upd x r [])
  | [], x, hx => runs_post prog 1 o (o + 1) x x _ (run1_pop_nil prog o r (o + 1) o o h x hx)
      (fun i => (upd_self x r [] hx i).symm)
  | b :: l, x, hx => by
    have s0 := run1_pop_cons prog o r (o + 1) o o h x b l hx
    have e : Found.Pnp70.bsel b o o = o := by cases b <;> rfl
    rw [e] at s0
    have s1 := pop_clear prog o r h l (upd x r l) (upd_same x r l)
    have s := runs_seq prog 1 (l.length + 1) o o (o + 1) x _ _ s0 s1
    refine runs_post prog _ o (o + 1) x _ _ (runs_cnt prog _ _ o (o + 1) x _ (Nat.add_comm 1 (l.length + 1)) s) ?_
    intro i
    show selR (Nat.beq i r) [] (selR (Nat.beq i r) l (x i)) = selR (Nat.beq i r) [] (x i)
    cases Nat.beq i r <;> rfl

theorem notmem_allNe (a : Nat) : forall l : List Nat, memB a l = false -> allNe a l = true
  | [], _ => rfl
  | b :: l, h => by
    cases e : Nat.beq a b with
    | true =>
      have h' : cond (Nat.beq a b) true (memB a l) = false := h
      rw [e] at h'
      exact absurd h' (fun e' => Bool.noConfusion e')
    | false =>
      have h' : cond (Nat.beq a b) true (memB a l) = false := h
      rw [e] at h'
      show cond (Nat.beq a b) false (allNe a l) = true
      rw [e]
      exact notmem_allNe a l h'

theorem clr_run (prog : List Ins) (M : Nat) : forall (rs : List Nat) (o : Nat) (x : Nat -> List Bool),
    Sub prog o (clrA o rs) -> (forall r, memB r rs = true -> (x r).length <= M) ->
    Exists fun N => Exists fun y => N <= clrC M rs /\ Runs prog N o x (o + rs.length) y /\
      (forall r, memB r rs = true -> y r = []) /\ (forall i, allNe i rs = true -> y i = x i)
  | [], o, x, _, _ => Exists.intro 0 (Exists.intro x (And.intro (Nat.le_refl 0)
      (And.intro (And.intro rfl (fun _ => rfl)) (And.intro (fun _ h => absurd h (fun e => Bool.noConfusion e))
        (fun _ _ => rfl)))))
  | r :: rs, o, x, hs, hM => by
    have a0 : nthI prog o = some (.pop r (o + 1) o o) := by
      have a := hs 0 _ rfl
      rw [Nat.add_zero] at a
      exact a
    have mr : memB r (r :: rs) = true := by
      show cond (Nat.beq r r) true (memB r rs) = true
      rw [beq_refl']
      rfl
    have s0 := pop_clear prog o r a0 (x r) x rfl
    let x1 := upd x r []
    have hM1 : forall r', memB r' rs = true -> (x1 r').length <= M := by
      intro r' hr'
      cases e : Nat.beq r' r with
      | true =>
        show (selR (Nat.beq r' r) [] (x r')).length <= M
        rw [e]
        exact Nat.zero_le M
      | false =>
        show (upd x r [] r').length <= M
        rw [upd_other x r r' [] e]
        apply hM r'
        show cond (Nat.beq r' r) true (memB r' rs) = true
        rw [e]
        exact hr'
    cases clr_run prog M rs (o + 1) x1 (sub_tail prog o _ _ hs) hM1 with
    | intro N hN =>
      cases hN with
      | intro y hy =>
        refine Exists.intro ((x r).length + 1 + N) (Exists.intro y (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
        · exact Nat.add_le_add (Nat.add_le_add_right (hM r mr) 1) hy.1
        · have s := runs_seq prog _ N o (o + 1) (o + 1 + rs.length) x x1 y s0 hy.2.1
          rw [Nat.add_right_comm o 1 rs.length] at s
          exact s
        · intro r' hr'
          cases em : memB r' rs with
          | true => exact hy.2.2.1 r' em
          | false =>
            rw [hy.2.2.2 r' (notmem_allNe r' rs em)]
            have hr'' : cond (Nat.beq r' r) true (memB r' rs) = true := hr'
            rw [em] at hr''
            cases e : Nat.beq r' r with
            | true =>
              show selR (Nat.beq r' r) [] (x r') = []
              rw [e]
              rfl
            | false =>
              rw [e] at hr''
              exact absurd hr'' (fun e' => Bool.noConfusion e')
        · intro i hi
          have c := an_cons i r rs hi
          rw [hy.2.2.2 i c.2]
          exact upd_other x r i [] c.1

/-! ## Ranges -/

def rng (s : Nat) : Nat -> List Nat
  | 0 => []
  | K + 1 => s :: rng (s + 1) K

theorem rng_len : forall (s K : Nat), (rng s K).length = K
  | _, 0 => rfl
  | s, K + 1 => congrArg Nat.succ (rng_len (s + 1) K)

theorem rng_mem : forall (K s d : Nat), d < K -> memB (s + d) (rng s K) = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | K + 1, s, 0, _ => by
    show cond (Nat.beq (s + 0) s) true (memB (s + 0) (rng (s + 1) K)) = true
    rw [Nat.add_zero, beq_refl']
    rfl
  | K + 1, s, d + 1, h => by
    show cond (Nat.beq (s + (d + 1)) s) true (memB (s + (d + 1)) (rng (s + 1) K)) = true
    rw [beq_gt (s + (d + 1)) s (Nat.lt_add_of_pos_right (Nat.zero_lt_succ d))]
    show memB (s + (d + 1)) (rng (s + 1) K) = true
    rw [Nat.add_succ s d, Nat.succ_eq_add_one, Nat.add_right_comm s d 1]
    exact rng_mem K (s + 1) d (Nat.lt_of_succ_lt_succ h)

theorem rng_lt (i : Nat) : forall (K s : Nat), i < s -> allNe i (rng s K) = true
  | 0, _, _ => rfl
  | K + 1, s, h => by
    show cond (Nat.beq i s) false (allNe i (rng (s + 1) K)) = true
    rw [beq_lt i s h]
    exact rng_lt i K (s + 1) (Nat.lt_succ_of_lt h)

theorem rng_ge (i : Nat) : forall (K s : Nat), s + K <= i -> allNe i (rng s K) = true
  | 0, _, _ => rfl
  | K + 1, s, h => by
    show cond (Nat.beq i s) false (allNe i (rng (s + 1) K)) = true
    rw [beq_gt i s (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ K)) h)]
    apply rng_ge i K (s + 1)
    rw [Nat.add_right_comm s 1 K]
    exact h

end Found.Owf169

#print axioms Found.Owf169.clrA_len
#print axioms Found.Owf169.clrC_eq
#print axioms Found.Owf169.pop_clear
#print axioms Found.Owf169.notmem_allNe
#print axioms Found.Owf169.clr_run
#print axioms Found.Owf169.rng_len
#print axioms Found.Owf169.rng_mem
#print axioms Found.Owf169.rng_lt
#print axioms Found.Owf169.rng_ge
