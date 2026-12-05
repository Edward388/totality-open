/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 19. found/Owf19 -- inner product bits and shifts (first tools for the
  Goldreich--Levin hard-core bit).

    * xorL: bitwise exclusive or of two lists;
    * ip: inner product modulo 2;
    * xb_and, xb_assoc, xb_comm: exclusive or on bits;
    * ip_xor: <x, r + s> = <x, r> + <x, s>;
    * xorL_xorL: s + (s + r) = r for |s| = |r|;
    * count_shift: shifting by s is a bijection of the n-bit strings, so counts do not change.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf18

namespace Found.Owf19

open Found.Pnp8 (allBits mapC)
open Found.Owf1 (count count_app count_mapC)
open Found.Owf7 (xb)

def xorL : List Bool -> List Bool -> List Bool
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | a :: s, b :: r => xb a b :: xorL s r

def ip : List Bool -> List Bool -> Bool
  | [], [] => false
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: x, b :: r => xb (a && b) (ip x r)

theorem xb_and (a b c : Bool) : (a && xb b c) = xb (a && b) (a && c) := by
  cases a with
  | false => rfl
  | true => rfl

theorem xb_assoc (a b c : Bool) : xb (xb a b) c = xb a (xb b c) := by
  cases a with
  | false =>
    cases b with
    | false => cases c with
      | false => rfl
      | true => rfl
    | true => cases c with
      | false => rfl
      | true => rfl
  | true =>
    cases b with
    | false => cases c with
      | false => rfl
      | true => rfl
    | true => cases c with
      | false => rfl
      | true => rfl

theorem xb_comm (a b : Bool) : xb a b = xb b a := by
  cases a with
  | false => cases b with
    | false => rfl
    | true => rfl
  | true => cases b with
    | false => rfl
    | true => rfl

theorem xb_false (a : Bool) : xb a false = a := by
  cases a with
  | false => rfl
  | true => rfl

/-- (a + b) + (c + d) = (a + c) + (b + d) on bits. -/
theorem xb_swap (a b c d : Bool) : xb (xb a b) (xb c d) = xb (xb a c) (xb b d) := by
  rw [xb_assoc, xb_assoc, ← xb_assoc b c d, xb_comm b c, xb_assoc c b d]

theorem ip_xor : forall (x r s : List Bool), r.length = x.length -> s.length = x.length ->
    ip x (xorL r s) = xb (ip x r) (ip x s)
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => absurd h (fun e => Nat.noConfusion e)
  | [], _ :: _, _, h, _ => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], _, h, _ => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, _ :: _, [], _, h => absurd h (fun e => Nat.noConfusion e)
  | a :: x, b :: r, c :: s, hr, hs => by
    show xb (a && xb b c) (ip x (xorL r s)) = xb (xb (a && b) (ip x r)) (xb (a && c) (ip x s))
    rw [ip_xor x r s (Nat.succ.inj hr) (Nat.succ.inj hs), xb_and, xb_swap]

theorem len_xorL : forall (s r : List Bool), s.length = r.length -> (xorL s r).length = r.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], h => absurd h (fun e => Nat.noConfusion e)
  | _ :: s, _ :: r, h => congrArg Nat.succ (len_xorL s r (Nat.succ.inj h))

theorem xb_xb (a b : Bool) : xb a (xb a b) = b := by
  cases a with
  | false => cases b with
    | false => rfl
    | true => rfl
  | true => cases b with
    | false => rfl
    | true => rfl

theorem xorL_xorL : forall (s r : List Bool), s.length = r.length -> xorL s (xorL s r) = r
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], h => absurd h (fun e => Nat.noConfusion e)
  | a :: s, b :: r, h => by
    show xb a (xb a b) :: xorL s (xorL s r) = b :: r
    rw [xb_xb, xorL_xorL s r (Nat.succ.inj h)]

/-- Counting is invariant under a shift by s. -/
theorem count_shift : forall (n : Nat) (s : List Bool) (g : List Bool -> Bool), s.length = n ->
    count (fun r => g (xorL s r)) (allBits n) = count g (allBits n)
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => absurd h (fun e => Nat.noConfusion e)
  | n + 1, [], _, h => absurd h (fun e => Nat.noConfusion e)
  | n + 1, b :: s, g, h => by
    have hs : s.length = n := Nat.succ.inj h
    show count (fun r => g (xorL (b :: s) r)) (mapC false (allBits n) ++ mapC true (allBits n)) =
      count g (mapC false (allBits n) ++ mapC true (allBits n))
    rw [count_app, count_app, count_mapC, count_mapC, count_mapC, count_mapC]
    have e : forall c : Bool, count (fun x => g (xorL (b :: s) (c :: x))) (allBits n) =
        count (fun x => g (xb b c :: x)) (allBits n) :=
      fun c => count_shift n s (fun x => g (xb b c :: x)) hs
    rw [e false, e true]
    cases b with
    | false => rfl
    | true => exact Nat.add_comm _ _

end Found.Owf19

#print axioms Found.Owf19.xb_and
#print axioms Found.Owf19.xb_assoc
#print axioms Found.Owf19.xb_comm
#print axioms Found.Owf19.xb_false
#print axioms Found.Owf19.xb_swap
#print axioms Found.Owf19.ip_xor
#print axioms Found.Owf19.len_xorL
#print axioms Found.Owf19.xb_xb
#print axioms Found.Owf19.xorL_xorL
#print axioms Found.Owf19.count_shift
