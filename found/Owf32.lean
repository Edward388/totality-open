/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 32. found/Owf32 -- the linear hash family h_s(x) = rT m x s (the seed s is an
  n-by-m bit matrix, x selects rows) is universal (towards the leftover hash lemma of HILL).

    * beqL_xor: two strings of the same length are equal exactly when their exclusive or is zero;
    * collide: for distinct x, x' of length n, the seeds s with h_s(x) = h_s(x') are a 2^-m
      fraction:  #{s : h_s x = h_s x'} * 2^m = 2^(m n);
    * collide_self: for x = x' every seed collides.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf31

namespace Found.Owf32

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf7 (xb)
open Found.Owf19 (xorL len_xorL)
open Found.Owf20 (zs len_zs rT len_rT rT_unif anyB)
open Found.Owf21 (rT_xor)
open Found.Owf24 (anyB_xor)

theorem beqL_xor : forall (u v : List Bool), u.length = v.length -> beqL u v = beqL (xorL u v) (zs u.length)
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], h => absurd h (fun e => Nat.noConfusion e)
  | a :: u, b :: v, h => by
    show ((a == b) && beqL u v) = ((xb a b == false) && beqL (xorL u v) (zs u.length))
    rw [beqL_xor u v (Nat.succ.inj h)]
    cases a <;> cases b <;> rfl

/-- Universality of the linear hash family. -/
theorem collide (m : Nat) (x x' : List Bool) (hl : x.length = x'.length) (hne : beqL x' x = false) :
    count (fun s => beqL (rT m x s) (rT m x' s)) (allBits (m * x.length)) * pow2 m = pow2 (m * x.length) := by
  have hx : (xorL x x').length = x.length := (len_xorL x x' hl).trans hl.symm
  have e1 : count (fun s => beqL (rT m x s) (rT m x' s)) (allBits (m * x.length)) =
      count (fun s => beqL (rT m (xorL x x') s) (zs m)) (allBits (m * x.length)) := by
    apply Found.Owf3.count_ext_len
    intro s hs
    have h1 : (rT m x s).length = m := len_rT m x s hs
    have h2 : (rT m x' s).length = m := len_rT m x' s (by rw [hs, hl])
    rw [beqL_xor _ _ (h1.trans h2.symm), h1, rT_xor m x x' s hl hs]
  have t := rT_unif m (fun v => beqL v (zs m)) (xorL x x') (anyB_xor x x' hl hne)
  rw [hx] at t
  rw [e1, t, Found.Owf2.count_one m (zs m) (len_zs m), Nat.mul_one]

theorem collide_self (m : Nat) (x : List Bool) :
    count (fun s => beqL (rT m x s) (rT m x s)) (allBits (m * x.length)) = pow2 (m * x.length) := by
  have e : count (fun s => beqL (rT m x s) (rT m x s)) (allBits (m * x.length)) =
      count (fun _ => true) (allBits (m * x.length)) :=
    Found.Owf3.count_ext_len _ _ _ (fun s _ => Found.Owf2.beqL_refl _)
  rw [e, Found.Owf6.count_const true]
  exact Nat.one_mul _

end Found.Owf32

#print axioms Found.Owf32.beqL_xor
#print axioms Found.Owf32.collide
#print axioms Found.Owf32.collide_self
