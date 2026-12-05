/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 297. found/Owf297 -- from an inverter of the Liu--Pass candidate to a decider of the
  shortest description length that is wrong on few strings (T332L, Liu--Pass backward, 6).

    * lp_bad: when N + 1 <= 2^B and the inverter invW of fLP fails on at most a 1/p fraction of
      {0,1}^(B + N), the strings x of length n on which the decider can be wrong are few:
      #bad * p <= 2^(B + N);
    * lp_dec: on every other string with a description of length at most N the decider
      decL (invA B invW) returns the shortest description length (Owf293.dec_ok).
  With N = n + c and 2^B <= 2 (N + 1) the error fraction over {0,1}^n is at most
  2 (N + 1) 2^c / p.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf296

namespace Found.Owf297

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf292 (kmin bad)
open Found.Owf293 (decL dec_ok)
open Found.Owf294 (bad_uniform)
open Found.Owf296 (invA failW fails_lp)

section
variable (R : List Bool -> Option (List Bool)) (B N : Nat) (invW : List Bool -> Option (List Bool))

theorem lp_bad (n p : Nat) (hB : N + 1 <= pow2 B)
    (hw : count (failW R B N invW) (allBits (B + N)) * p <= pow2 (B + N)) :
    count (bad R N (invA B invW)) (allBits n) * p <= pow2 (B + N) :=
  Nat.le_trans (Nat.mul_le_mul_right p (Nat.le_trans (bad_uniform R (invA B invW) N n)
    (fails_lp R B N invW hB))) hw

theorem lp_dec (x : List Bool) (k : Nat) (d : List Bool) (hk : kmin R x 0 (N + 1) = some (k, d))
    (hb : bad R N (invA B invW) x = false) :
    decL R (invA B invW) (N + 1) x 0 (N + 1) = k :=
  dec_ok R (invA B invW) N x k d hk hb

end

end Found.Owf297

#print axioms Found.Owf297.lp_bad
#print axioms Found.Owf297.lp_dec
