/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 20. found/Owf20 -- subset sums of a seed are uniform (Goldreich--Levin).

    * zs n: the zero string of length n;
    * rT n t s: the exclusive or of the blocks of the seed s (blocks of length n) selected by t;
    * anyB t: t selects some block;
    * xorL_comm, len_rT, sumL_const_eq: tools;
    * rT_unif: for t selecting some block, each n-bit value of rT n t s is taken by the same
      number of seeds s:  #{s : g (rT n t s)} * 2^n = 2^(n |t|) * #{v : g v}.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf19

namespace Found.Owf20

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf5 (pow2_add)
open Found.Owf8 (sumL count_split len_allBits)
open Found.Owf10 (sumL_bv sumL_congr mul_comm' mul_assoc')
open Found.Owf13 (take_app_le len_drop)
open Found.Owf14 (take_all' drop_len sumL_swap)
open Found.Owf15 (len_take_le)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (xorL len_xorL count_shift)

def zs : Nat -> List Bool
  | 0 => []
  | n + 1 => false :: zs n

def rT (n : Nat) : List Bool -> List Bool -> List Bool
  | [], _ => zs n
  | true :: t, s => xorL (List.take n s) (rT n t (List.drop n s))
  | false :: t, s => rT n t (List.drop n s)

def anyB : List Bool -> Bool
  | [] => false
  | b :: t => b || anyB t

theorem len_zs : forall n, (zs n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_zs n)

theorem xorL_comm : forall (s r : List Bool), xorL s r = xorL r s
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: s, b :: r => by
    show Found.Owf7.xb a b :: xorL s r = Found.Owf7.xb b a :: xorL r s
    rw [Found.Owf19.xb_comm a b, xorL_comm s r]

theorem len_rT (n : Nat) : forall (t s : List Bool), s.length = n * t.length -> (rT n t s).length = n
  | [], _, _ => len_zs n
  | true :: t, s, h => by
    have hn : n <= s.length := by rw [h]; exact Nat.le_add_left n (n * t.length)
    have hd : (List.drop n s).length = n * t.length := len_drop n s _ (Eq.trans h (Nat.add_comm _ _))
    show (xorL (List.take n s) (rT n t (List.drop n s))).length = n
    rw [len_xorL _ _ (Eq.trans (len_take_le n s hn) (len_rT n t _ hd).symm), len_rT n t _ hd]
  | false :: t, s, h => by
    have hd : (List.drop n s).length = n * t.length := len_drop n s _ (Eq.trans h (Nat.add_comm _ _))
    exact len_rT n t _ hd

theorem sumL_const_eq (c : Nat) : forall A : List (List Bool), sumL (fun _ => c) A = count (fun _ => true) A * c
  | [] => (Nat.zero_mul c).symm
  | _ :: A => by
    show sumL (fun _ => c) A + c = (count (fun _ => true) A + 1) * c
    rw [sumL_const_eq c A, Nat.succ_mul]

theorem take_mem (n : Nat) (u s : List Bool) (hl : u.length = n) : List.take n (u ++ s) = u := by
  rw [← hl, take_app_le u.length u s (Nat.le_refl _), take_all']

theorem drop_mem (n : Nat) (u s : List Bool) (hl : u.length = n) : List.drop n (u ++ s) = s := by
  rw [← hl]
  exact drop_len u s

/-- A nonempty subset sum of the seed blocks is uniform. -/
theorem rT_unif (n : Nat) (g : List Bool -> Bool) : forall t : List Bool, anyB t = true ->
    count (fun s => g (rT n t s)) (allBits (n * t.length)) * pow2 n = pow2 (n * t.length) * count g (allBits n)
  | [], h => Bool.noConfusion h
  | true :: t, _ => by
    show count (fun s => g (rT n (true :: t) s)) (allBits (n * t.length + n)) * pow2 n =
      pow2 (n * t.length + n) * count g (allBits n)
    rw [Nat.add_comm (n * t.length) n, count_split (n * t.length) n]
    have e1 : forall u, InL u (allBits n) ->
        count (fun s => g (rT n (true :: t) (u ++ s))) (allBits (n * t.length)) =
          sumL (fun s => bv (g (xorL u (rT n t s)))) (allBits (n * t.length)) := by
      intro u hu
      have hl := allBits_len n u hu
      rw [← sumL_bv]
      refine sumL_congr _ _ (fun s => ?_) _
      show bv (g (xorL (List.take n (u ++ s)) (rT n t (List.drop n (u ++ s))))) = bv (g (xorL u (rT n t s)))
      rw [take_mem n u s hl, drop_mem n u s hl]
    have e2 : forall s, InL s (allBits (n * t.length)) ->
        sumL (fun u => bv (g (xorL u (rT n t s)))) (allBits n) = count g (allBits n) := by
      intro s hs
      rw [sumL_bv]
      rw [Found.Owf3.count_ext _ (fun u => g (xorL (rT n t s) u)) (fun u => by rw [xorL_comm])]
      exact count_shift n (rT n t s) g (len_rT n t s (allBits_len _ s hs))
    rw [sumL_congr_mem _ _ (allBits n) e1, sumL_swap (fun u s => bv (g (xorL u (rT n t s)))),
      sumL_congr_mem _ _ (allBits (n * t.length)) e2, sumL_const_eq, len_allBits, pow2_add,
      mul_comm' (pow2 n) (pow2 (n * t.length)), mul_assoc', mul_assoc', mul_comm' (count g (allBits n))]
  | false :: t, h => by
    have ih := rT_unif n g t h
    show count (fun s => g (rT n (false :: t) s)) (allBits (n * t.length + n)) * pow2 n =
      pow2 (n * t.length + n) * count g (allBits n)
    rw [Nat.add_comm (n * t.length) n, count_split (n * t.length) n]
    have e1 : forall u, InL u (allBits n) ->
        count (fun s => g (rT n (false :: t) (u ++ s))) (allBits (n * t.length)) =
          count (fun s => g (rT n t s)) (allBits (n * t.length)) := by
      intro u hu
      have hl := allBits_len n u hu
      refine Found.Owf3.count_ext _ _ (fun s => ?_) _
      show g (rT n t (List.drop n (u ++ s))) = g (rT n t s)
      rw [drop_mem n u s hl]
    rw [sumL_congr_mem _ _ (allBits n) e1, sumL_const_eq, len_allBits, mul_assoc', ih, pow2_add, mul_assoc']

end Found.Owf20

#print axioms Found.Owf20.len_zs
#print axioms Found.Owf20.xorL_comm
#print axioms Found.Owf20.len_rT
#print axioms Found.Owf20.sumL_const_eq
#print axioms Found.Owf20.take_mem
#print axioms Found.Owf20.drop_mem
#print axioms Found.Owf20.rT_unif
