/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 380. found/Owf380 -- the Goldreich--Levin vector of the whole block reduced to its
  x part (T332, Liu--Pass forward for general one-way functions, C2e (b3) 1).

  The localized hard-core bit (Owf203.HcLoc) is the bit <w, r> for the whole input w = x ++ s
  of FG.  A distinguisher that sees s (as FG w does) corrects the bit by <s, r'> and then only
  uses the x part rx of r.  If the distinguisher's answer on Y ++ ((rx ++ r') ++ [b']) is
  Phi rx (b' xor <s, r'>), then
    * ip_app: <x ++ s, rx ++ r'> = <x, rx> xor <s, r'>;
    * xb_xx: (A xor B) xor B = A;
    * gB_sum: sum_r gB d Y (x ++ s) r = (sum_rx [Phi rx <x, rx>]) * 2^|s|;
    * uB_sum: sum_r uB d Y r = (sum_rx ([Phi rx false] + [Phi rx true])) * 2^|s|.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf379

namespace Found.Owf380

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Owf7 (xb)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (ip)
open Found.Owf89 (gB uB)

theorem xb_assoc (a b c : Bool) : xb (xb a b) c = xb a (xb b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xb_xx (a b : Bool) : xb (xb a b) b = a := by
  cases a <;> cases b <;> rfl

theorem ip_app : forall (x rx s r' : List Bool), x.length = rx.length ->
    ip (x ++ s) (rx ++ r') = xb (ip x rx) (ip s r')
  | [], [], s, r', _ => (Found.Owf368.xb_f (ip s r')).symm
  | [], _ :: _, _, _, h => Nat.noConfusion h
  | _ :: _, [], _, _, h => Nat.noConfusion h
  | a :: x, b :: rx, s, r', h => by
    show xb (a && b) (ip (x ++ s) (rx ++ r')) = xb (xb (a && b) (ip x rx)) (ip s r')
    rw [ip_app x rx s r' (Nat.succ.inj h), xb_assoc]

theorem const_sum (c : Nat) (k : Nat) : sumL (fun _ => c) (allBits k) = c * pow2 k := by
  rw [Found.Owf20.sumL_const_eq, Found.Owf6.count_const]
  show 1 * pow2 k * c = c * pow2 k
  rw [Nat.one_mul, Nat.mul_comm]

theorem gB_sum (d : List Bool -> Bool) (Y x s : List Bool) (Phi : List Bool -> Bool -> Bool)
    (hd : forall rx r', rx.length = x.length -> r'.length = s.length -> forall b' : Bool,
      d (Y ++ ((rx ++ r') ++ [b'])) = Phi rx (xb b' (ip s r'))) :
    sumL (gB d Y (x ++ s)) (allBits (x.length + s.length)) =
      sumL (fun rx => bv (Phi rx (ip x rx))) (allBits x.length) * pow2 s.length := by
  rw [Found.Owf21.sumL_split, <- sumL_mulR]
  refine sumL_congr_mem _ _ _ (fun rx hrx => ?_)
  have hl := allBits_len _ rx hrx
  rw [<- const_sum]
  refine sumL_congr_mem _ _ _ (fun r' hr' => ?_)
  show bv (d (Y ++ ((rx ++ r') ++ [ip (x ++ s) (rx ++ r')]))) = bv (Phi rx (ip x rx))
  rw [hd rx r' hl (allBits_len _ r' hr'), ip_app x rx s r' hl.symm, xb_xx]

theorem pair_sum (P : Bool -> Bool) (c : Bool) :
    bv (P (xb false c)) + bv (P (xb true c)) = bv (P false) + bv (P true) := by
  cases c
  · rfl
  · exact Nat.add_comm _ _

theorem uB_sum (d : List Bool -> Bool) (Y x s : List Bool) (Phi : List Bool -> Bool -> Bool)
    (hd : forall rx r', rx.length = x.length -> r'.length = s.length -> forall b' : Bool,
      d (Y ++ ((rx ++ r') ++ [b'])) = Phi rx (xb b' (ip s r'))) :
    sumL (uB d Y) (allBits (x.length + s.length)) =
      sumL (fun rx => bv (Phi rx false) + bv (Phi rx true)) (allBits x.length) * pow2 s.length := by
  rw [Found.Owf21.sumL_split, <- sumL_mulR]
  refine sumL_congr_mem _ _ _ (fun rx hrx => ?_)
  have hl := allBits_len _ rx hrx
  rw [<- const_sum]
  refine sumL_congr_mem _ _ _ (fun r' hr' => ?_)
  show bv (d (Y ++ ((rx ++ r') ++ [false]))) + bv (d (Y ++ ((rx ++ r') ++ [true]))) = _
  rw [hd rx r' hl (allBits_len _ r' hr') false, hd rx r' hl (allBits_len _ r' hr') true]
  exact pair_sum (Phi rx) (ip s r')

end Found.Owf380

#print axioms Found.Owf380.xb_assoc
#print axioms Found.Owf380.xb_xx
#print axioms Found.Owf380.ip_app
#print axioms Found.Owf380.const_sum
#print axioms Found.Owf380.gB_sum
#print axioms Found.Owf380.pair_sum
#print axioms Found.Owf380.uB_sum
