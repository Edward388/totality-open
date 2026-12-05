/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 433. found/Owf433 -- the function the construction runs on
  (T332, Liu--Pass forward for general one-way functions, B6-f 16).

  From a computed, length-regular, strongly one-way g with |g u| <= pe cg |u|:
      fP x = shr g cg (dp 13 x)       (Owf430 shortening after dropping 13 bits, Owf419)
  is computed, has output length LP n = Lg (kk cg (n - 13)) <= pe cg n, at most n once
  pe cg 0 + 13 <= n, is strongly one-way, and every fibre at length 13 + n1 has at least
  2^13 points (all 2^13 prefixes of a point lie in its fibre).
    * len_dp_sub, fP, LP, comp_fP, len_fP, LP_bound, LP_le, fP_strong, fib_fP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf432

namespace Found.Owf433

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf37 (tk dp)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)
open Found.Owf430 (shr kk)

theorem len_dp_sub : forall (c : Nat) (x : List Bool), (dp c x).length = x.length - c
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => (Found.Owf391.zsub _).symm
  | c + 1, _ :: x => (len_dp_sub c x).trans (Found.Owf379.ss x.length c).symm

section
variable (g : List Bool -> List Bool) (Lg : Nat -> Nat) (hlg : forall n u, u.length = n -> (g u).length = Lg n)
  (cg : PE) (hLg : forall n, Lg n <= pe cg n)

def fP (x : List Bool) : List Bool := shr g cg (dp 13 x)

def LP (n : Nat) : Nat := Lg (kk cg (n - 13))

theorem comp_fP (hg : Comp g) : Comp (fP g cg) := by
  have cd : Comp (dp 13) := Found.Owf307.comp_of_cf _
    (Found.Owf275.cf_dp2 _ _ _ (Found.Owf419.cfc _ 13) (Found.Owf219.cf_id _) (fun _ => 13) (fun _ _ => rfl))
  have ck : Comp (fun x => tk (kk cg x.length) x) := Found.Owf307.comp_of_cf _ (Found.Owf430.cf_kk _ cg)
  have c2 : Comp (fun x => g (tk (kk cg x.length) x)) := Found.Owf185.comp_comp (fun x => tk (kk cg x.length) x) g ck hg
  exact Found.Owf185.comp_comp (dp 13) (fun x => g (tk (kk cg x.length) x)) cd c2

include hlg in
theorem len_fP (n : Nat) (x : List Bool) (hx : x.length = n) : (fP g cg x).length = LP Lg cg n :=
  Found.Owf430.len_shr g cg Lg hlg (n - 13) (dp 13 x) (by rw [len_dp_sub, hx])

include hLg in
theorem LP_bound (n : Nat) : LP Lg cg n <= pe cg n :=
  Nat.le_trans (Found.Owf430.shr_bound cg Lg hLg (n - 13)) (pe_mono _ _ (Found.Owf379.sub_le' n 13) cg)

include hLg in
theorem LP_le (n : Nat) (h : pe cg 0 + 13 <= n) : LP Lg cg n <= n := by
  have ⟨t, ht⟩ := Found.Owf10.exists_add (pe cg 0 + 13) n h
  have hs : n - 13 = pe cg 0 + t := by
    rw [<- ht]
    have e : pe cg 0 + 13 + t = 13 + (pe cg 0 + t) := by generalize pe cg 0 = a; lib_nat
    rw [e]
    exact Found.Owf386.add_sub_l 13 _
  refine Nat.le_trans (Found.Owf430.shr_le cg Lg hLg (n - 13) (by rw [hs]; exact Nat.le_add_right _ _))
    (Found.Owf379.sub_le' n 13)

include hlg hLg in
theorem fP_strong (hw : Found.Owf27.StrongOWa RMN encN g) : Found.Owf27.StrongOWa RMN encN (fP g cg) :=
  Found.Owf419.drop_strong (shr g cg) (fun n => Lg (kk cg n))
    (fun n x hx => Found.Owf430.len_shr g cg Lg hlg n x hx) cg (Found.Owf430.shr_bound cg Lg hLg) 13
    (Found.Owf430.shr_strong g Lg hlg cg hLg hw)

theorem fib_fP (n1 : Nat) (x : List Bool) (hx : x.length = 13 + n1) :
    pow2 13 <= Found.Owf360.fib (fP g cg) (13 + n1) x := by
  unfold Found.Owf360.fib
  rw [Found.Owf8.count_split n1 13]
  have hd : (dp 13 x).length = n1 := by rw [len_dp_sub, hx]; exact Found.Owf386.add_sub_l 13 n1
  have h1 : forall r, InL r (allBits 13) ->
      1 <= count (fun s => beqL (fP g cg (r ++ s)) (fP g cg x)) (allBits n1) := by
    intro r hr
    have hrl := allBits_len 13 r hr
    have e : count (fun s => beqL (fP g cg (r ++ s)) (fP g cg x) && beqL s (dp 13 x)) (allBits n1) = 1 := by
      rw [Found.Owf340.point n1 (fun s => beqL (fP g cg (r ++ s)) (fP g cg x)) (dp 13 x) hd]
      show Found.Owf2.bv (beqL (shr g cg (dp 13 (r ++ dp 13 x))) (shr g cg (dp 13 x))) = 1
      rw [Found.Owf44.dp_app' 13 r _ hrl, Found.Owf2.beqL_refl]
      rfl
    rw [<- e]
    exact Found.Owf18.count_mono_len n1 _ _ (fun s _ h => Found.Owf394.and_l _ _ h)
  refine Nat.le_trans (Nat.le_of_eq ?_) (Found.Owf296.sumL_le _ _ _ h1)
  rw [Found.Owf20.sumL_const_eq, Found.Owf8.len_allBits, Nat.mul_one]

end

end Found.Owf433

#print axioms Found.Owf433.len_dp_sub
#print axioms Found.Owf433.comp_fP
#print axioms Found.Owf433.len_fP
#print axioms Found.Owf433.LP_bound
#print axioms Found.Owf433.LP_le
#print axioms Found.Owf433.fP_strong
#print axioms Found.Owf433.fib_fP
