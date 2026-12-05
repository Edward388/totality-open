/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 418. found/Owf418 -- a strongly one-way function has no heavy fibre
  (T332, Liu--Pass forward for general one-way functions, B6-f 1).

  The program that prints its advice inverts f on the whole fibre of the advice string.  So
  for a strongly one-way f with polynomially bounded output length, for every polynomial c,
  from some length on every fibre has at most 2^n / (c(n) + 2) points.
    * cf_snd, snd_prog: a program returning the second component of enc u a;
    * fib_eq: the success count of the constant inverter is the fibre count;
    * no_heavy.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf417

namespace Found.Owf418

open Found.Pnp3 (PE pe pe_mono pe_comp comp)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL invOut)
open Found.Owf155 (RMN)
open Found.Owf212 (encN)
open Found.Owf219 (CompF)

def IsE (z : List Bool) : Prop := Exists fun a => Exists fun r => z = enc a r

theorem cf_snd : CompF IsE Found.Owf219.sE := by
  refine Found.Owf219.cf_mono _ _ _ (Found.Owf226.cf_sEk 1) (fun z hz => ?_)
  have ⟨a, r, e⟩ := hz
  exact Exists.intro a (Exists.intro r (And.intro e True.intro))

theorem snd_prog : Exists fun A : RMN.Prog => Exists fun b : PE =>
    forall u a : List Bool, RMN.run A (pe b (enc u a).length) (enc u a) = some a := by
  have ⟨A, b, h⟩ := Found.Owf310.comp_runP IsE Found.Owf219.sE cf_snd
  refine Exists.intro A (Exists.intro b (fun u a => ?_))
  rw [h (enc u a) (Exists.intro u (Exists.intro a rfl)), Found.Owf219.sE_enc]

theorem fib_eq (f : List Bool -> List Bool) (x0 : List Bool) (X : List (List Bool)) :
    count (fun x => invOut f x (some x0)) X = count (fun x => beqL (f x) (f x0)) X :=
  Found.Owf3.count_ext _ _ (fun x => Found.Owf340.beqL_comm (f x0) (f x)) X

def Lb (cf : PE) : PE := .add (.add (.add cf cf) (.c 2)) .x

theorem no_heavy (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : Found.Owf27.StrongOWa RMN encN f) (c : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall x0 : List Bool, x0.length = n ->
      Found.Owf360.fib f n x0 * (pe c n + 2) <= pow2 n := by
  have ⟨A, b, hA⟩ := snd_prog
  have ⟨n0, h0⟩ := hw A (.add c (comp b (Lb cf)))
  refine Exists.intro n0 (fun n hn x0 hx0 => ?_)
  have h := h0 n hn x0
  have e : count (fun x => invOut f x (RMN.run A (pe (.add c (comp b (Lb cf))) n) (encN x0 (f x)))) (allBits n) =
      Found.Owf360.fib f n x0 := by
    refine Eq.trans (Found.Owf3.count_ext_len n _ (fun x => invOut f x (some x0)) (fun x hx => ?_)) (fib_eq f x0 _)
    show invOut f x (RMN.run A (pe c n + pe (comp b (Lb cf)) n) (enc (f x) x0)) = _
    have hl : (enc (f x) x0).length <= pe (Lb cf) n := by
      rw [Found.Owf140.enc_len, hlf n x hx, hx0]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (hLf n) (hLf n)) 2) n
    have hf := RMN.fuel_mono A _ _ _ _ (hA (f x) x0)
      (Nat.le_trans (Nat.le_trans (pe_mono _ _ hl b) (Nat.le_of_eq (pe_comp _ n b).symm)) (Nat.le_add_left _ (pe c n)))
    rw [hf]
  rw [e] at h
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_right _ _) 2)) h

end Found.Owf418

#print axioms Found.Owf418.cf_snd
#print axioms Found.Owf418.snd_prog
#print axioms Found.Owf418.fib_eq
#print axioms Found.Owf418.no_heavy
