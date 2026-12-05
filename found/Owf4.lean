/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 4. found/Owf4 -- one-way functions on the register machine (Pnp20) as a
  concrete model: P, NP, computing a function, inverting, and the bridge.

  Conventions: input in register 13 (Pnp59 inpR), output in register 16; a program ends when
  its counter reaches its length, staying on its instructions before (Pnp68 Inside).
    * resRM I t z: the output of I on z if it has ended after t steps;
    * DecRM, InPrm, InNPrm: deciding (first output bit) within a polynomial, P and NP
      (certificates through Pnp4.enc);
    * CompRM: computing a function within a polynomial;
    * OneWayRM, SearchRM: one-way (success counted over all 2^n inputs, as Owf1) and
      polynomial-time inversion;
    * owf_not_search_rm: a one-way function has no polynomial-time inverter;
    * S2DRM, owf_p_ne_np_rm: with search-to-decision on the register machine (open lemma
      O5, now a statement about this concrete model), a one-way function gives NP not
      inside P.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf1
import found.Pnp69
import found.Pnp59

namespace Found.Owf4

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins Cfg run)
open Found.Pnp21 (Runs)
open Found.Pnp68 (Inside)
open Found.Pnp59 (inpR)
open Found.Owf1 (beqL count count_all pow2_pos not_double)

def outBit : List Bool -> Bool
  | [] => false
  | b :: _ => b

def selOL : Bool -> Option (List Bool) -> Option (List Bool) -> Option (List Bool)
  | true, a, _ => a
  | false, _, b => b

/-- The output of I on z if it has ended after t steps. -/
def resRM (I : List Ins) (t : Nat) (z : List Bool) : Option (List Bool) :=
  selOL (Nat.beq (run I t (Cfg.mk 0 (inpR z))).pc I.length) (some ((run I t (Cfg.mk 0 (inpR z))).regs 16)) none

def DecRM (D : List Ins) (e : PE) (L : List Bool -> Bool) : Prop :=
  forall x, Exists fun N => Exists fun y => N <= pe e x.length /\ Runs D N 0 (inpR x) D.length y /\
    Inside D N (Cfg.mk 0 (inpR x)) /\ outBit (y 16) = L x

def InPrm (L : List Bool -> Bool) : Prop := Exists fun D => Exists fun e => DecRM D e L

def InNPrm (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => Exists fun b : PE => InPrm V /\
    forall x, L x = true <-> Exists fun w : List Bool => w.length <= pe b x.length /\ V (Found.Pnp4.enc x w) = true

def CompRM (F : List Ins) (e : PE) (f : List Bool -> List Bool) : Prop :=
  forall x, Exists fun N => Exists fun y => N <= pe e x.length /\ Runs F N 0 (inpR x) F.length y /\
    Inside F N (Cfg.mk 0 (inpR x)) /\ y 16 = f x

def invOK (f : List Bool -> List Bool) (x : List Bool) : Option (List Bool) -> Bool
  | none => false
  | some y => beqL (f y) (f x)

def succRM (f : List Bool -> List Bool) (I : List Ins) (e : PE) (n : Nat) : Nat :=
  count (fun x => invOK f x (resRM I (pe e n) (f x))) (allBits n)

structure OneWayRM (f : List Bool -> List Bool) : Prop where
  easy : Exists fun F => Exists fun e => CompRM F e f
  hard : forall (I : List Ins) (e : PE), Exists fun n0 => forall n, n0 <= n ->
    succRM f I e n * (pe e n + 2) <= pow2 n

def SearchRM (f : List Bool -> List Bool) : Prop :=
  Exists fun I : List Ins => Exists fun e : PE => forall x, invOK f x (resRM I (pe e x.length) (f x)) = true

theorem owf_not_search_rm (f : List Bool -> List Bool) (ho : OneWayRM f) (hs : SearchRM f) : False :=
  match hs with
  | Exists.intro I (Exists.intro e he) =>
    match ho.hard I e with
    | Exists.intro n0 hn =>
      have hc : succRM f I e n0 = pow2 n0 :=
        count_all n0 (fun x => invOK f x (resRM I (pe e n0) (f x))) (fun x hx => by rw [hx.symm]; exact he x)
      have hb := hn n0 (Nat.le_refl n0)
      not_double (pow2 n0) (pe e n0) (pow2_pos n0) (by rw [hc] at hb; exact hb)

/-- Search-to-decision on the register machine (open lemma O5 for this model). -/
def S2DRM : Prop :=
  (forall L, InNPrm L -> InPrm L) ->
    forall f : List Bool -> List Bool, (Exists fun F => Exists fun e => CompRM F e f) -> SearchRM f

theorem owf_p_ne_np_rm (hs : S2DRM) (f : List Bool -> List Bool) (ho : OneWayRM f) :
    (forall L, InNPrm L -> InPrm L) -> False :=
  fun heq => owf_not_search_rm f ho (hs heq f ho.easy)

end Found.Owf4

#print axioms Found.Owf4.owf_not_search_rm
#print axioms Found.Owf4.owf_p_ne_np_rm
