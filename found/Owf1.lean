/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 1. found/Owf1 -- one-way functions: the T329 definition is degenerate; a
  definition with the success counted from runs; one-way functions make inversion a hard
  search problem; with search-to-decision, one-way functions give P /= NP.

  RootComp.OneWay (T329) takes the success count succ as a free argument. Choosing
  succ = (0, 1) satisfies its hardness clause for every function with polynomially bounded
  output, so that definition carries no hardness (t329_degenerate). Here, over the machine
  model with output (Pnp3.OM), the success of an inverter inv with budget e on length n is
  counted over all 2^n inputs (succN), and
    * OneWay2 M f: f is computed within a polynomial e; for every inverter and every
      polynomial e, from some length on, succN * (e(n) + 2) <= 2^n (success below 1/(e+2));
    * SearchEasy M f: some inverter finds a preimage of f x for every x in polynomial time;
    * count_all: a test true on all lists of length n counts 2^n of them;
    * owf_not_search: a one-way function has no polynomial-time inverter;
    * owf_p_ne_np: if equality of P and NP makes every polynomial-time function invertible
      (search-to-decision, the hypothesis S2D: open as a law of a concrete model,
      OPEN_LEMMAS_PNP O5), then a one-way function gives an NP language outside P
      (in the form: NP is not inside P).
  Relativizes (a bridge; PNP_MAP.md). ASCII forms only. CIC dependence: none.
-/
import found.Pnp4
import found.Pnp9
import found.RootComp

namespace Found.Owf1

open Found.Pnp3 (OM PE pe InPo)
open Found.Pnp4 (InNPo)
open Found.Pnp8 (mapC allBits)
open Found.Pnp9 (pow2)

/-! ## The T329 definition is degenerate -/

theorem t329_degenerate (M : Found.RootComp.Machine) (f : List Bool -> List Bool)
    (easy : Exists fun c => Exists fun k => forall x, (f x).length <= Found.RootComp.pbound c k x.length) :
    Found.RootComp.OneWay M f (fun _ _ => (0, 1)) :=
  Found.RootComp.OneWay.mk easy (fun _ c k => Exists.intro 0 (fun n _ => by
    show 0 * Found.RootComp.pbound c k n <= 1
    rw [Nat.zero_mul]
    exact Nat.zero_le 1))

/-- Even the identity is "one-way" in the T329 sense. -/
theorem t329_identity (M : Found.RootComp.Machine) : Found.RootComp.OneWay M (fun x => x) (fun _ _ => (0, 1)) :=
  t329_degenerate M _ (Exists.intro 1 (Exists.intro 1 (fun x => by
    show x.length <= 1 * (1 * x.length) + 1
    rw [Nat.one_mul, Nat.one_mul]
    exact Nat.le_succ _)))

/-! ## Success counted from runs -/

def beqL : List Bool -> List Bool -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: l, b :: m => (a == b) && beqL l m

def count (g : List Bool -> Bool) : List (List Bool) -> Nat
  | [] => 0
  | x :: xs => count g xs + (match g x with | true => 1 | false => 0)

def invOut (f : List Bool -> List Bool) (x : List Bool) : Option (List Bool) -> Bool
  | none => false
  | some y => beqL (f y) (f x)

/-- inv, run within budget t on f x, returns a preimage of f x. -/
def inverts (M : OM) (f : List Bool -> List Bool) (inv : M.Prog) (t : Nat) (x : List Bool) : Bool :=
  invOut f x (M.run inv t (f x))

def succN (M : OM) (f : List Bool -> List Bool) (inv : M.Prog) (e : PE) (n : Nat) : Nat :=
  count (inverts M f inv (pe e n)) (allBits n)

structure OneWay2 (M : OM) (f : List Bool -> List Bool) : Prop where
  easy : Exists fun pf : M.Prog => Exists fun e : PE => forall x, M.run pf (pe e x.length) x = some (f x)
  hard : forall (inv : M.Prog) (e : PE), Exists fun n0 => forall n, n0 <= n ->
    succN M f inv e n * (pe e n + 2) <= pow2 n

def SearchEasy (M : OM) (f : List Bool -> List Bool) : Prop :=
  Exists fun inv : M.Prog => Exists fun e : PE => forall x, inverts M f inv (pe e x.length) x = true

/-! ## Counting -/

theorem count_app (g : List Bool -> Bool) (ys : List (List Bool)) :
    forall xs, count g (xs ++ ys) = count g xs + count g ys := by
  intro xs
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    show count g (xs ++ ys) + _ = count g xs + _ + count g ys
    rw [ih, Nat.add_right_comm]

theorem count_mapC (g : List Bool -> Bool) (b : Bool) :
    forall xs, count g (mapC b xs) = count (fun x => g (b :: x)) xs := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show count g (mapC b xs) + _ = count (fun x => g (b :: x)) xs + _
    rw [ih]

theorem count_all : forall n (g : List Bool -> Bool), (forall x, x.length = n -> g x = true) ->
    count g (allBits n) = pow2 n := by
  intro n
  induction n with
  | zero =>
    intro g h
    show 0 + (match g [] with | true => 1 | false => 0) = 1
    rw [h [] rfl]
    rfl
  | succ n ih =>
    intro g h
    show count g (mapC false (allBits n) ++ mapC true (allBits n)) = pow2 n + pow2 n
    rw [count_app, count_mapC, count_mapC]
    rw [ih (fun x => g (false :: x)) (fun x hx => h (false :: x) (congrArg Nat.succ hx))]
    rw [ih (fun x => g (true :: x)) (fun x hx => h (true :: x) (congrArg Nat.succ hx))]

theorem pow2_pos : forall n, 1 <= pow2 n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem not_double (P Y : Nat) (hP : 1 <= P) (h : P * (Y + 2) <= P) : False := by
  have h1 : P + P <= P * (Y + 2) := Nat.add_le_add_right (Nat.le_add_left P (P * Y)) P
  have h2 : P + 1 <= P + P := Nat.add_le_add_left hP P
  exact Nat.not_succ_le_self P (Nat.le_trans h2 (Nat.le_trans h1 h))

/-! ## One-way functions against search -/

theorem owf_not_search (M : OM) (f : List Bool -> List Bool) (ho : OneWay2 M f) (hs : SearchEasy M f) : False :=
  match hs with
  | Exists.intro inv (Exists.intro e he) =>
    match ho.hard inv e with
    | Exists.intro n0 hn =>
      have hc : succN M f inv e n0 = pow2 n0 :=
        count_all n0 (inverts M f inv (pe e n0)) (fun x hx => by rw [hx.symm]; exact he x)
      have hb := hn n0 (Nat.le_refl n0)
      not_double (pow2 n0) (pe e n0) (pow2_pos n0) (by rw [hc] at hb; exact hb)

/-- Search-to-decision as a law: if NP is inside P, every function computed in polynomial
time is polynomial-time invertible (open for a concrete model: OPEN_LEMMAS_PNP O5). -/
def S2D (M : OM) : Prop :=
  (forall L, InNPo M L -> InPo M L) ->
    forall f : List Bool -> List Bool,
      (Exists fun pf : M.Prog => Exists fun e : PE => forall x, M.run pf (pe e x.length) x = some (f x)) ->
      SearchEasy M f

theorem owf_p_ne_np (M : OM) (hs : S2D M) (f : List Bool -> List Bool) (ho : OneWay2 M f) :
    (forall L, InNPo M L -> InPo M L) -> False :=
  fun heq => owf_not_search M f ho (hs heq f ho.easy)

end Found.Owf1

#print axioms Found.Owf1.t329_degenerate
#print axioms Found.Owf1.t329_identity
#print axioms Found.Owf1.count_app
#print axioms Found.Owf1.count_mapC
#print axioms Found.Owf1.count_all
#print axioms Found.Owf1.pow2_pos
#print axioms Found.Owf1.not_double
#print axioms Found.Owf1.owf_not_search
#print axioms Found.Owf1.owf_p_ne_np
