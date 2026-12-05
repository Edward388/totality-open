/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 7. found/Owf7 -- mild average-case hardness of the time-bounded description
  threshold gives a weakly one-way level function (the Liu--Pass converse, counting form).

  Over the machine model with output (Pnp3.OM), decoder U with time T n, threshold theta n:
    * hasD M U T k x: x has a description of length k (searched over all strings of length k);
    * invOK: an inverter inv, given the level k and an output y (through an encoding encK),
      answers a string p of length k that U maps to y;
    * DecLaw: for every inverter there is a program that accepts x exactly when the inverter
      gives a checked description at some level k <= theta n (a law of the model: a loop over
      the levels, one run of inv and one run of U per level, a comparison);
    * dec_correct: on every x that is not bad (bad at level k: x has a description of length k
      but the inverter fails on (k, x)) that program decides the threshold
      "some description of length k <= theta n";
    * lp_converse: if every program with a polynomial budget errs on at least 2^n / (q n + 1)
      strings of length n for all large n (MildHard), then every inverter fails, for all large
      n, on at least 2^n / (q n + 1) inputs (k, d), k <= theta n, d of length k (Owf6.bad_bound
      with J = 0): the level function (k, d) -> (k, out d) is weakly one-way, out of at most
      2^(theta n + 1) inputs.
  Relativizes (a bridge; PNP_MAP.md). ASCII forms only. CIC dependence: none.
-/
import found.Owf6

namespace Found.Owf7

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_complete allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (beqL count)
open Found.Owf2 (bv beqL_refl beqL_eq count_mono)
open Found.Owf3 (acc)
open Found.Owf5 (outOf)
open Found.Owf6 (sumI anyK bad_bound)

def anyL (f : List Bool -> Bool) : List (List Bool) -> Bool
  | [] => false
  | p :: ps => f p || anyL f ps

theorem anyL_of (f : List Bool -> Bool) (p : List Bool) (hp : f p = true) : forall A, InL p A -> anyL f A = true
  | [], h => absurd h id
  | q :: A, h => by
    cases h with
    | inl e =>
      show (f q || anyL f A) = true
      rw [← e, hp]
      rfl
    | inr h' =>
      show (f q || anyL f A) = true
      rw [anyL_of f p hp A h']
      cases f q with
      | false => rfl
      | true => rfl

theorem anyL_true (f : List Bool -> Bool) : forall A, anyL f A = true -> Exists fun p => InL p A /\ f p = true
  | [], h => Bool.noConfusion h
  | q :: A, h => by
    cases e : f q with
    | true => exact Exists.intro q (And.intro (Or.inl rfl) e)
    | false =>
      have h' : anyL f A = true := by
        have t : (f q || anyL f A) = true := h
        rw [e] at t
        exact t
      cases anyL_true f A h' with
      | intro p hp => exact Exists.intro p (And.intro (Or.inr hp.1) hp.2)

section
variable (M : OM) (U : M.Prog)

/-- What U prints from d within t steps (the empty string if it does not end). -/
def outT (t : Nat) (d : List Bool) : List Bool := outOf (M.run U t d)

def hasD (t k : Nat) (x : List Bool) : Bool := anyL (fun p => beqL (outT M U t p) x) (allBits k)

def okAns (t k : Nat) (y : List Bool) : Option (List Bool) -> Bool
  | none => false
  | some p => Nat.beq p.length k && beqL (outT M U t p) y

def invOK (t : Nat) (inv : M.Prog) (tb : Nat) (encK : Nat -> List Bool -> List Bool) (k : Nat) (y : List Bool) : Bool :=
  okAns M U t k y (M.run inv tb (encK k y))

def badL (t : Nat) (inv : M.Prog) (tb : Nat) (encK : Nat -> List Bool -> List Bool) (k : Nat) (x : List Bool) : Bool :=
  hasD M U t k x && !(invOK M U t inv tb encK k x)

theorem ok_has (t : Nat) (k : Nat) (y : List Bool) : forall r : Option (List Bool), okAns M U t k y r = true -> hasD M U t k y = true
  | none, h => Bool.noConfusion h
  | some p, h => by
    have h1 : Nat.beq p.length k = true := Found.Owf2.and_left h
    have h2 : beqL (outT M U t p) y = true := Found.Owf2.and_right h
    have hl : p.length = k := Nat.eq_of_beq_eq_true h1
    have hin := allBits_complete p
    rw [hl] at hin
    exact anyL_of _ p h2 _ hin

theorem has_pre (t k : Nat) (x : List Bool) (h : hasD M U t k x = true) :
    Exists fun p => p.length = k /\ outT M U t p = x := by
  cases anyL_true _ _ h with
  | intro p hp => exact Exists.intro p (And.intro (allBits_len k p hp.1) (beqL_eq _ _ hp.2))

theorem or_false_l {a b : Bool} (h : (a || b) = false) : a = false := by
  cases a with
  | false => rfl
  | true => exact Bool.noConfusion h

theorem or_false_r {a b : Bool} (h : (a || b) = false) : b = false := by
  cases a with
  | false => exact h
  | true => exact Bool.noConfusion h

/-- Off the bad strings the inverter decides the threshold. -/
theorem dec_correct (t : Nat) (inv : M.Prog) (tb : Nat) (encK : Nat -> List Bool -> List Bool) (x : List Bool) :
    forall K, anyK (badL M U t inv tb encK) x K = false ->
      anyK (invOK M U t inv tb encK) x K = anyK (hasD M U t) x K
  | 0, _ => rfl
  | K + 1, h => by
    have ih := dec_correct t inv tb encK x K (or_false_l h)
    have hb : (hasD M U t K x && !(invOK M U t inv tb encK K x)) = false := or_false_r h
    show (anyK (invOK M U t inv tb encK) x K || invOK M U t inv tb encK K x) =
      (anyK (hasD M U t) x K || hasD M U t K x)
    rw [ih]
    cases e : invOK M U t inv tb encK K x with
    | true =>
      rw [ok_has M U t K x _ e]
    | false =>
      rw [e] at hb
      have hd : hasD M U t K x = false := by
        cases e2 : hasD M U t K x with
        | false => rfl
        | true => rw [e2] at hb; exact Bool.noConfusion hb
      rw [hd]

/-- Exclusive or, all cases written. -/
def xb : Bool -> Bool -> Bool
  | true, true => false
  | false, false => false
  | true, false => true
  | false, true => true

theorem xb_self (a : Bool) : xb a a = false := by
  cases a with
  | true => rfl
  | false => rfl

end

/-- For every inverter, a program accepting exactly the strings with a checked description at
  some level k <= theta n. -/
def DecLaw (M : OM) (U : M.Prog) (T theta : Nat -> Nat) (encK : Nat -> List Bool -> List Bool) : Prop :=
  forall (inv : M.Prog) (ib : PE), Exists fun D : M.Prog => Exists fun bD : PE =>
    forall n x, x.length = n -> acc M D (pe bD n) x = anyK (invOK M U (T n) inv (pe ib n) encK) x (theta n + 1)

/-- Every polynomial-budget program errs on at least 2^n / (q n + 1) strings of length n. -/
def MildHard (M : OM) (U : M.Prog) (T theta : Nat -> Nat) (q : PE) : Prop :=
  forall (D : M.Prog) (bD : PE), Exists fun n0 => forall n, n0 <= n ->
    pow2 n <= count (fun x => xb (acc M D (pe bD n) x) (anyK (hasD M U (T n)) x (theta n + 1))) (allBits n) *
      (pe q n + 1)

/-- Failing inputs (k, d), k <= theta n, d of length k. -/
def fails (M : OM) (U : M.Prog) (T theta : Nat -> Nat) (encK : Nat -> List Bool -> List Bool) (inv : M.Prog) (ib : PE)
    (n : Nat) : Nat :=
  sumI (fun k => count (fun d => !(invOK M U (T n) inv (pe ib n) encK k (outT M U (T n) (List.take k d))))
    (allBits (k + 0))) (theta n + 1)

theorem sumI_mono (f g : Nat -> Nat) (h : forall k, f k <= g k) : forall K, sumI f K <= sumI g K
  | 0 => Nat.le_refl 0
  | K + 1 => Nat.add_le_add (sumI_mono f g h K) (h K)

/-- The Liu--Pass converse in counting form. -/
theorem lp_converse (M : OM) (U : M.Prog) (T theta : Nat -> Nat) (encK : Nat -> List Bool -> List Bool) (q : PE)
    (hd : DecLaw M U T theta encK) (hh : MildHard M U T theta q) (inv : M.Prog) (ib : PE) :
    Exists fun n0 => forall n, n0 <= n -> pow2 n <= fails M U T theta encK inv ib n * (pe q n + 1) := by
  cases hd inv ib with
  | intro D hD =>
    cases hD with
    | intro bD hD =>
      cases hh D bD with
      | intro n0 hn =>
        refine Exists.intro n0 (fun n hn0 => Nat.le_trans (hn n hn0) (Nat.mul_le_mul_right _ ?_))
        let bad := badL M U (T n) inv (pe ib n) encK
        have herr : count (fun x => xb (acc M D (pe bD n) x) (anyK (hasD M U (T n)) x (theta n + 1))) (allBits n) =
            count (fun x => xb (acc M D (pe bD n) x) (anyK (hasD M U (T n)) x (theta n + 1)) && Nat.beq x.length n)
              (allBits n) :=
          Found.Owf3.count_ext_len n _ _ (fun x hx => by
            show _ = (_ && Nat.beq x.length n)
            rw [hx, Found.Owf3.beq_self, Found.Owf3.and_true'])
        rw [herr]
        have h1 : count (fun x => xb (acc M D (pe bD n) x) (anyK (hasD M U (T n)) x (theta n + 1)) && Nat.beq x.length n)
            (allBits n) <= count (fun x => anyK bad x (theta n + 1)) (allBits n) := by
          refine count_mono _ _ (fun x hx => ?_) (allBits n)
          have hl : x.length = n := Nat.eq_of_beq_eq_true (Found.Owf2.and_right hx)
          have he := Found.Owf2.and_left hx
          cases eb : anyK bad x (theta n + 1) with
          | true => rfl
          | false =>
            rw [hD n x hl, dec_correct M U (T n) inv (pe ib n) encK x (theta n + 1) eb, xb_self] at he
            exact Bool.noConfusion he
        refine Nat.le_trans h1 ?_
        have h2 := bad_bound (outT M U (T n)) bad n 0 (fun k x hx => has_pre M U (T n) k x (Found.Owf2.and_left hx))
          (theta n + 1)
        rw [show pow2 0 = 1 from rfl, Nat.mul_one] at h2
        refine Nat.le_trans h2 (sumI_mono _ _ (fun k => count_mono _ _ (fun d hdk => ?_) _) _)
        exact Found.Owf2.and_right hdk

end Found.Owf7

#print axioms Found.Owf7.anyL_of
#print axioms Found.Owf7.anyL_true
#print axioms Found.Owf7.ok_has
#print axioms Found.Owf7.has_pre
#print axioms Found.Owf7.or_false_l
#print axioms Found.Owf7.or_false_r
#print axioms Found.Owf7.dec_correct
#print axioms Found.Owf7.xb_self
#print axioms Found.Owf7.sumI_mono
#print axioms Found.Owf7.lp_converse
