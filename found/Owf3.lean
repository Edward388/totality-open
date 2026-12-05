/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 3. found/Owf3 -- a pseudorandom generator is a one-way function (the easy half
  of Hastad--Impagliazzo--Levin--Luby 1999, read off the chain).

  Over the machine model with output (Pnp3.OM), with counts over all strings (Owf1, Owf2):
    * PRG M G: G stretches by one bit, is computed in polynomial time, and every
      distinguisher D with budget b has, for every polynomial e and all large n, advantage
      (2 cntG - cntU) / 2^(n+1) at most 1 / (e(n) + 2), where cntG counts seeds s of length
      n with D (G s) = 1 and cntU counts strings u of length n + 1 with D u = 1;
    * DistLaw M G: for an inverter inv and budget e there is a program D that, on u, runs
      inv on u and outputs whether G maps the result to u (a law of the model: running one
      program, then G, then comparing);
    * prg_owf: a PRG (with DistLaw) is a one-way function in the sense of Owf1.OneWay2.
  Proof: the inversion distinguisher accepts G s exactly when inv inverts s, so cntG is the
  inverter's success S; every u it accepts has a seed of length n (stretch), so cntU <= S
  (Owf2.image_count); the advantage bound then gives S (e(n) + 2) <= 2^n.
  Relativizes (a bridge; PNP_MAP.md). ASCII forms only. CIC dependence: none.
-/
import found.Owf2
import found.Pnp20

namespace Found.Owf3

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (mapC allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (beqL count count_app count_mapC succN inverts invOut OneWay2)
open Found.Owf2 (bv beqL_eq count_le_one image_count)

def bitOut : Option (List Bool) -> Bool
  | none => false
  | some [] => false
  | some (b :: _) => b

def acc (M : OM) (D : M.Prog) (t : Nat) (u : List Bool) : Bool := bitOut (M.run D t u)

def cntG (M : OM) (G : List Bool -> List Bool) (D : M.Prog) (b : PE) (n : Nat) : Nat :=
  count (fun s => acc M D (pe b n) (G s)) (allBits n)

def cntU (M : OM) (D : M.Prog) (b : PE) (n : Nat) : Nat :=
  count (acc M D (pe b n)) (allBits (n + 1))

structure PRG (M : OM) (G : List Bool -> List Bool) : Prop where
  easy : Exists fun pf : M.Prog => Exists fun e : PE => forall x, M.run pf (pe e x.length) x = some (G x)
  stretch : forall s, (G s).length = s.length + 1
  fool : forall (D : M.Prog) (b e : PE), Exists fun n0 => forall n, n0 <= n ->
    (cntG M G D b n + cntG M G D b n) * (pe e n + 2) <= cntU M D b n * (pe e n + 2) + pow2 (n + 1)

/-- Output of the inversion test on u. -/
def outHit (G : List Bool -> List Bool) (u : List Bool) : Option (List Bool) -> Bool
  | none => false
  | some y => beqL (G y) u

def DistLaw (M : OM) (G : List Bool -> List Bool) : Prop :=
  forall (inv : M.Prog) (e : PE), Exists fun D : M.Prog =>
    forall n u, acc M D (pe e n) u = outHit G u (M.run inv (pe e n) u)

/-! ## Counting helpers -/

theorem count_ext (f g : List Bool -> Bool) (h : forall x, f x = g x) : forall A, count f A = count g A := by
  intro A
  induction A with
  | nil => rfl
  | cons x A ih =>
    show count f A + bv (f x) = count g A + bv (g x)
    rw [ih, h x]

theorem count_ext_len : forall m (f g : List Bool -> Bool), (forall x, x.length = m -> f x = g x) ->
    count f (allBits m) = count g (allBits m) := by
  intro m
  induction m with
  | zero =>
    intro f g h
    show 0 + bv (f []) = 0 + bv (g [])
    rw [h [] rfl]
  | succ m ih =>
    intro f g h
    show count f (mapC false (allBits m) ++ mapC true (allBits m)) =
      count g (mapC false (allBits m) ++ mapC true (allBits m))
    rw [count_app, count_app, count_mapC, count_mapC, count_mapC, count_mapC]
    rw [ih (fun x => f (false :: x)) (fun x => g (false :: x)) (fun x hx => h (false :: x) (congrArg Nat.succ hx))]
    rw [ih (fun x => f (true :: x)) (fun x => g (true :: x)) (fun x hx => h (true :: x) (congrArg Nat.succ hx))]

theorem add_cancel_le : forall a b c : Nat, a + b <= a + c -> b <= c := by
  intro a
  induction a with
  | zero => intro b c h; rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih =>
    intro b c h
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih b c (Nat.le_of_succ_le_succ h)

theorem half_le : forall a b : Nat, a + a <= b + b -> a <= b := by
  intro a
  induction a with
  | zero => intro b _; exact Nat.zero_le b
  | succ a ih =>
    intro b h
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ b =>
      have h1 : a + 1 + a <= b + 1 + b := Nat.le_of_succ_le_succ h
      rw [Nat.succ_add, Nat.succ_add] at h1
      exact Nat.succ_le_succ (ih b (Nat.le_of_succ_le_succ h1))

theorem add_mul' (a b : Nat) : forall X, (a + b) * X = a * X + b * X := by
  intro X
  induction X with
  | zero => rfl
  | succ X ih =>
    show (a + b) * X + (a + b) = (a * X + a) + (b * X + b)
    rw [ih, Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (b * X) a b]

theorem beq_self (n : Nat) : Nat.beq n n = true := Found.Pnp20.beq_refl' n

theorem and_true' (a : Bool) : (a && true) = a := by
  cases a with
  | false => rfl
  | true => rfl

/-! ## PRG => OWF -/

/-- Twice the bound plus two: pe (e2 e) n + 2 = (pe e n + 2) + (pe e n + 2). -/
def e2 (e : PE) : PE := .add (.add e (.c 2)) e

theorem prg_owf (M : OM) (G : List Bool -> List Bool) (hp : PRG M G) (hl : DistLaw M G) : OneWay2 M G := by
  refine OneWay2.mk hp.easy ?_
  intro inv e
  cases hl inv e with
  | intro D hD =>
    cases hp.fool D e (e2 e) with
    | intro n0 hn =>
      refine Exists.intro n0 (fun n hn0 => ?_)
      have hG : cntG M G D e n = succN M G inv e n := by
        refine count_ext _ _ (fun s => ?_) (allBits n)
        show acc M D (pe e n) (G s) = invOut G s (M.run inv (pe e n) (G s))
        rw [hD n (G s)]
        cases M.run inv (pe e n) (G s) with
        | none => rfl
        | some y => rfl
      have hU : cntU M D e n <= succN M G inv e n := by
        have h1 : cntU M D e n =
            count (fun u => acc M D (pe e n) u && Nat.beq u.length (n + 1)) (allBits (n + 1)) :=
          count_ext_len (n + 1) _ _ (fun x hx => by rw [hx, beq_self, and_true'])
        have h2 := image_count G (fun u => acc M D (pe e n) u && Nat.beq u.length (n + 1)) n (allBits (n + 1))
          (fun v => count_le_one (n + 1) v)
          (fun u hu => by
            have ha := Found.Owf2.and_left hu
            have hlen : u.length = n + 1 := Found.Pnp2.beq_eq _ _ (Found.Owf2.and_right hu)
            rw [hD n u] at ha
            cases hr : M.run inv (pe e n) u with
            | none =>
              rw [hr] at ha
              exact Bool.noConfusion ha
            | some y =>
              rw [hr] at ha
              have hy : G y = u := beqL_eq (G y) u ha
              refine Exists.intro y (And.intro ?_ hy)
              have hs := hp.stretch y
              rw [hy, hlen] at hs
              exact (Nat.succ.inj hs).symm)
        have h3 : count (fun s => acc M D (pe e n) (G s) && Nat.beq (G s).length (n + 1)) (allBits n) =
            cntG M G D e n :=
          count_ext_len n _ _ (fun x hx => by rw [hp.stretch x, hx, beq_self, and_true'])
        rw [h1]
        exact Nat.le_trans h2 (Nat.le_of_eq (h3.trans hG))
      have hb := hn n hn0
      rw [hG] at hb
      have hb2 : (succN M G inv e n + succN M G inv e n) * (pe (e2 e) n + 2) <=
          succN M G inv e n * (pe (e2 e) n + 2) + pow2 (n + 1) :=
        Nat.le_trans hb (Nat.add_le_add_right (Nat.mul_le_mul hU (Nat.le_refl _)) _)
      rw [add_mul'] at hb2
      have hc := add_cancel_le _ _ _ hb2
      have hx : succN M G inv e n * (pe (e2 e) n + 2) =
          succN M G inv e n * (pe e n + 2) + succN M G inv e n * (pe e n + 2) := by
        show succN M G inv e n * ((pe e n + 2) + (pe e n + 2)) = _
        rw [Nat.left_distrib]
      rw [hx] at hc
      exact half_le _ (pow2 n) hc

end Found.Owf3

#print axioms Found.Owf3.count_ext
#print axioms Found.Owf3.count_ext_len
#print axioms Found.Owf3.add_cancel_le
#print axioms Found.Owf3.half_le
#print axioms Found.Owf3.add_mul'
#print axioms Found.Owf3.beq_self
#print axioms Found.Owf3.and_true'
#print axioms Found.Owf3.prg_owf
