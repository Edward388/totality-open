/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 3. found/Pnp3 -- polynomial-time reductions (structure side).

  Tool results (they relativize, so they are tools only; PNP_MAP.md):
    * polynomial expressions as trees; evaluation is monotone and closed under
      substitution (so polynomial bounds compose without exponent arithmetic);
    * a machine model with output (the tool missing in piece 1): runs with a step budget,
      monotone in the budget, output no longer than budget plus input, and sequential
      composition adding budgets -- any model of the Church-Turing line is one value;
    * composition of polynomial-time maps is polynomial-time;
    * reductions are transitive, and P is closed under reductions.
  Written with ASCII forms only. CIC dependence: none.
-/

namespace Found.Pnp3

/-! ## Polynomial expressions -/

inductive PE where
  | x : PE
  | c : Nat -> PE
  | add : PE -> PE -> PE
  | mul : PE -> PE -> PE

def pe : PE -> Nat -> Nat
  | .x, n => n
  | .c k, _ => k
  | .add a b, n => pe a n + pe b n
  | .mul a b, n => pe a n * pe b n

/-- Substitute f for the variable. -/
def comp : PE -> PE -> PE
  | .x, f => f
  | .c k, _ => .c k
  | .add a b, f => .add (comp a f) (comp b f)
  | .mul a b, f => .mul (comp a f) (comp b f)

theorem pe_comp (f : PE) (n : Nat) : forall e : PE, pe (comp e f) n = pe e (pe f n) := by
  intro e
  induction e with
  | x => rfl
  | c k => rfl
  | add a b iha ihb =>
    show pe (comp a f) n + pe (comp b f) n = pe a (pe f n) + pe b (pe f n)
    rw [iha, ihb]
  | mul a b iha ihb =>
    show pe (comp a f) n * pe (comp b f) n = pe a (pe f n) * pe b (pe f n)
    rw [iha, ihb]

theorem pe_mono (m n : Nat) (h : m <= n) : forall e : PE, pe e m <= pe e n := by
  intro e
  induction e with
  | x => exact h
  | c k => exact Nat.le_refl k
  | add a b iha ihb => exact Nat.add_le_add iha ihb
  | mul a b iha ihb => exact Nat.mul_le_mul iha ihb

/-! ## A machine model with output -/

structure OM where
  Prog : Type
  run : Prog -> Nat -> List Bool -> Option (List Bool)
  seq : Prog -> Prog -> Prog
  fuel_mono : forall p t t' x y, run p t x = some y -> t <= t' -> run p t' x = some y
  out_le : forall p t x y, run p t x = some y -> y.length <= t + x.length
  seq_run : forall p q t s x y z, run p t x = some y -> run q s y = some z ->
    run (seq p q) (t + s) x = some z

variable (M : OM)

/-- Program p computes f within the polynomial e of the input length. -/
def Computes (p : M.Prog) (e : PE) (f : List Bool -> List Bool) : Prop :=
  forall x, M.run p (pe e x.length) x = some (f x)

/-- The bound of a composition: e(n) + e'(e(n) + n). -/
def compBound (e e' : PE) : PE := .add e (comp e' (.add e .x))

theorem comp_computes (p q : M.Prog) (e e' : PE) (f g : List Bool -> List Bool)
    (hp : Computes M p e f) (hq : Computes M q e' g) :
    Computes M (M.seq p q) (compBound e e') (fun x => g (f x)) := by
  intro x
  have h1 : M.run p (pe e x.length) x = some (f x) := hp x
  have hl : (f x).length <= pe e x.length + x.length := M.out_le p _ x (f x) h1
  have h2 : M.run q (pe e' (pe e x.length + x.length)) (f x) = some (g (f x)) :=
    M.fuel_mono q _ _ (f x) (g (f x)) (hq (f x)) (pe_mono _ _ hl e')
  have h3 := M.seq_run p q _ _ x (f x) (g (f x)) h1 h2
  show M.run (M.seq p q) (pe e x.length + pe (comp e' (.add e .x)) x.length) x = some (g (f x))
  rw [pe_comp]
  exact h3

/-! ## Reductions -/

/-- L reduces to L' in polynomial time. -/
def Red (L L' : List Bool -> Bool) : Prop :=
  Exists fun p : M.Prog => Exists fun e : PE => Exists fun r : List Bool -> List Bool =>
    Computes M p e r /\ forall x, L x = L' (r x)

/-- L is decided in polynomial time (the output is the one-bit list [L x]). -/
def InPo (L : List Bool -> Bool) : Prop :=
  Exists fun p : M.Prog => Exists fun e : PE => Computes M p e (fun x => [L x])

theorem red_trans (L1 L2 L3 : List Bool -> Bool) (h12 : Red M L1 L2) (h23 : Red M L2 L3) :
    Red M L1 L3 :=
  Exists.elim h12 fun p hp => Exists.elim hp fun e he => Exists.elim he fun r hr =>
  Exists.elim h23 fun q hq => Exists.elim hq fun e' he' => Exists.elim he' fun r' hr' =>
    Exists.intro (M.seq p q) (Exists.intro (compBound e e') (Exists.intro (fun x => r' (r x))
      (And.intro (comp_computes M p q e e' r r' hr.1 hr'.1)
        (fun x => (hr.2 x).trans (hr'.2 (r x))))))

theorem red_P (L L' : List Bool -> Bool) (hr : Red M L L') (hP : InPo M L') : InPo M L :=
  Exists.elim hr fun p hp => Exists.elim hp fun e he => Exists.elim he fun r hr' =>
  Exists.elim hP fun q hq => Exists.elim hq fun e' he' =>
    Exists.intro (M.seq p q) (Exists.intro (compBound e e') (fun x =>
      Eq.symm (Eq.trans (congrArg (fun b => some [b]) (hr'.2 x))
        (comp_computes M p q e e' r (fun y => [L' y]) hr'.1 he' x).symm)))

theorem red_refl (L : List Bool -> Bool) (p : M.Prog) (e : PE)
    (hid : Computes M p e (fun x => x)) : Red M L L :=
  Exists.intro p (Exists.intro e (Exists.intro (fun x => x) (And.intro hid (fun _ => rfl))))

end Found.Pnp3

#print axioms Found.Pnp3.pe_comp
#print axioms Found.Pnp3.pe_mono
#print axioms Found.Pnp3.comp_computes
#print axioms Found.Pnp3.red_trans
#print axioms Found.Pnp3.red_P
#print axioms Found.Pnp3.red_refl
