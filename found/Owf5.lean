/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 5. found/Owf5 -- a pseudorandom generator with enough stretch makes the
  time-bounded description threshold hard to decide (the Kabanets--Cai direction, read off
  the chain; the worst-case shadow of the easy half of Liu--Pass 2020).

  Over the machine model with output (Pnp3.OM), with counts over all strings (Owf1, Owf2, Owf3):
    * KtD M U t k x: the decoder program U prints x from some description d of length k within
      t steps (time-bounded description complexity at most k, descriptions of one length);
    * PRGl M G k: G stretches seeds of length n to length n + k n, is computed in polynomial
      time, and every distinguisher has, for every polynomial e and all large n, advantage
      cntG / 2^n - cntU / 2^(n + k n) at most 1 / (e(n) + 2); prg_prgl: Owf3.PRG is PRGl with
      k n = 1;
    * kt_count: at most 2^k strings have a description of length k;
    * prg_kt_hard: if G is a PRGl, U prints every G s from a description of length |s| + c
      within t |s| steps (UnivLaw), and c + 2 <= k n for large n, then no program decides
      "KtD U (t n) (n + c) u" correctly for all u of length n + k n with a polynomial budget,
      for all large n.
  Proof: such a decider accepts every G s (cntG = 2^n) and at most 2^(n + c) strings of length
  n + k n (kt_count), so its advantage is at least 1 - 2^(n + c) / 2^(n + k n) >= 3/4.
  Relativizes (a bridge; PNP_MAP.md). ASCII forms only. CIC dependence: none.
-/
import found.Owf3

namespace Found.Owf5

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count count_all pow2_pos)
open Found.Owf2 (count_mono count_le_one image_count)
open Found.Owf3 (acc PRG count_ext_len)

/-- U prints x from a description of length k within t steps. -/
def KtD (M : OM) (U : M.Prog) (t k : Nat) (x : List Bool) : Prop :=
  Exists fun d : List Bool => d.length = k /\ M.run U t d = some x

def cntGl (M : OM) (G : List Bool -> List Bool) (D : M.Prog) (b : PE) (n : Nat) : Nat :=
  count (fun s => acc M D (pe b n) (G s)) (allBits n)

def cntUl (M : OM) (k : Nat -> Nat) (D : M.Prog) (b : PE) (n : Nat) : Nat :=
  count (acc M D (pe b n)) (allBits (n + k n))

structure PRGl (M : OM) (G : List Bool -> List Bool) (k : Nat -> Nat) : Prop where
  easy : Exists fun pf : M.Prog => Exists fun e : PE => forall x, M.run pf (pe e x.length) x = some (G x)
  stretch : forall s, (G s).length = s.length + k s.length
  fool : forall (D : M.Prog) (b e : PE), Exists fun n0 => forall n, n0 <= n ->
    (cntGl M G D b n * pow2 (k n)) * (pe e n + 2) <= cntUl M k D b n * (pe e n + 2) + pow2 (n + k n)

/-- U prints every output of G from a description c bits longer than the seed. -/
def UnivLaw (M : OM) (U : M.Prog) (t : Nat -> Nat) (c : Nat) (G : List Bool -> List Bool) : Prop :=
  forall s, KtD M U (t s.length) (s.length + c) (G s)

theorem mul_two' (x : Nat) : x * 2 = x + x := by
  show x * 1 + x = x + x
  rw [Nat.mul_one]

theorem prg_prgl (M : OM) (G : List Bool -> List Bool) (h : PRG M G) : PRGl M G (fun _ => 1) := by
  refine PRGl.mk h.easy h.stretch ?_
  intro D b e
  cases h.fool D b e with
  | intro n0 hn =>
    refine Exists.intro n0 (fun n hn0 => ?_)
    show (Found.Owf3.cntG M G D b n * 2) * (pe e n + 2) <= Found.Owf3.cntU M D b n * (pe e n + 2) + pow2 (n + 1)
    rw [mul_two']
    exact hn n hn0

theorem count_le_pow (g : List Bool -> Bool) (n : Nat) : count g (allBits n) <= pow2 n := by
  have h := count_mono g (fun _ => true) (fun _ _ => rfl) (allBits n)
  rw [count_all n (fun _ => true) (fun _ _ => rfl)] at h
  exact h

/-- Description of a string: the output of U on d, or the empty string. -/
def outOf : Option (List Bool) -> List Bool
  | none => []
  | some y => y

theorem beq_len {u : List Bool} {m : Nat} (h : Nat.beq u.length m = true) : u.length = m :=
  Nat.eq_of_beq_eq_true h

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := Found.Owf2.and_left h
theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := Found.Owf2.and_right h

/-- A Boolean test that, on strings of length m, only accepts strings with a description of
  length k, accepts at most 2^k of them. -/
theorem kt_count (M : OM) (U : M.Prog) (t k m : Nat) (g : List Bool -> Bool)
    (hg : forall u, u.length = m -> g u = true -> KtD M U t k u) :
    count g (allBits m) <= pow2 k := by
  let g' : List Bool -> Bool := fun u => g u && Nat.beq u.length m
  have e1 : count g (allBits m) = count g' (allBits m) := by
    refine count_ext_len m g g' (fun x hx => ?_)
    show g x = (g x && Nat.beq x.length m)
    rw [hx, Found.Owf3.beq_self, Found.Owf3.and_true']
  rw [e1]
  have hpre : forall u, g' u = true -> Exists fun d => d.length = k /\ outOf (M.run U t d) = u := by
    intro u hu
    cases hg u (beq_len (and_r hu)) (and_l hu) with
    | intro d hd =>
      refine Exists.intro d (And.intro hd.1 ?_)
      rw [hd.2]
      rfl
  exact Nat.le_trans (image_count (fun d => outOf (M.run U t d)) g' k (allBits m) (count_le_one m) hpre)
    (count_le_pow _ k)

theorem pow2_add (a : Nat) : forall b, pow2 (a + b) = pow2 a * pow2 b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show pow2 (a + b) + pow2 (a + b) = pow2 a * (pow2 b + pow2 b)
    rw [pow2_add a b, Nat.mul_add]

theorem pow2_mono (a : Nat) : forall b, a <= b -> pow2 a <= pow2 b
  | 0, h => by
    cases h
    exact Nat.le_refl _
  | b + 1, h => by
    cases Nat.lt_or_ge a (b + 1) with
    | inl hl =>
      have t := pow2_mono a b (Nat.le_of_lt_succ hl)
      exact Nat.le_trans t (Nat.le_add_right _ _)
    | inr hr =>
      have e : a = b + 1 := Nat.le_antisymm h hr
      rw [e]
      exact Nat.le_refl _

theorem four_le (X Y : Nat) (hX : 1 <= X) (h : X * 4 <= Y * 4 + X) (hY : Y * 4 <= X) : False := by
  have h1 : X * 4 <= X + X := Nat.le_trans h (Nat.add_le_add_right hY X)
  have h2 : X * 4 = (X + X) + (X + X) := by
    show X * 3 + X = (X + X) + (X + X)
    show (X * 2 + X) + X = _
    rw [mul_two', Nat.add_assoc (X + X) X X]
  rw [h2] at h1
  have h3 : X + X <= 0 := Found.Owf3.add_cancel_le (X + X) (X + X) 0 h1
  exact absurd (Nat.le_trans hX (Nat.le_trans (Nat.le_add_right X X) h3)) (Nat.not_succ_le_zero 0)

/-- A PRG with stretch at least c + 2 makes the description threshold hard to decide. -/
theorem prg_kt_hard (M : OM) (G : List Bool -> List Bool) (k : Nat -> Nat) (hp : PRGl M G k)
    (U : M.Prog) (t : Nat -> Nat) (c : Nat) (hu : UnivLaw M U t c G)
    (n1 : Nat) (hk : forall n, n1 <= n -> c + 2 <= k n)
    (A : M.Prog) (b : PE) (n0 : Nat)
    (hA : forall n, n0 <= n -> forall u, u.length = n + k n ->
      (acc M A (pe b n) u = true <-> KtD M U (t n) (n + c) u)) : False := by
  cases hp.fool A b (PE.c 2) with
  | intro n2 hn2 =>
    let n := n0 + n1 + n2
    have h0 : n0 <= n := Nat.le_trans (Nat.le_add_right n0 n1) (Nat.le_add_right _ n2)
    have h1 : n1 <= n := Nat.le_trans (Nat.le_add_left n1 n0) (Nat.le_add_right _ n2)
    have h2 : n2 <= n := Nat.le_add_left n2 _
    have hG : cntGl M G A b n = pow2 n := by
      refine count_all n _ (fun s hs => ?_)
      refine (hA n h0 (G s) ?_).2 ?_
      · rw [hp.stretch, hs]
      · have t := hu s
        rw [hs] at t
        exact t
    have hU : cntUl M k A b n <= pow2 (n + c) :=
      kt_count M U (t n) (n + c) (n + k n) _ (fun u hl ha => (hA n h0 u hl).1 ha)
    have hf := hn2 n h2
    rw [hG, ← pow2_add] at hf
    have hY : pow2 (n + c) * 4 <= pow2 (n + k n) := by
      have e : pow2 (n + c) * 4 = pow2 (n + c + 2) := by
        rw [pow2_add (n + c) 2]
        rfl
      rw [e]
      exact pow2_mono _ _ (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (hk n h1) n)
    exact four_le (pow2 (n + k n)) (pow2 (n + c)) (pow2_pos _)
      (Nat.le_trans hf (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hU) _)) hY

end Found.Owf5

#print axioms Found.Owf5.mul_two'
#print axioms Found.Owf5.prg_prgl
#print axioms Found.Owf5.count_le_pow
#print axioms Found.Owf5.beq_len
#print axioms Found.Owf5.and_l
#print axioms Found.Owf5.and_r
#print axioms Found.Owf5.kt_count
#print axioms Found.Owf5.pow2_add
#print axioms Found.Owf5.pow2_mono
#print axioms Found.Owf5.four_le
#print axioms Found.Owf5.prg_kt_hard
