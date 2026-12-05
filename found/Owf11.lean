/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 11. found/Owf11 -- a one-bit generator secure against programs with advice makes
  the time-bounded description threshold hard (Owf10 stretch + the Owf5 count).

    * Gk_len: the iterated generator Gk G j s has length j;
    * IgnoreLaw: every program A has a program D that reads encA a u and answers as A on u
      (a law of the model: drop the advice);
    * UnivLawL: the decoder U prints Gk G (L n) s from a description of length n + c within
      t n steps (n = |s|);
    * prga_kt_hard: with PRGa, HybLaw, IgnoreLaw, UnivLawL and n + c + 2 <= L n for large n,
      no program decides "KtD U (t n) (n + c) u" for all u of length L n with a polynomial
      budget, for all large n.
  Proof: stretch_prg (Owf10) with e = 2 for the advice-ignoring D: the decider accepts every
  stretched output (2^n seeds) and at most 2^(n + c) strings of length L n (Owf5.kt_count), so
  2^n 2^l 4 <= 2^(n + c) 2^n 4 + 2^(n + l) <= 2 2^(n + l), impossible.
  Relativizes (a bridge; PNP_MAP.md). ASCII forms only. CIC dependence: none.
-/
import found.Owf10

namespace Found.Owf11

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count count_all pow2_pos)
open Found.Owf3 (acc count_ext)
open Found.Owf5 (KtD kt_count pow2_add pow2_mono four_le)
open Found.Owf9 (Gk PRGa HybLaw)
open Found.Owf10 (stretch_prg mul_assoc' mul_comm')

theorem Gk_len (G : List Bool -> List Bool) : forall j s, (Gk G j s).length = j
  | 0, _ => rfl
  | j + 1, _ => congrArg Nat.succ (Gk_len G j _)

def IgnoreLaw (M : OM) (encA : List Bool -> List Bool -> List Bool) : Prop :=
  forall (A : M.Prog) (b : PE), Exists fun D : M.Prog => Exists fun b' : PE =>
    forall n a u, acc M D (pe b' n) (encA a u) = acc M A (pe b n) u

def UnivLawL (M : OM) (U : M.Prog) (t : Nat -> Nat) (c : Nat) (G : List Bool -> List Bool) (L : PE) : Prop :=
  forall s, KtD M U (t s.length) (s.length + c) (Gk G (pe L s.length) s)

theorem prga_kt_hard (M : OM) (encA encR : List Bool -> List Bool -> List Bool) (G : List Bool -> List Bool)
    (hp : PRGa M encA G) (hh : HybLaw M encA G encR) (hi : IgnoreLaw M encA)
    (L : PE) (U : M.Prog) (t : Nat -> Nat) (c : Nat) (hu : UnivLawL M U t c G L)
    (n1 : Nat) (hL : forall n, n1 <= n -> n + c + 2 <= pe L n)
    (A : M.Prog) (b : PE) (n0 : Nat)
    (hA : forall n, n0 <= n -> forall u, u.length = pe L n ->
      (acc M A (pe b n) u = true <-> KtD M U (t n) (n + c) u)) : False := by
  have hL1 : forall n, n1 <= n -> 1 <= pe L n := fun n h =>
    Nat.le_trans (Nat.le_add_left 1 (n + c + 1)) (hL n h)
  cases hi A b with
  | intro D hD =>
    cases hD with
    | intro b' hD =>
      cases stretch_prg M encA G encR hp hh L n1 hL1 D b' (PE.c 2) with
      | intro n2 hn2 =>
        let n := n0 + n1 + n2
        have h0 : n0 <= n := Nat.le_trans (Nat.le_add_right n0 n1) (Nat.le_add_right _ n2)
        have h1 : n1 <= n := Nat.le_trans (Nat.le_add_left n1 n0) (Nat.le_add_right _ n2)
        have h2 : n2 <= n := Nat.le_add_left n2 _
        have hf := hn2 n h2 []
        have eG : count (fun s => acc M D (pe b' n) (encA [] (Gk G (pe L n) s))) (allBits n) = pow2 n := by
          refine count_all n _ (fun s hs => ?_)
          rw [hD n [] _]
          refine (hA n h0 _ (Gk_len G _ s)).2 ?_
          have tu := hu s
          rw [hs] at tu
          exact tu
        have eU : count (fun u => acc M D (pe b' n) (encA [] u)) (allBits (pe L n)) =
            count (acc M A (pe b n)) (allBits (pe L n)) :=
          count_ext _ _ (fun u => hD n [] u) _
        have hU : count (acc M A (pe b n)) (allBits (pe L n)) <= pow2 (n + c) :=
          kt_count M U (t n) (n + c) (pe L n) _ (fun u hl ha => (hA n h0 u hl).1 ha)
        rw [eG, eU] at hf
        let X := pow2 (n + pe L n)
        let Y := count (acc M A (pe b n)) (allBits (pe L n)) * pow2 n
        have hX : pow2 n * pow2 (pe L n) * (2 + 2) = X * 4 := by
          show pow2 n * pow2 (pe L n) * 4 = pow2 (n + pe L n) * 4
          rw [pow2_add n (pe L n)]
        have hf' : X * 4 <= Y * 4 + X := Nat.le_trans (Nat.le_of_eq hX.symm) hf
        have hY : Y * 4 <= X := by
          show count (acc M A (pe b n)) (allBits (pe L n)) * pow2 n * 4 <= pow2 (n + pe L n)
          refine Nat.le_trans (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right (pow2 n) hU)) ?_
          rw [mul_assoc', mul_comm' (pow2 n) 4, ← mul_assoc', mul_comm' (pow2 (n + c) * 4) (pow2 n), pow2_add n (pe L n)]
          refine Nat.mul_le_mul_left (pow2 n) ?_
          have e : pow2 (n + c) * 4 = pow2 (n + c + 2) := by
            rw [pow2_add (n + c) 2]
            rfl
          rw [e]
          exact pow2_mono _ _ (hL n h1)
        exact four_le X Y (pow2_pos _) hf' hY

end Found.Owf11

#print axioms Found.Owf11.Gk_len
#print axioms Found.Owf11.prga_kt_hard
