/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 291. found/Owf291 -- in RMN a one-way function makes the time-bounded description
  threshold hard (T332L, the forward direction of Liu--Pass, no law premises).

    * strip_acc: the RMN program (unS, move 13 16 :: A) on enc u a accepts at fuel
      pe b n + (7 pe L n + 3) exactly as A on u at fuel pe b n, when |u| = pe L n and A halts on u
      within pe b n (Owf125.strip_run, fuel monotonicity);
    * prga_kt_hardN: a PRGa G in RMN, a decoder U printing Gk G (pe L n) s from descriptions of
      length n + c within t n steps, and n + c + 2 <= pe L n for large n: no RMN program that
      halts within a polynomial budget on strings of length pe L n decides "KtD U (t n) (n + c) u"
      there for all large n (as Owf11.prga_kt_hard, with Owf231.stretch_prgN and
      Owf232.hyb_law_n in place of the hybrid and advice-dropping laws);
    * owf_kt_hard: the same for Gpad f of a strongly one-way f (Owf285.owf_prg).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf290

namespace Found.Owf291

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp4 (enc)
open Found.Pnp20 (Ins)
open Found.Owf1 (count count_all pow2_pos)
open Found.Owf3 (acc count_ext_len)
open Found.Owf5 (KtD kt_count pow2_add pow2_mono four_le)
open Found.Owf9 (Gk PRGa)
open Found.Owf10 (mul_assoc' mul_comm')
open Found.Owf11 (Gk_len UnivLawL)
open Found.Owf27 (StrongOWa)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)

def stripD (A : RMN.Prog) : RMN.Prog := (Found.Owf125.unS, Found.Pnp20.move 13 16 :: A.1 :: A.2)

def bS (b L : PE) : PE := .add b (.add (.mul (.c 7) L) (.c 3))

theorem strip_acc (A : RMN.Prog) (b L : PE) (n : Nat) (a u : List Bool) (hu : u.length = pe L n)
    (hz : Exists fun z => RMN.run A (pe b n) u = some z) :
    acc RMN (stripD A) (pe (bS b L) n) (encN a u) = acc RMN A (pe b n) u := by
  have h : 7 * u.length + 3 <= pe b n + (7 * pe L n + 3) := by
    rw [hu]
    exact Nat.le_add_left _ _
  have e := Found.Owf125.strip_run (A.1 :: A.2) (pe b n + (7 * pe L n + 3)) u a h
  have ⟨z, hz⟩ := hz
  have hm : RMN.run A (pe b n + (7 * pe L n + 3)) u = some z :=
    RMN.fuel_mono A _ _ u z hz (Nat.le_add_right _ _)
  show Found.Owf3.bitOut (Found.Owf125.frun (Found.Owf125.stripP ++ (A.1 :: A.2)) (pe b n + (7 * pe L n + 3)) (enc u a)) =
    Found.Owf3.bitOut (RMN.run A (pe b n) u)
  rw [e]
  show Found.Owf3.bitOut (RMN.run A (pe b n + (7 * pe L n + 3)) u) = _
  rw [hm, hz]

theorem prga_kt_hardN (G : List Bool -> List Bool) (hp : PRGa RMN encN G)
    (L : PE) (U : RMN.Prog) (t : Nat -> Nat) (c : Nat) (hu : UnivLawL RMN U t c G L)
    (n1 : Nat) (hL : forall n, n1 <= n -> n + c + 2 <= pe L n)
    (A : RMN.Prog) (b : PE) (n0 : Nat)
    (hA : forall n, n0 <= n -> forall u, u.length = pe L n ->
      (Exists fun z => RMN.run A (pe b n) u = some z) /\
      (acc RMN A (pe b n) u = true <-> KtD RMN U (t n) (n + c) u)) : False := by
  have hL1 : forall n, n1 <= n -> 1 <= pe L n := fun n h =>
    Nat.le_trans (Nat.le_add_left 1 (n + c + 1)) (hL n h)
  have hC : Comp G := Found.Owf290.comp_of_easy G hp.easy
  have hl := Found.Owf232.hyb_law_n G hC hp.stretch L
  let D := stripD A
  let b' := bS b L
  cases Found.Owf231.stretch_prgN RMN encN G Found.Owf232.encRN L hp hl n1 hL1 D b' (PE.c 2) with
  | intro n2 hn2 =>
    let n := n0 + n1 + n2
    have h0 : n0 <= n := Nat.le_trans (Nat.le_add_right n0 n1) (Nat.le_add_right _ n2)
    have h1 : n1 <= n := Nat.le_trans (Nat.le_add_left n1 n0) (Nat.le_add_right _ n2)
    have h2 : n2 <= n := Nat.le_add_left n2 _
    have hD : forall u, u.length = pe L n -> acc RMN D (pe b' n) (encN [] u) = acc RMN A (pe b n) u :=
      fun u hl' => strip_acc A b L n [] u hl' (hA n h0 u hl').1
    have hf := hn2 n h2 []
    have eG : count (fun s => acc RMN D (pe b' n) (encN [] (Gk G (pe L n) s))) (allBits n) = pow2 n := by
      refine count_all n _ (fun s hs => ?_)
      rw [hD _ (Gk_len G _ s)]
      refine (hA n h0 _ (Gk_len G _ s)).2.2 ?_
      have tu := hu s
      rw [hs] at tu
      exact tu
    have eU : count (fun u => acc RMN D (pe b' n) (encN [] u)) (allBits (pe L n)) =
        count (acc RMN A (pe b n)) (allBits (pe L n)) :=
      count_ext_len (pe L n) _ _ (fun u hl' => hD u hl')
    have hU : count (acc RMN A (pe b n)) (allBits (pe L n)) <= pow2 (n + c) :=
      kt_count RMN U (t n) (n + c) (pe L n) _ (fun u hl' ha => (hA n h0 u hl').2.1 ha)
    rw [eG, eU] at hf
    let X := pow2 (n + pe L n)
    let Y := count (acc RMN A (pe b n)) (allBits (pe L n)) * pow2 n
    have hX : pow2 n * pow2 (pe L n) * (2 + 2) = X * 4 := by
      show pow2 n * pow2 (pe L n) * 4 = pow2 (n + pe L n) * 4
      rw [pow2_add n (pe L n)]
    have hf' : X * 4 <= Y * 4 + X := Nat.le_trans (Nat.le_of_eq hX.symm) hf
    have hY : Y * 4 <= X := by
      show count (acc RMN A (pe b n)) (allBits (pe L n)) * pow2 n * 4 <= pow2 (n + pe L n)
      refine Nat.le_trans (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right (pow2 n) hU)) ?_
      rw [mul_assoc', mul_comm' (pow2 n) 4, ← mul_assoc', mul_comm' (pow2 (n + c) * 4) (pow2 n), pow2_add n (pe L n)]
      refine Nat.mul_le_mul_left (pow2 n) ?_
      have e : pow2 (n + c) * 4 = pow2 (n + c + 2) := by
        rw [pow2_add (n + c) 2]
        rfl
      rw [e]
      exact pow2_mono _ _ (hL n h1)
    exact four_le X Y (pow2_pos _) hf' hY

theorem owf_kt_hard (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f)
    (L : PE) (U : RMN.Prog) (t : Nat -> Nat) (c : Nat) (hu : UnivLawL RMN U t c (Found.Owf267.Gpad f) L)
    (n1 : Nat) (hL : forall n, n1 <= n -> n + c + 2 <= pe L n)
    (A : RMN.Prog) (b : PE) (n0 : Nat)
    (hA : forall n, n0 <= n -> forall u, u.length = pe L n ->
      (Exists fun z => RMN.run A (pe b n) u = some z) /\
      (acc RMN A (pe b n) u = true <-> KtD RMN U (t n) (n + c) u)) : False :=
  prga_kt_hardN (Found.Owf267.Gpad f) (Found.Owf285.owf_prg f hf Lf hlf cf hLf hw) L U t c hu n1 hL A b n0 hA

end Found.Owf291

#print axioms Found.Owf291.strip_acc
#print axioms Found.Owf291.prga_kt_hardN
#print axioms Found.Owf291.owf_kt_hard
