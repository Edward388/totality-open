/-
  lang/SplitAll — T43, cycle 182: FinPow without the hypothesis i ∈ F (split p ≡ 1 mod 4).

    split_i      |F| = p^N, p ≡ 1 (4) ⇒ h even ⇒ i ∈ F           (Euler: (−1)^h = 1)
    split_all    a(F) = 2 Re π^N for y² = x³ − x over every F of order p^N with characteristic p

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.FinPow2
import W1.lang.InertAll
import W1.lang.FinPow3

namespace SplitAll

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor
open LibRing (castZ castN)

variable {R : Type} [DecidableEq R]

theorem split_i (k : Nat) (F : FinField.FF R) (N : Nat) (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1)) N) :
    ∃ i, F.K.mul i i = F.K.neg F.K.one := by
  match InertPow.one_mod4_pow (Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1)) (Int.ofNat (k + 1)) (congrArg Int.ofNat (by lib_nat)) N with
  | ⟨f, hf⟩ =>
    have hh := InertAll.half_of F.h f 0 (hq.trans hf)
    match (show ∃ s : Nat, F.h = 2 * s from by
        cases f with
        | ofNat s => exact ⟨s, Int.ofNat.inj (hh.trans (by show Int.ofNat (2 * s) + 0 = _; rfl))⟩
        | negSucc s => exfalso; exact Int.noConfusion (hh.trans (by rfl : 2 * Int.negSucc s + Int.ofNat 0 = Int.negSucc (2 * s + 1)))) with
    | ⟨s, hs⟩ => exact F.euler_hard (F.K.neg F.K.one) (by rw [hs]; exact SplitHasse.negone_even F.K s)

/-- **a(F) = 2 Re π^(N+1) over every F of order p^(N+1), characteristic p ≡ 1 (mod 4).** -/
theorem split_all (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * k + 1) + 1 + 1 + 1)) (F : FinField.FF R)
    (hchar : nsm F.K (2 * (2 * k + 1) + 1 + 1 + 1) F.K.one = F.K.zero)
    (hcast : ∀ z : Int, castZ F.K z = F.K.zero → ∃ w, z = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) * w)
    (N : Nat) (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1)) (N + 1))
    (key : R → Nat) (hkey : ∀ x y, key x = key y → x = y) :
    ∃ a b : Int, a * a + b * b = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) ∧ Primary ⟨a, b⟩ ∧ -(sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1))) = 2 * a ∧
      -(sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els) = 2 * (gpow ⟨a, b⟩ (N + 1)).re :=
  match split_i k F (N + 1) hq with
  | ⟨i, hi⟩ => FinPow2.fin_pow' k hpr F hchar hcast N hq key hkey i hi

end SplitAll

#print axioms SplitAll.split_i
#print axioms SplitAll.split_all
