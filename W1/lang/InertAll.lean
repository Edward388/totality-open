/-
  lang/InertAll — T43, cycle 181: y² = x³ − x over every field of order p^N at inert p ≡ 3 (mod 4): a = α^N + β^N.

    pow_mod4         p^(2M) ≡ 1, p^(2M+1) ≡ 3 (mod 4)
    inert_even       |F| = p^(2M): i ∈ F (Euler, h even), a = 2(−p)^M        (InertPow)
    inert_odd        |F| = p^(2M+1): χ(−1) = −1 (h odd), a = 0                 (CubeInert.odd_vanish)
  α = i√p, β = −i√p: α^N + β^N = 2(−p)^(N/2) for N even and 0 for N odd.

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.InertPow
import W1.lang.CubeInert

namespace InertAll

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor

theorem pow_even (P e : Int) (hP : P = 4 * e + 3) : ∀ M, ∃ f, ipow P (2 * M) = 4 * f + 1
  | 0 => ⟨0, rfl⟩
  | M + 1 =>
    match pow_even P e hP M with
    | ⟨f, hf⟩ => ⟨16 * f * e * e + 24 * f * e + 9 * f + 4 * e * e + 6 * e + 2, by
        show ipow P (2 * M) * P * P = _; rw [hf, hP]; lib_int⟩

theorem pow_mod4 (P e : Int) (hP : P = 4 * e + 3) (M : Nat) :
    (∃ f, ipow P (2 * M) = 4 * f + 1) ∧ (∃ f, ipow P (2 * M + 1) = 4 * f + 3) :=
  match pow_even P e hP M with
  | ⟨f, hf⟩ => ⟨⟨f, hf⟩, ⟨4 * f * e + 3 * f + e, by show ipow P (2 * M) * P = 4 * (4 * f * e + 3 * f + e) + 3; rw [hf, hP]; lib_int⟩⟩

theorem P_mod4 (j : Nat) : Int.ofNat (2 * (2 * j) + 1 + 1 + 1) = 4 * Int.ofNat j + 3 := congrArg Int.ofNat (by lib_nat)

variable {R : Type} [DecidableEq R]

theorem half_of (h : Nat) (f : Int) (r : Nat) (e : Int.ofNat (2 * h + 1) = 4 * f + Int.ofNat (2 * r + 1)) :
    Int.ofNat h = 2 * f + Int.ofNat r := by
  have e2 : 2 * Int.ofNat h = 2 * (2 * f + Int.ofNat r) := by
    have e1 : 2 * Int.ofNat h + 1 = 4 * f + (2 * Int.ofNat r + 1) := e
    rw [show 2 * Int.ofNat h = (2 * Int.ofNat h + 1) + -1 by lib_int, e1]; lib_int
  exact CubicTrace.cancel_N 2 (fun e => Nat.noConfusion e) _ _ e2

/-- **Even degree: a = 2(−p)^M.** -/
theorem inert_even (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j) + 1 + 1 + 1)) (F : FinField.FF R) (M : Nat)
    (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (2 * M)) (key : R → Nat) (hkey : ∀ x y, key x = key y → x = y) :
    -(sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els) = 2 * ipow (-Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) M := by
  match (pow_mod4 _ _ (P_mod4 j) M).1 with
  | ⟨f, hf⟩ =>
    have hh := half_of F.h f 0 (hq.trans hf)
    match EisenUnique.nat_of_three |> fun _ => (show ∃ s : Nat, F.h = 2 * s from by
        cases f with
        | ofNat s => exact ⟨s, Int.ofNat.inj (hh.trans (by show Int.ofNat (2 * s) + 0 = _; rfl))⟩
        | negSucc s => exfalso; exact Int.noConfusion (hh.trans (by rfl : 2 * Int.negSucc s + Int.ofNat 0 = Int.negSucc (2 * s + 1)))) with
    | ⟨s, hs⟩ =>
      match F.euler_hard (F.K.neg F.K.one) (by rw [hs]; exact SplitHasse.negone_even F.K s) with
      | ⟨i, hi⟩ => exact InertPow.inert_pow j hpr F M hq key hkey i hi

/-- **Odd degree: a = 0.** -/
theorem inert_odd (j : Nat) (F : FinField.FF R) (M : Nat)
    (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (2 * M + 1)) : -(sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els) = 0 := by
  match (pow_mod4 _ _ (P_mod4 j) M).2 with
  | ⟨f, hf⟩ =>
    have hh := half_of F.h f 1 (hq.trans hf)
    match (show ∃ s : Nat, F.h = 2 * s + 1 from by
        cases f with
        | ofNat s => exact ⟨s, Int.ofNat.inj (hh.trans (by show Int.ofNat (2 * s) + 1 = _; rfl))⟩
        | negSucc s => exfalso; exact Int.noConfusion (hh.trans (by rfl : 2 * Int.negSucc s + Int.ofNat 1 = Int.negSucc (2 * s)))) with
    | ⟨s, hs⟩ =>
      rw [CubeInert.odd_vanish F (CubeInert.chi_m1_odd F s hs)]; rfl

end InertAll

#print axioms InertAll.pow_even
#print axioms InertAll.pow_mod4
#print axioms InertAll.P_mod4
#print axioms InertAll.half_of
#print axioms InertAll.inert_even
#print axioms InertAll.inert_odd
