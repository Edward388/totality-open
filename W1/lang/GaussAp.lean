/-
  lang/GaussAp — T43, cycle 150: Gauss's formula for y² = x³ − x over 𝔽_p, p ≡ 1 (mod 4), for every choice of π.

  For p = 2m + 3 prime with i² = −1 in 𝔽_p and ANY primary c + di with c² + d² = p:
    gauss_ap      −Σ_{x ∈ 𝔽_p} χ(x³ − x) = 2c
    exists_i      i exists for p = 4j + 5 (FF.euler_hard: (−1)^((p−1)/2) = 1)
    gauss_ap4     the formula at every p ≡ 1 (mod 4), no i assumed
  (FinPrimary gives one primary π with a_p = 2 Re π; PrimaryUnique says every primary of norm p has the same real part.)
  So a_p = ψ(π) + ψ(π̄) for the Hecke character ψ(α) = α on primary α, at every split prime, with no choice left —
  the GL1 → GL2 identity a_p(E) = a_p(θ_ψ) at split p as a statement about p alone.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.PrimaryUnique
import W1.lang.FinPrimary

namespace GaussAp

open FTAChain ZMod YMChain FiniteRecChain

theorem val_inj (m : Nat) (x y : Zp (2 * m + 1 + 1)) (h : x.val = y.val) : x = y := Subtype.ext h

/-- **Gauss: a_p = 2c for every primary c + di of norm p.** -/
theorem gauss_ap (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (i : Zp (2 * m + 1 + 1)) (hi : (ring (2 * m + 1 + 1)).mul i i = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)
    (c d : Int) (hP : GaussInt.Primary ⟨c, d⟩) (hcd : c * c + d * d = Int.ofNat (2 * m + 1 + 1 + 1)) :
    -sumK LibInt.intR (fun x => FinField.chi (FinField.ffp m hpr) (FinSign.f (FinField.ffp m hpr) x)) (FinField.ffp m hpr).els = 2 * c := by
  match FinPrimary.fin_ap_primary (FinField.ffp m hpr) (fun x => x.val) (val_inj m) i hi with
  | ⟨a, b, hab, hPa, hS⟩ =>
    have hab' : a * a + b * b = Int.ofNat (2 * m + 1 + 1 + 1) := by
      rw [hab]; exact congrArg Int.ofNat (show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by lib_nat)
    rw [hS, (PrimaryUnique.primary_unique (2 * m + 1) hpr a b c d hPa hP hab' hcd).1]

/-- −1 is a square in 𝔽_p for p = 4j + 5 (Euler's criterion, the hard half). -/
theorem exists_i (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * j + 1) + 1 + 1 + 1) :
    ∃ i, (ring (2 * (2 * j + 1) + 1 + 1)).mul i i = (ring (2 * (2 * j + 1) + 1 + 1)).neg (ring (2 * (2 * j + 1) + 1 + 1)).one := by
  apply (FinField.ffp (2 * j + 1) hpr).euler_hard
  show Frobenius.pw (ring (2 * (2 * j + 1) + 1 + 1)) ((ring (2 * (2 * j + 1) + 1 + 1)).neg (ring (2 * (2 * j + 1) + 1 + 1)).one) (2 * j + 1 + 1) = (ring (2 * (2 * j + 1) + 1 + 1)).one
  rw [show 2 * j + 1 + 1 = 2 * (j + 1) by lib_nat, ← TwoPower.pwpow,
    show Frobenius.pw (ring (2 * (2 * j + 1) + 1 + 1)) ((ring (2 * (2 * j + 1) + 1 + 1)).neg (ring (2 * (2 * j + 1) + 1 + 1)).one) 2 = (ring (2 * (2 * j + 1) + 1 + 1)).one from
      ((ring (2 * (2 * j + 1) + 1 + 1)).one_mul _ |> fun e => by show (ring (2 * (2 * j + 1) + 1 + 1)).mul ((ring (2 * (2 * j + 1) + 1 + 1)).mul (ring (2 * (2 * j + 1) + 1 + 1)).one _) _ = _; rw [e]; exact TwoPower.negone_sq' _),
    TwoPower.pwone]

/-- **Gauss's formula at every p ≡ 1 (mod 4)**, p = 4j + 5: a_p = 2c for every primary c + di of norm p. -/
theorem gauss_ap4 (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * j + 1) + 1 + 1 + 1)
    (c d : Int) (hP : GaussInt.Primary ⟨c, d⟩) (hcd : c * c + d * d = Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1)) :
    -sumK LibInt.intR (fun x => FinField.chi (FinField.ffp (2 * j + 1) hpr) (FinSign.f (FinField.ffp (2 * j + 1) hpr) x))
      (FinField.ffp (2 * j + 1) hpr).els = 2 * c :=
  match exists_i j hpr with
  | ⟨i, hi⟩ => gauss_ap (2 * j + 1) hpr i hi c d hP hcd

end GaussAp

#print axioms GaussAp.val_inj
#print axioms GaussAp.gauss_ap
#print axioms GaussAp.exists_i
#print axioms GaussAp.gauss_ap4
