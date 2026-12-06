/-
  lang/PrimaryUnique — T43, cycle 149: the primary Gaussian prime above a split p is unique up to conjugation.

  π = a + bi and π' = c + di primary (b, d even; a + b ≡ c + d ≡ 1 mod 4) with N(π) = N(π') = p prime:
    four_bad          4k ≠ 2
    primary_unique    c = a and d = ±b                        (FermatUnique + the congruences mod 4)
    hecke_unique      ψ(π') + ψ(π̄') = ψ(π) + ψ(π̄) = 2a        (the Hecke value at p does not depend on the choice)
  So a_p = 2 Re π of the CM form of y² = x³ − x is a function of p alone.

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.FermatUnique
import W1.lang.GaussInt

namespace PrimaryUnique

open FTAChain LibGcd GaussInt FermatUnique

theorem four_bad (k : Int) (h : 4 * k = 2) : False :=
  two_ne_one k (CubicTrace.cancel_N 2 (fun e => Nat.noConfusion e) (2 * k) 1
    (show (2 : Int) * (2 * k) = 2 * 1 by rw [show (2 : Int) * (2 * k) = 4 * k by lib_int, h]; rfl))

theorem settle (a b c d dd : Int) (hdd : dd = d ∨ dd = -d) (e f s t : Int)
    (hb : b = 2 * e) (hab : a + b - 1 = 4 * t) (hd : d = 2 * f) (hcd : c + d - 1 = 4 * s)
    (h : Four a b c dd) : c = a ∧ (d = b ∨ d = -b) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨h1, ?_⟩
    cases hdd with
    | inl q => left; rw [← q, h2]
    | inr q => right; rw [← h2, q]; lib_int
  · exfalso
    have hd' : d = -b ∨ d = b := by
      cases hdd with
      | inl q => left; rw [← q, h2]
      | inr q => right; rw [show d = -(-d) by lib_int, ← q, h2]; lib_int
    cases hd' with
    | inl q =>
      apply four_bad (-(s + t))
      rw [show 4 * -(s + t) = -(4 * s) + -(4 * t) by lib_int, ← hcd, ← hab, h1, q]; lib_int
    | inr q =>
      apply four_bad (e - s - t)
      rw [show 4 * (e - s - t) = 2 * (2 * e) + -(4 * s) + -(4 * t) by lib_int, ← hb, ← hcd, ← hab, h1, q]; lib_int
  · exfalso
    apply two_ne_one (f - e - 2 * s)
    rw [show 2 * (f - e - 2 * s) = 2 * f + -(2 * e) + -(4 * s) by lib_int, ← hd, ← hb, ← hcd, h1]; lib_int
  · exfalso
    apply two_ne_one (e + f - 2 * s)
    rw [show 2 * (e + f - 2 * s) = 2 * e + 2 * f + -(4 * s) by lib_int, ← hd, ← hb, ← hcd, h1]; lib_int

/-- **The primary π above p is unique up to conjugation.** -/
theorem primary_unique (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (a b c d : Int)
    (hP1 : Primary ⟨a, b⟩) (hP2 : Primary ⟨c, d⟩)
    (h1 : a * a + b * b = Int.ofNat (p + 1 + 1)) (h2 : c * c + d * d = Int.ofNat (p + 1 + 1)) :
    c = a ∧ (d = b ∨ d = -b) := by
  match hP1, hP2 with
  | ⟨⟨e, hb⟩, ⟨t, hab⟩⟩, ⟨⟨f, hd⟩, ⟨s, hcd⟩⟩ =>
    cases fermat_unique p hp a b c d h1 h2 with
    | inl h => exact settle a b c d d (Or.inl rfl) e f s t hb hab hd hcd h
    | inr h => exact settle a b c d (-d) (Or.inr rfl) e f s t hb hab hd hcd h

/-- **The Hecke value at p is well defined.** -/
theorem hecke_unique (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (x y : GI)
    (hx : Primary x) (hy : Primary y) (h1 : gnorm x = Int.ofNat (p + 1 + 1)) (h2 : gnorm y = Int.ofNat (p + 1 + 1)) :
    y.re + (gconj y).re = x.re + (gconj x).re := by
  rw [hecke_trace, hecke_trace, (primary_unique p hp x.re x.im y.re y.im hx hy h1 h2).1]

end PrimaryUnique

#print axioms PrimaryUnique.four_bad
#print axioms PrimaryUnique.settle
#print axioms PrimaryUnique.primary_unique
#print axioms PrimaryUnique.hecke_unique
