/-
  lang/EisenPow — T43, cycle 175: elements of norm p^N in ℤ[√−3] prime to p, ≡ 1 (mod 3), are π^N or π̄^N.

  π = x + y√−3, x² + 3y² = p ≠ 3, x ≡ 1 (mod 3). If U² + 3W² = p^N, p ∤ U and U ≡ 1 (mod 3), then U = Re π^N:
    econj_mul, econj_pow     conjugation in ℤ[√−3]
    emixed                   π^(j+1) π̄^(l+1) = p · π^j π̄^l
    re_mod3                  Re π^n ≡ 1 (mod 3)
    epow_cube                EisenFactor: ±π^j π̄^l; mixed terms give p | U; −Re π^N ≡ −1 (mod 3).

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.EisenCube
import W1.lang.GaussPow

namespace EisenPow

open FTAChain LibInt FermatUnique GaussInt GaussFactor EisenFactor

theorem econj_mul (x y : GI) : gconj (emul x y) = emul (gconj x) (gconj y) :=
  gi_ext _ _ (by show x.re * y.re - 3 * (x.im * y.im) = x.re * y.re - 3 * (-x.im * -y.im); lib_int)
    (by show -(x.re * y.im + x.im * y.re) = x.re * -y.im + -x.im * y.re; lib_int)

theorem econj_pow (a b : Int) : ∀ n, epow ⟨a, -b⟩ n = gconj (epow ⟨a, b⟩ n)
  | 0 => gi_ext _ _ rfl (by show (0 : Int) = -0; rfl)
  | n + 1 => by
    show emul (epow ⟨a, -b⟩ n) ⟨a, -b⟩ = gconj (emul (epow ⟨a, b⟩ n) ⟨a, b⟩)
    rw [econj_mul, econj_pow a b n]; rfl

theorem ereal_re (P : Int) (z : GI) : (emul (GaussPow.real P) z).re = P * z.re := by
  show P * z.re - 3 * (0 * z.im) = P * z.re; lib_int

theorem emixed (a b : Int) (j l : Nat) :
    emul (epow ⟨a, b⟩ (j + 1)) (epow ⟨a, -b⟩ (l + 1)) = emul (GaussPow.real (a * a + 3 * (b * b))) (emul (epow ⟨a, b⟩ j) (epow ⟨a, -b⟩ l)) := by
  have hpp : emul ⟨a, b⟩ ⟨a, -b⟩ = GaussPow.real (a * a + 3 * (b * b)) :=
    gi_ext _ _ (by show a * a - 3 * (b * -b) = a * a + 3 * (b * b); lib_int) (by show a * -b + b * a = 0; lib_int)
  show emul (emul (epow ⟨a, b⟩ j) ⟨a, b⟩) (emul (epow ⟨a, -b⟩ l) ⟨a, -b⟩) = _
  rw [emul_assoc, ← emul_assoc ⟨a, b⟩, emul_comm ⟨a, b⟩ (epow ⟨a, -b⟩ l), emul_assoc, hpp,
    ← emul_assoc, emul_comm _ (GaussPow.real _)]

theorem re_mod3 (a b s : Int) (hs : a = 3 * s + 1) : ∀ n, ∃ t, (epow ⟨a, b⟩ n).re = 3 * t + 1
  | 0 => ⟨0, rfl⟩
  | n + 1 =>
    match re_mod3 a b s hs n with
    | ⟨t, ht⟩ => ⟨t * a + s - (epow ⟨a, b⟩ n).im * b, by
        show (epow ⟨a, b⟩ n).re * a - 3 * ((epow ⟨a, b⟩ n).im * b) = _
        rw [ht, hs]; lib_int⟩

theorem sign_ok (U V : Int) (hU : ∃ t, U = 3 * t + 1) (hV : ∃ t, V = 3 * t + 1) (h : U = V ∨ U = -V) : U = V := by
  cases h with
  | inl h => exact h
  | inr h =>
    exfalso
    match hU, hV with
    | ⟨t, ht⟩, ⟨t', ht'⟩ =>
      apply EisenAp.three_ne_r (t + t' + 1) 1 (fun e => Nat.noConfusion e) (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
      show _ = 1
      rw [show 3 * (t + t' + 1) = (3 * t + 1) + (3 * t' + 1) + 1 by lib_int, ← ht, ← ht', h]; lib_int

/-- **U = Re π^N.** -/
theorem epow_primary (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (h3 : p + 1 + 1 ≠ 3) (a b : Int)
    (hab : a * a + 3 * (b * b) = Int.ofNat (p + 1 + 1)) (ha : ∃ s, a = 3 * s + 1) (N : Nat) (z : GI)
    (hN : enorm z = ipow (Int.ofNat (p + 1 + 1)) N) (hU : ¬ ∃ w, z.re = Int.ofNat (p + 1 + 1) * w)
    (hU1 : ∃ t, z.re = 3 * t + 1) : z.re = (epow ⟨a, b⟩ N).re := by
  match efactor p hp h3 a b hab N z hN, ha with
  | ⟨u, j, l, hu, hjl, hz⟩, ⟨s, hs⟩ =>
    match j, l with
    | j + 1, l + 1 =>
      exfalso; apply hU
      cases EisenCube.sign_re u (emul (GaussPow.real (a * a + 3 * (b * b))) (emul (epow ⟨a, b⟩ j) (epow ⟨a, -b⟩ l))) hu with
      | inl h => exact ⟨(emul (epow ⟨a, b⟩ j) (epow ⟨a, -b⟩ l)).re, by rw [hz, emixed, h, ereal_re, hab]⟩
      | inr h => exact ⟨-(emul (epow ⟨a, b⟩ j) (epow ⟨a, -b⟩ l)).re, by rw [hz, emixed, h, ereal_re, hab]; lib_int⟩
    | 0, l =>
      have hl : l = N := (Nat.zero_add l).symm.trans hjl
      subst hl
      apply sign_ok _ _ hU1 (re_mod3 a b s hs l)
      rw [hz, show emul (epow ⟨a, b⟩ 0) (epow ⟨a, -b⟩ l) = epow ⟨a, -b⟩ l from gone_emul _, econj_pow]
      exact EisenCube.sign_re u _ hu
    | j + 1, 0 =>
      have hl : j + 1 = N := hjl
      subst hl
      apply sign_ok _ _ hU1 (re_mod3 a b s hs (j + 1))
      rw [hz, show emul (epow ⟨a, b⟩ (j + 1)) (epow ⟨a, -b⟩ 0) = epow ⟨a, b⟩ (j + 1) by
        show emul (epow ⟨a, b⟩ (j + 1)) gone = _; rw [emul_comm, gone_emul]]
      exact EisenCube.sign_re u _ hu

end EisenPow

#print axioms EisenPow.econj_mul
#print axioms EisenPow.econj_pow
#print axioms EisenPow.ereal_re
#print axioms EisenPow.emixed
#print axioms EisenPow.re_mod3
#print axioms EisenPow.sign_ok
#print axioms EisenPow.epow_primary
