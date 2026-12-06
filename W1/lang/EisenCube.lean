/-
  lang/EisenCube — T43, cycle 167: elements of norm p³ in ℤ[√−3] prime to p.

  π = x + y√−3, x² + 3y² = p ≠ 3, x ≡ 1 (mod 3). If U² + 3W² = p³, p ∤ U and U ≡ 1 (mod 3), then U = x³ − 9xy² = Re π³:
    ecube_re, e12, e21      Re π³, π π̄² = p π̄, π² π̄ = p π
    eisen_cube              EisenFactor gives ±π^j π̄^(3−j); j = 1, 2 give p | U; the sign − gives U ≡ −1 (mod 3).
  With ψ(1) ≡ 1 (mod 3) over 𝔽_{p³}: a(𝔽_{p³}) = 2 Re π³ = a_p³ − 3p a_p for y² = x³ + 1.

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.EisenFactor
import W1.lang.EisenAp

namespace EisenCube

open FTAChain LibInt FermatUnique GaussInt GaussFactor EisenFactor

theorem ecube_re (x : GI) : (epow x 3).re = x.re * x.re * x.re - 9 * (x.re * (x.im * x.im)) := by
  show ((1 * x.re - 3 * (0 * x.im)) * x.re - 3 * ((1 * x.im + 0 * x.re) * x.im)) * x.re
    - 3 * (((1 * x.re - 3 * (0 * x.im)) * x.im + (1 * x.im + 0 * x.re) * x.re) * x.im) = _
  lib_int

theorem e12 (a b : Int) : emul (epow ⟨a, b⟩ 1) (epow ⟨a, -b⟩ 2) = ⟨(a * a + 3 * (b * b)) * a, -((a * a + 3 * (b * b)) * b)⟩ := by
  apply gi_ext
  · show (1 * a - 3 * (0 * b)) * ((1 * a - 3 * (0 * -b)) * a - 3 * ((1 * -b + 0 * a) * -b))
      - 3 * ((1 * b + 0 * a) * ((1 * a - 3 * (0 * -b)) * -b + (1 * -b + 0 * a) * a)) = (a * a + 3 * (b * b)) * a
    lib_int
  · show (1 * a - 3 * (0 * b)) * ((1 * a - 3 * (0 * -b)) * -b + (1 * -b + 0 * a) * a)
      + (1 * b + 0 * a) * ((1 * a - 3 * (0 * -b)) * a - 3 * ((1 * -b + 0 * a) * -b)) = -((a * a + 3 * (b * b)) * b)
    lib_int

theorem e21 (a b : Int) : emul (epow ⟨a, b⟩ 2) (epow ⟨a, -b⟩ 1) = ⟨(a * a + 3 * (b * b)) * a, (a * a + 3 * (b * b)) * b⟩ := by
  apply gi_ext
  · show ((1 * a - 3 * (0 * b)) * a - 3 * ((1 * b + 0 * a) * b)) * (1 * a - 3 * (0 * -b))
      - 3 * (((1 * a - 3 * (0 * b)) * b + (1 * b + 0 * a) * a) * (1 * -b + 0 * a)) = (a * a + 3 * (b * b)) * a
    lib_int
  · show ((1 * a - 3 * (0 * b)) * a - 3 * ((1 * b + 0 * a) * b)) * (1 * -b + 0 * a)
      + ((1 * a - 3 * (0 * b)) * b + (1 * b + 0 * a) * a) * (1 * a - 3 * (0 * -b)) = (a * a + 3 * (b * b)) * b
    lib_int

theorem sign_re (u z : GI) (hu : IsUnit3 u) : (emul u z).re = z.re ∨ (emul u z).re = -z.re := by
  cases hu with
  | inl h => subst h; left; show 1 * z.re - 3 * (0 * z.im) = z.re; lib_int
  | inr h => subst h; right; show -1 * z.re - 3 * (0 * z.im) = -z.re; lib_int

/-- **U = Re π³.** -/
theorem eisen_cube (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (h3 : p + 1 + 1 ≠ 3) (a b : Int)
    (hab : a * a + 3 * (b * b) = Int.ofNat (p + 1 + 1)) (ha : ∃ s, a = 3 * s + 1) (z : GI)
    (hN : enorm z = ipow (Int.ofNat (p + 1 + 1)) 3) (hU : ¬ ∃ w, z.re = Int.ofNat (p + 1 + 1) * w)
    (hU1 : ∃ t, z.re = 3 * t + 1) : z.re = a * a * a - 9 * (a * (b * b)) := by
  match efactor p hp h3 a b hab 3 z hN with
  | ⟨u, j, l, hu, hjl, hz⟩ =>
    have pm : z.re = a * a * a - 9 * (a * (b * b)) ∨ z.re = -(a * a * a - 9 * (a * (b * b))) → z.re = a * a * a - 9 * (a * (b * b)) :=
      fun h => by
        cases h with
        | inl h => exact h
        | inr h =>
          exfalso
          match ha, hU1 with
          | ⟨s, hs⟩, ⟨t, ht⟩ =>
            apply EisenAp.three_ne_r (t + 9 * s * s * s + 9 * s * s + 3 * s - 3 * ((3 * s + 1) * (b * b)) + 1) 1
              (fun e => Nat.noConfusion e) (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
            show _ = 1
            have e : 3 * t + 1 = -(a * a * a - 9 * (a * (b * b))) := ht.symm.trans h
            rw [hs] at e
            rw [show 3 * (t + 9 * s * s * s + 9 * s * s + 3 * s - 3 * ((3 * s + 1) * (b * b)) + 1)
              = (3 * t + 1) + 27 * s * s * s + 27 * s * s + 9 * s - 9 * ((3 * s + 1) * (b * b)) + 2 by lib_int, e]; lib_int
    match j with
    | 0 =>
      have hl : l = 3 := (Nat.zero_add l).symm.trans hjl
      subst hl
      apply pm
      rw [hz, show emul (epow ⟨a, b⟩ 0) (epow ⟨a, -b⟩ 3) = epow ⟨a, -b⟩ 3 from gone_emul _]
      have hc : (epow ⟨a, -b⟩ 3).re = a * a * a - 9 * (a * (b * b)) := by
        rw [ecube_re]; show a * a * a - 9 * (a * (-b * -b)) = _; lib_int
      rw [← hc]; exact sign_re u _ hu
    | 3 =>
      have hl : l = 0 := add_cancel 3 l 0 (hjl.trans rfl)
      subst hl
      apply pm
      rw [hz, show emul (epow ⟨a, b⟩ 3) (epow ⟨a, -b⟩ 0) = epow ⟨a, b⟩ 3 by
        show emul (epow ⟨a, b⟩ 3) gone = _; rw [emul_comm, gone_emul]]
      rw [← ecube_re ⟨a, b⟩]; exact sign_re u _ hu
    | 1 =>
      have hl : l = 2 := Nat.succ.inj ((Nat.add_comm l 1).trans hjl)
      subst hl
      exfalso; apply hU
      rw [hz, e12, ← hab]
      cases sign_re u ⟨(a * a + 3 * (b * b)) * a, -((a * a + 3 * (b * b)) * b)⟩ hu with
      | inl h => exact ⟨a, by rw [h]⟩
      | inr h => exact ⟨-a, by rw [h]; show -((a * a + 3 * (b * b)) * a) = _; lib_int⟩
    | 2 =>
      have hl : l = 1 := Nat.succ.inj (Nat.succ.inj ((show l + 1 + 1 = 2 + l by lib_nat).trans hjl))
      subst hl
      exfalso; apply hU
      rw [hz, e21, ← hab]
      cases sign_re u ⟨(a * a + 3 * (b * b)) * a, (a * a + 3 * (b * b)) * b⟩ hu with
      | inl h => exact ⟨a, by rw [h]⟩
      | inr h => exact ⟨-a, by rw [h]; show -((a * a + 3 * (b * b)) * a) = _; lib_int⟩
    | j + 4 =>
      exfalso
      exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj ((show j + l + 1 + 1 + 1 + 1 = j + 4 + l by lib_nat).trans hjl))))

end EisenCube

#print axioms EisenCube.ecube_re
#print axioms EisenCube.e12
#print axioms EisenCube.e21
#print axioms EisenCube.sign_re
#print axioms EisenCube.eisen_cube
