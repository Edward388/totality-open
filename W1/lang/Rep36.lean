/-
  lang/Rep36 — T47, cycle 574: the representations 4p = u² + 3v² with u ≡ 1 (mod 6) and v odd, for a prime p = a² + 3b² with a ≡ 1 (mod 3):
    (u, v) = (a − 3b, ±(a + b)) or (a + 3b, ±(a − b)).
  (u − v or u + v is divisible by 4; rotating by a sixth root of unity gives x + y√−3 of norm p, which is ±(a ± b√−3) by EisenFactor.efactor.)

    mod3_absurd     3k + 2 ≠ 0
    eis_four        x² + 3y² = p ⇒ (x, y) = ±(a, b) or ±(a, −b)
    rep36
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.EisenFactor
import W1.lang.HeckeInert

namespace Hecke36

open FTAChain LibInt GaussInt GaussFactor EisenFactor

theorem mod3_absurd (k : Int) (h : 3 * k + 2 = 0) : False := by
  cases k with
  | ofNat n => exact Nat.noConfusion (Int.ofNat.inj (show Int.ofNat (3 * n + 2) = Int.ofNat 0 from h))
  | negSucc n => exact Int.noConfusion (show Int.negSucc (3 * n) = Int.ofNat 0 from h)

theorem eis_four (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (h3 : p + 1 + 1 ≠ 3) (a b : Int)
    (hab : a * a + 3 * (b * b) = Int.ofNat (p + 1 + 1)) (x y : Int) (h : x * x + 3 * (y * y) = Int.ofNat (p + 1 + 1)) :
    (x = a ∧ y = b) ∨ (x = -a ∧ y = -b) ∨ (x = a ∧ y = -b) ∨ (x = -a ∧ y = b) := by
  obtain ⟨u, j, l, hu, hjl, hx⟩ := efactor p hp h3 a b hab 1 ⟨x, y⟩ (by
    show x * x + 3 * (y * y) = 1 * Int.ofNat (p + 1 + 1); rw [h]; lib_int)
  have hneg : ∀ z : GI, emul ⟨-1, 0⟩ z = ⟨-z.re, -z.im⟩ := fun z =>
    gi_ext _ _ (by show -1 * z.re - 3 * (0 * z.im) = -z.re; lib_int) (by show -1 * z.im + 0 * z.re = -z.im; lib_int)
  have hpi : ∀ c d : Int, epow ⟨c, d⟩ 1 = ⟨c, d⟩ := fun c d => gone_emul _
  cases j with
  | zero =>
    have hl : l = 1 := (Nat.zero_add l).symm.trans hjl
    subst hl
    rw [hpi, show epow ⟨a, b⟩ 0 = gone from rfl, gone_emul] at hx
    cases hu with
    | inl hu1 =>
      subst hu1
      rw [show (⟨1, 0⟩ : GI) = gone from rfl, gone_emul] at hx
      exact Or.inr (Or.inr (Or.inl ⟨congrArg GI.re hx, congrArg GI.im hx⟩))
    | inr hu1 =>
      subst hu1
      rw [hneg] at hx
      exact Or.inr (Or.inr (Or.inr ⟨congrArg GI.re hx, (congrArg GI.im hx).trans (by show - -b = b; lib_int)⟩))
  | succ j =>
    have h0 : j + l = 0 := Nat.succ.inj ((show j + l + 1 = j + 1 + l by lib_nat).trans hjl)
    cases j with
    | succ j' => exact absurd h0 (fun e => Nat.noConfusion ((show j' + l + 1 = j' + 1 + l by lib_nat).trans e))
    | zero =>
      have hl : l = 0 := (Nat.zero_add l).symm.trans h0
      subst hl
      rw [show epow ⟨a, b⟩ (0 + 1) = ⟨a, b⟩ from gone_emul _, show epow ⟨a, -b⟩ 0 = gone from rfl, emul_comm ⟨a, b⟩ gone, gone_emul] at hx
      cases hu with
      | inl hu1 =>
        subst hu1
        rw [show (⟨1, 0⟩ : GI) = gone from rfl, gone_emul] at hx
        exact Or.inl ⟨congrArg GI.re hx, congrArg GI.im hx⟩
      | inr hu1 =>
        subst hu1
        rw [hneg] at hx
        exact Or.inr (Or.inl ⟨congrArg GI.re hx, congrArg GI.im hx⟩)

/-- **The representations 4p = u² + 3v², u = 6j + 1, v = 2i + 1.** -/
theorem rep36 (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (h3 : p + 1 + 1 ≠ 3) (a b : Int)
    (hab : a * a + 3 * (b * b) = Int.ofNat (p + 1 + 1)) (c : Int) (hc : a - 1 = 3 * c) (j : Int) (i : Nat)
    (h : (6 * j + 1) * (6 * j + 1) + 3 * ((2 * Int.ofNat i + 1) * (2 * Int.ofNat i + 1)) = 4 * Int.ofNat (p + 1 + 1)) :
    (6 * j + 1 = a - 3 * b ∧ (2 * Int.ofNat i + 1 = a + b ∨ 2 * Int.ofNat i + 1 = -(a + b))) ∨
    (6 * j + 1 = a + 3 * b ∧ (2 * Int.ofNat i + 1 = a - b ∨ 2 * Int.ofNat i + 1 = -(a - b))) := by
  generalize hv : 2 * Int.ofNat i + 1 = v at h ⊢
  generalize hu : 6 * j + 1 = u at h ⊢
  have ha : a = 3 * c + 1 := by calc a = (a - 1) + 1 := by lib_int
    _ = _ := by rw [hc]
  cases GaussInt.int_even_odd (3 * j - Int.ofNat i) with
  | inl he =>
    obtain ⟨e, he⟩ := he
    have hue : u = 4 * e + v := by rw [← hu, ← hv]; calc 6 * j + 1 = 2 * (3 * j - Int.ofNat i) + (2 * Int.ofNat i + 1) := by lib_int
      _ = _ := by rw [he]; lib_int
    have hxy : -(e + v) * -(e + v) + 3 * (e * e) = Int.ofNat (p + 1 + 1) := HeckeInert.int_cancel' _ _ 3 (by
      show (-(e + v) * -(e + v) + 3 * (e * e)) * 4 = Int.ofNat (p + 1 + 1) * 4
      calc _ = u * u + 3 * (v * v) := by rw [hue]; lib_int
        _ = _ := by rw [h]; lib_int)
    have hvv : ∀ x y, -(e + v) = x → e = y → v = -x - y := fun x y h1 h2 => by
      calc v = -(-(e + v)) - e := by lib_int
        _ = _ := by rw [h1, h2]
    have huu : ∀ x y, -(e + v) = x → e = y → u = 3 * y - x := fun x y h1 h2 => by
      calc u = 4 * e + v := hue
        _ = 3 * e - (-(e + v)) := by lib_int
        _ = _ := by rw [h1, h2]
    rcases eis_four p hp h3 a b hab _ _ hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; have e1 := huu _ _ h1 h2
      exact mod3_absurd (2 * j - b + c) (by calc 3 * (2 * j - b + c) + 2 = (6 * j + 1) - (3 * b - a) - (a - 1 - 3 * c) := by lib_int
        _ = 0 := by rw [hu, e1, hc]; lib_int)
    · exact Or.inl ⟨(huu _ _ h1 h2).trans (by lib_int), Or.inl ((hvv _ _ h1 h2).trans (by lib_int))⟩
    · exfalso; have e1 := huu _ _ h1 h2
      exact mod3_absurd (2 * j + b + c) (by calc 3 * (2 * j + b + c) + 2 = (6 * j + 1) - (3 * -b - a) - (a - 1 - 3 * c) := by lib_int
        _ = 0 := by rw [hu, e1, hc]; lib_int)
    · exact Or.inr ⟨(huu _ _ h1 h2).trans (by lib_int), Or.inl ((hvv _ _ h1 h2).trans (by lib_int))⟩
  | inr he =>
    obtain ⟨e, he⟩ := he
    have huf : u = 4 * (e + Int.ofNat i + 1) - v := by rw [← hu, ← hv]; calc 6 * j + 1 = 2 * (3 * j - Int.ofNat i) + 2 * Int.ofNat i + 1 := by lib_int
      _ = _ := by rw [he]; lib_int
    generalize e + Int.ofNat i + 1 = f at huf
    have hxy : (v - f) * (v - f) + 3 * (-f * -f) = Int.ofNat (p + 1 + 1) := HeckeInert.int_cancel' _ _ 3 (by
      show ((v - f) * (v - f) + 3 * (-f * -f)) * 4 = Int.ofNat (p + 1 + 1) * 4
      calc _ = u * u + 3 * (v * v) := by rw [huf]; lib_int
        _ = _ := by rw [h]; lib_int)
    have hvv : ∀ x y, v - f = x → -f = y → v = x - y := fun x y h1 h2 => by
      calc v = (v - f) - (-f) := by lib_int
        _ = _ := by rw [h1, h2]
    have huu : ∀ x y, v - f = x → -f = y → u = -x - 3 * y := fun x y h1 h2 => by
      calc u = 4 * f - v := huf
        _ = -(v - f) - 3 * (-f) := by lib_int
        _ = _ := by rw [h1, h2]
    rcases eis_four p hp h3 a b hab _ _ hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; have e1 := huu _ _ h1 h2
      exact mod3_absurd (2 * j + c + b) (by calc 3 * (2 * j + c + b) + 2 = (6 * j + 1) - (-a - 3 * b) - (a - 1 - 3 * c) := by lib_int
        _ = 0 := by rw [hu, e1, hc]; lib_int)
    · exact Or.inr ⟨(huu _ _ h1 h2).trans (by lib_int), Or.inr ((hvv _ _ h1 h2).trans (by lib_int))⟩
    · exfalso; have e1 := huu _ _ h1 h2
      exact mod3_absurd (2 * j + c - b) (by calc 3 * (2 * j + c - b) + 2 = (6 * j + 1) - (-a - 3 * -b) - (a - 1 - 3 * c) := by lib_int
        _ = 0 := by rw [hu, e1, hc]; lib_int)
    · exact Or.inl ⟨(huu _ _ h1 h2).trans (by lib_int), Or.inr ((hvv _ _ h1 h2).trans (by lib_int))⟩

end Hecke36

#print axioms Hecke36.mod3_absurd
#print axioms Hecke36.eis_four
#print axioms Hecke36.rep36
