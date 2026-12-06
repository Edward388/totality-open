/-
  lang/GaussDiv — T43, cycle 159: π = a + bi of prime norm p is a Gaussian prime: p | N(α) ⇒ π | α or π̄ | α.

    quot_exact     p | ca + db and p | da − cb ⇒ c + di = (a + bi)(u + vi)       (multiply out, cancel p)
    sq_div         p | z² ⇒ p | z                                                 (Euclid in ℤ/p)
    gauss_div      p | c² + d² ⇒ c + di = π γ or c + di = π̄ γ, and then N(c + di) = p · N(γ)
  Proof: (ca + db)(ca − db) = a²(c² + d²) − d² p, and (ca + db)² + (da − cb)² = p (c² + d²).
  The step of unique factorisation in ℤ[i] needed to list the primary elements of norm p^k (next: a(𝔽_{p³}) = a_p³ − 3p a_p).

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.FermatUnique
import W1.lang.GaussInt

namespace GaussDiv

open FTAChain LibInt FermatUnique GaussInt

theorem quot_exact (p : Nat) (a b c d u v : Int) (hab : a * a + b * b = Int.ofNat (p + 1 + 1))
    (hu : c * a + d * b = Int.ofNat (p + 1 + 1) * u) (hv : d * a - c * b = Int.ofNat (p + 1 + 1) * v) :
    c = a * u - b * v ∧ d = a * v + b * u := by
  constructor
  · apply cancelP p
    rw [show Int.ofNat (p + 1 + 1) * (a * u - b * v) = a * (Int.ofNat (p + 1 + 1) * u) - b * (Int.ofNat (p + 1 + 1) * v) by lib_int,
      ← hu, ← hv, ← hab]; lib_int
  · apply cancelP p
    rw [show Int.ofNat (p + 1 + 1) * (a * v + b * u) = a * (Int.ofNat (p + 1 + 1) * v) + b * (Int.ofNat (p + 1 + 1) * u) by lib_int,
      ← hu, ← hv, ← hab]; lib_int

theorem sq_div (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (z q : Int)
    (h : z * z = Int.ofNat (p + 1 + 1) * q) : ∃ u, z = Int.ofNat (p + 1 + 1) * u := by
  cases int_euclid p hp z z q h with
  | inl h => exact h
  | inr h => exact h

/-- one direction: p | ca + db ⇒ π | c + di. -/
theorem div_plus (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (a b c d n u : Int)
    (hab : a * a + b * b = Int.ofNat (p + 1 + 1)) (hn : c * c + d * d = Int.ofNat (p + 1 + 1) * n)
    (hu : c * a + d * b = Int.ofNat (p + 1 + 1) * u) :
    ∃ x y : Int, c = a * x - b * y ∧ d = a * y + b * x := by
  have hsq : (d * a - c * b) * (d * a - c * b) = Int.ofNat (p + 1 + 1) * (Int.ofNat (p + 1 + 1) * n + -(Int.ofNat (p + 1 + 1) * u * u)) := by
    have e : (c * a + d * b) * (c * a + d * b) + (d * a - c * b) * (d * a - c * b) = (c * c + d * d) * (a * a + b * b) := by lib_int
    rw [hu, hn, hab] at e
    rw [show (d * a - c * b) * (d * a - c * b) = (Int.ofNat (p + 1 + 1) * u * (Int.ofNat (p + 1 + 1) * u)
      + (d * a - c * b) * (d * a - c * b)) + -(Int.ofNat (p + 1 + 1) * u * (Int.ofNat (p + 1 + 1) * u)) by lib_int, e]; lib_int
  match sq_div p hp _ _ hsq with
  | ⟨v, hv⟩ =>
    match quot_exact p a b c d u v hab hu hv with
    | ⟨h1, h2⟩ => exact ⟨u, v, h1, h2⟩

/-- **π or π̄ divides every α with p | N(α).** -/
theorem gauss_div (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (a b c d n : Int)
    (hab : a * a + b * b = Int.ofNat (p + 1 + 1)) (hn : c * c + d * d = Int.ofNat (p + 1 + 1) * n) :
    (∃ x y : Int, c = a * x - b * y ∧ d = a * y + b * x) ∨ (∃ x y : Int, c = a * x + b * y ∧ d = a * y - b * x) := by
  have key : (c * a + d * b) * (c * a + -1 * (d * b)) = Int.ofNat (p + 1 + 1) * (a * a * n + -1 * (d * d)) := by
    have hb : b * b = Int.ofNat (p + 1 + 1) + -1 * (a * a) := by rw [← hab]; lib_int
    rw [show (c * a + d * b) * (c * a + -1 * (d * b)) = a * a * (c * c + d * d) + -1 * (d * d * (a * a + b * b)) by lib_int, hn, hab]
    lib_int
  cases int_euclid p hp _ _ _ key with
  | inl h =>
    match h with
    | ⟨u, hu⟩ => exact Or.inl (div_plus p hp a b c d n u hab hn hu)
  | inr h =>
    match h with
    | ⟨u, hu⟩ =>
      match div_plus p hp a (-b) c d n u (by rw [← hab]; lib_int) hn (by rw [← hu]; lib_int) with
      | ⟨x, y, h1, h2⟩ => exact Or.inr ⟨x, y, by rw [h1]; lib_int, by rw [h2]; lib_int⟩

end GaussDiv

#print axioms GaussDiv.quot_exact
#print axioms GaussDiv.sq_div
#print axioms GaussDiv.div_plus
#print axioms GaussDiv.gauss_div
