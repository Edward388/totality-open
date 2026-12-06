/-
  lang/EisenDiv — T43, cycle 165: π = x + y√−3 of prime norm p ≠ 3 is prime in ℤ[√−3] above p.

  If x² + 3y² = p and p | X² + 3Y², then X + Y√−3 = π γ or π̄ γ:
    quot_exact3    p | Xx + 3Yy and p | Yx − Xy ⇒ X = x u − 3 y v, Y = x v + y u
    div_plus3      p | Xx + 3Yy ⇒ π | X + Y√−3          ((Xx+3Yy)² + 3(Yx−Xy)² = p(X² + 3Y²), p ≠ 3)
    eisen_div      the dichotomy                         ((Xx+3Yy)(Xx−3Yy) = x²(X²+3Y²) − 3Y² p)
  The ℤ[√−3]-analogue of GaussDiv (p is prime to the conductor 2 of ℤ[√−3] ⊂ ℤ[ω]).

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.EisenUnique
import W1.lang.GaussDiv

namespace EisenDiv

open FTAChain LibInt FermatUnique

theorem quot_exact3 (p : Nat) (x y X Y u v : Int) (hxy : x * x + 3 * (y * y) = Int.ofNat (p + 1 + 1))
    (hu : X * x + 3 * (Y * y) = Int.ofNat (p + 1 + 1) * u) (hv : Y * x - X * y = Int.ofNat (p + 1 + 1) * v) :
    X = x * u - 3 * (y * v) ∧ Y = x * v + y * u := by
  constructor
  · apply cancelP p
    rw [show Int.ofNat (p + 1 + 1) * (x * u - 3 * (y * v)) = x * (Int.ofNat (p + 1 + 1) * u) - 3 * (y * (Int.ofNat (p + 1 + 1) * v)) by lib_int,
      ← hu, ← hv, ← hxy]; lib_int
  · apply cancelP p
    rw [show Int.ofNat (p + 1 + 1) * (x * v + y * u) = x * (Int.ofNat (p + 1 + 1) * v) + y * (Int.ofNat (p + 1 + 1) * u) by lib_int,
      ← hu, ← hv, ← hxy]; lib_int

/-- P | n as integers with n > 0 gives a natural quotient. -/
theorem nat_dvd (p n : Nat) (w : Int) (h : Int.ofNat (n + 1) = Int.ofNat (p + 1 + 1) * w) : ∃ q : Nat, n + 1 = q * (p + 1 + 1) := by
  cases w with
  | ofNat q => exact ⟨q, Int.ofNat.inj (h.trans (by show Int.ofNat ((p + 1 + 1) * q) = Int.ofNat (q * (p + 1 + 1)); rw [Nat.mul_comm]))⟩
  | negSucc q =>
    exfalso
    have e : Int.ofNat (p + 1 + 1) * Int.negSucc q = Int.negSucc ((p + 1 + 1) * q + p + 1) := by
      show -(Int.ofNat (p + 1 + 1) * Int.ofNat (q + 1)) = _
      rw [show Int.ofNat (p + 1 + 1) * Int.ofNat (q + 1) = Int.ofNat ((p + 1 + 1) * q + p + 1 + 1) by
        show Int.ofNat ((p + 1 + 1) * (q + 1)) = _; rw [show (p + 1 + 1) * (q + 1) = (p + 1 + 1) * q + p + 1 + 1 by lib_nat]]
      rfl
    rw [e] at h
    exact Int.noConfusion h

theorem div_plus3 (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (h3 : p + 1 + 1 ≠ 3) (x y X Y n u : Int)
    (hxy : x * x + 3 * (y * y) = Int.ofNat (p + 1 + 1)) (hn : X * X + 3 * (Y * Y) = Int.ofNat (p + 1 + 1) * n)
    (hu : X * x + 3 * (Y * y) = Int.ofNat (p + 1 + 1) * u) :
    ∃ a b : Int, X = x * a - 3 * (y * b) ∧ Y = x * b + y * a := by
  have e : (X * x + 3 * (Y * y)) * (X * x + 3 * (Y * y)) + 3 * ((Y * x - X * y) * (Y * x - X * y))
      = (X * X + 3 * (Y * Y)) * (x * x + 3 * (y * y)) := by lib_int
  rw [hu, hn, hxy] at e
  have h3sq : 3 * ((Y * x - X * y) * (Y * x - X * y)) = Int.ofNat (p + 1 + 1) * (Int.ofNat (p + 1 + 1) * n + -(Int.ofNat (p + 1 + 1) * u * u)) := by
    rw [show 3 * ((Y * x - X * y) * (Y * x - X * y)) = (Int.ofNat (p + 1 + 1) * u * (Int.ofNat (p + 1 + 1) * u) + 3 * ((Y * x - X * y) * (Y * x - X * y)))
      + -(Int.ofNat (p + 1 + 1) * u * (Int.ofNat (p + 1 + 1) * u)) by lib_int, e]; lib_int
  have hz : ∃ v, Y * x - X * y = Int.ofNat (p + 1 + 1) * v := by
    cases int_euclid p hp 3 _ _ h3sq with
    | inl h =>
      exfalso
      match h with
      | ⟨w, hw⟩ =>
        match nat_dvd p 2 w hw with
        | ⟨q, hq⟩ =>
          cases Eisen.prime3 (p + 1 + 1) ⟨q, hq⟩ with
          | inl e => exact Nat.noConfusion (Nat.succ.inj e)
          | inr e => exact h3 e
    | inr h => match h with | ⟨w, hw⟩ => exact GaussDiv.sq_div p hp _ w hw
  match hz with
  | ⟨v, hv⟩ =>
    match quot_exact3 p x y X Y u v hxy hu hv with
    | ⟨h1, h2⟩ => exact ⟨u, v, h1, h2⟩

/-- **π or π̄ divides every X + Y√−3 with p | X² + 3Y².** -/
theorem eisen_div (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (h3 : p + 1 + 1 ≠ 3) (x y X Y n : Int)
    (hxy : x * x + 3 * (y * y) = Int.ofNat (p + 1 + 1)) (hn : X * X + 3 * (Y * Y) = Int.ofNat (p + 1 + 1) * n) :
    (∃ a b : Int, X = x * a - 3 * (y * b) ∧ Y = x * b + y * a) ∨ (∃ a b : Int, X = x * a + 3 * (y * b) ∧ Y = x * b - y * a) := by
  have key : (X * x + 3 * (Y * y)) * (X * x + 3 * (Y * (-y))) = Int.ofNat (p + 1 + 1) * (x * x * n + -3 * (Y * Y)) := by
    rw [show (X * x + 3 * (Y * y)) * (X * x + 3 * (Y * (-y))) = x * x * (X * X + 3 * (Y * Y)) + -3 * (Y * Y) * (x * x + 3 * (y * y)) by lib_int, hn, hxy]
    lib_int
  cases int_euclid p hp _ _ _ key with
  | inl h => match h with | ⟨u, hu⟩ => exact Or.inl (div_plus3 p hp h3 x y X Y n u hxy hn hu)
  | inr h =>
    match h with
    | ⟨u, hu⟩ =>
      match div_plus3 p hp h3 x (-y) X Y n u (by rw [← hxy]; lib_int) hn hu with
      | ⟨a, b, h1, h2⟩ => exact Or.inr ⟨a, b, by rw [h1]; lib_int, by rw [h2]; lib_int⟩

end EisenDiv

#print axioms EisenDiv.quot_exact3
#print axioms EisenDiv.nat_dvd
#print axioms EisenDiv.div_plus3
#print axioms EisenDiv.eisen_div
