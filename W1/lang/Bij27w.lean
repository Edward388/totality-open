/-
  lang/Bij27w — T47, cycle 826 (27a weight-one factor, the reindexing step): the exponent of the double pentagonal sum
  (lang/Eta27wC, 2E(m) = 3j² + j) splits by the parity of k − j into the two forms of discriminant −108:
    rot27      4(1 + 9j² + 3j + 27k² + 9k) = (2 + 3j + 9k)² + 27(k − j)²
    even_rep   k = j + 2e:      1 + 9j² + 3j + 27k² + 9k = x² + 27y²,          x = 1 + 6j + 9e ≡ 1 (mod 3), y = e
    odd_rep    k = j + 2e + 1:  1 + 9j² + 3j + 27k² + 9k = 4x² + 2xy + 7y²,    x = −3 − 3j − 5e, y = 2e + 1
  (cycle 826: every representation is hit exactly once with these normalisations — the counting step is the next file.)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lib.IntRing
import W1.lang.GaussInt
import W1.lang.ColCert10

namespace Bij27w

/-- the unified identity. -/
theorem rot27 (j k : Int) :
    4 * (1 + 9 * (j * j) + 3 * j + 27 * (k * k) + 9 * k) = (2 + 3 * j + 9 * k) * (2 + 3 * j + 9 * k) + 27 * ((k - j) * (k - j)) := by
  lib_int

/-- **k − j even: the form x² + 27y²**, x = 1 + 6j + 9e ≡ 1 (mod 3). -/
theorem even_rep (j e : Int) :
    1 + 9 * (j * j) + 3 * j + 27 * ((j + 2 * e) * (j + 2 * e)) + 9 * (j + 2 * e) =
      (1 + 6 * j + 9 * e) * (1 + 6 * j + 9 * e) + 27 * (e * e) := by
  lib_int

/-- the even-case x is ≡ 1 (mod 3). -/
theorem even_x_mod3 (j e : Int) : 1 + 6 * j + 9 * e = 3 * (2 * j + 3 * e) + 1 := by lib_int

/-- **k − j odd: the form 4x² + 2xy + 7y²**, x = −3 − 3j − 5e, y = 2e + 1. -/
theorem odd_rep (j e : Int) :
    1 + 9 * (j * j) + 3 * j + 27 * ((j + 2 * e + 1) * (j + 2 * e + 1)) + 9 * (j + 2 * e + 1) =
      4 * ((-3 - 3 * j - 5 * e) * (-3 - 3 * j - 5 * e)) + 2 * ((-3 - 3 * j - 5 * e) * (2 * e + 1)) + 7 * ((2 * e + 1) * (2 * e + 1)) := by
  lib_int

/-- **inverse of the even case**: x = 3a + 1 with a + y even (a + y = 2d) is hit by j = d − 2y, e = y. -/
theorem even_inv (a y d : Int) (h : a + y = 2 * d) : 3 * a + 1 = 1 + 6 * (d - 2 * y) + 9 * y := by
  have ha : a = 2 * d - y := by
    calc a = (a + y) - y := by lib_int
      _ = 2 * d - y := by rw [h]
  rw [ha]
  lib_int

/-- **inverse of the odd case**: y = 2e + 1 and x = 3b − 5e is hit by j = −1 − b. -/
theorem odd_inv (b e : Int) : 3 * b - 5 * e = -3 - 3 * (-1 - b) - 5 * e := by lib_int

/-- **x² + 27y² odd ⇒ x + y odd** (so a + y is even when x = 3a + 1: the even case always has a preimage). -/
theorem odd27 (s : Nat) (x y : Int) (h : x * x + 27 * (y * y) = Int.ofNat (2 * s + 1)) : ∃ r, x + y = 2 * r + 1 := by
  cases GaussInt.int_even_odd (x + y) with
  | inr h' => exact h'
  | inl h' =>
    obtain ⟨e, he⟩ := h'
    exfalso
    apply GaussInt.int_odd_ne_even (Int.ofNat s) (2 * (e * e) - 2 * (e * y) + 14 * (y * y))
    have hx : x = 2 * e - y := by
      calc x = (x + y) - y := by lib_int
        _ = 2 * e - y := by rw [he]
    rw [hx] at h
    calc 2 * Int.ofNat s + 1 = Int.ofNat (2 * s + 1) := rfl
      _ = (2 * e - y) * (2 * e - y) + 27 * (y * y) := h.symm
      _ = _ := by lib_int

/-- **4x² + 2xy + 7y² odd ⇒ y odd** (y = 2e + 1: the odd case's parametrisation). -/
theorem odd7 (s : Nat) (x y : Int) (h : 4 * (x * x) + 2 * (x * y) + 7 * (y * y) = Int.ofNat (2 * s + 1)) : ∃ e, y = 2 * e + 1 := by
  cases GaussInt.int_even_odd y with
  | inr h' => exact h'
  | inl h' =>
    obtain ⟨e, he⟩ := h'
    exfalso
    apply GaussInt.int_odd_ne_even (Int.ofNat s) (2 * (x * x) + 2 * (x * e) + 14 * (e * e))
    rw [he] at h
    calc 2 * Int.ofNat s + 1 = Int.ofNat (2 * s + 1) := rfl
      _ = 4 * (x * x) + 2 * (x * (2 * e)) + 7 * ((2 * e) * (2 * e)) := h.symm
      _ = _ := by lib_int

/-- **3c ≠ 1** for integers (by the constructors of Int; no order lemmas). -/
theorem three_ne_one (c : Int) (h : 3 * c = 1) : False := by
  cases c with
  | ofNat m =>
    cases m with
    | zero =>
      have h0 : (0 : Nat) = 1 := Int.ofNat.inj (show Int.ofNat 0 = Int.ofNat 1 from h)
      nomatch h0
    | succ m =>
      have h' : 3 * (m + 1) = 1 := Int.ofNat.inj (show Int.ofNat (3 * (m + 1)) = Int.ofNat 1 from h)
      have h2 : 3 * m + 2 = 0 := Nat.succ.inj (show 3 * m + 2 + 1 = 0 + 1 from h')
      nomatch h2
  | negSucc m => exact Int.noConfusion (show Int.negSucc (3 * m + 2) = Int.ofNat 1 from h)

/-- the form splits as a square plus 3 times a form: 4x² + 2xy + 7y² = (x + y)² + 3(x² + 2y²). -/
theorem split3 (x y : Int) : 4 * (x * x) + 2 * (x * y) + 7 * (y * y) = (x + y) * (x + y) + 3 * (x * x + 2 * (y * y)) := by
  lib_int

/-- **the ± choice in the odd case**: if y = 2e + 1 and 4x² + 2xy + 7y² = 3t + 1, then x = 3b − 5e for some b, or
    −x = 3b' − 5e' with −y = 2e' + 1 (e' = −e − 1) — exactly the pairs hit by odd_inv. -/
theorem odd_sel (x e t : Int) (h : 4 * (x * x) + 2 * (x * (2 * e + 1)) + 7 * ((2 * e + 1) * (2 * e + 1)) = 3 * t + 1) :
    (∃ b, x = 3 * b - 5 * e) ∨ (∃ b, -x = 3 * b - 5 * (-e - 1)) := by
  obtain ⟨q, r, s, hrs, hq⟩ := ColCert10.ediv 2 (x + 5 * e)
  cases r with
  | zero =>
    refine Or.inl ⟨q, ?_⟩
    calc x = (x + 5 * e) - 5 * e := by lib_int
      _ = ((0 : Nat) : Int) + ((2 + 1 : Nat) : Int) * q - 5 * e := by rw [hq]
      _ = 3 * q - 5 * e := by show (0 : Int) + 3 * q - 5 * e = _; lib_int
  | succ r =>
    cases r with
    | zero =>
      refine Or.inr ⟨-2 - q, ?_⟩
      calc -x = -((x + 5 * e) - 5 * e) := by lib_int
        _ = -(((0 + 1 : Nat) : Int) + ((2 + 1 : Nat) : Int) * q - 5 * e) := by rw [hq]
        _ = 3 * (-2 - q) - 5 * (-e - 1) := by show -((1 : Int) + 3 * q - 5 * e) = _; lib_int
    | succ r =>
      exfalso
      have hr : r = 0 := by
        cases r with
        | zero => rfl
        | succ r' =>
          have h2 : s + (r' + 1) = 0 :=
            Nat.succ.inj (Nat.succ.inj ((show (s + (r' + 1)) + 1 + 1 = r' + 1 + 1 + 1 + s by lib_nat).trans hrs))
          nomatch h2
      rw [hr] at hq
      have hxy : x + (2 * e + 1) = 3 * (1 + q - e) := by
        calc x + (2 * e + 1) = (x + 5 * e) - 3 * e + 1 := by lib_int
          _ = ((0 + 1 + 1 : Nat) : Int) + ((2 + 1 : Nat) : Int) * q - 3 * e + 1 := by rw [hq]
          _ = 3 * (1 + q - e) := by show (2 : Int) + 3 * q - 3 * e + 1 = _; lib_int
      have hs := split3 x (2 * e + 1)
      rw [hxy, h] at hs
      apply three_ne_one ((3 * ((1 + q - e) * (1 + q - e)) + (x * x + 2 * ((2 * e + 1) * (2 * e + 1)))) - t)
      calc 3 * ((3 * ((1 + q - e) * (1 + q - e)) + (x * x + 2 * ((2 * e + 1) * (2 * e + 1)))) - t)
          = (3 * (1 + q - e) * (3 * (1 + q - e)) + 3 * (x * x + 2 * ((2 * e + 1) * (2 * e + 1)))) - (3 * t + 1) + 1 := by lib_int
        _ = 1 := by rw [← hs]; lib_int

/-- **12c = 0 ⇒ c = 0** for integers (constructors, no order lemmas). -/
theorem twelve_cancel (c : Int) (h : 12 * c = 0) : c = 0 := by
  cases c with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m =>
      have h' : 12 * (m + 1) = 0 := Int.ofNat.inj (show Int.ofNat (12 * (m + 1)) = Int.ofNat 0 from h)
      have h2 : 12 * m + 11 + 1 = 0 := h'
      nomatch h2
  | negSucc m => exact Int.noConfusion (show Int.negSucc (12 * m + 11) = Int.ofNat 0 from h)

/-- **existence (even case)**: if a + y = 2d, then (j, k) = (d − 2y, d) satisfies 2 + 3j + 9k = 2(3a + 1) and k − j = 2y. -/
theorem ex_even (a y d : Int) (h : a + y = 2 * d) :
    2 + 3 * (d - 2 * y) + 9 * d = 2 * (3 * a + 1) ∧ d - (d - 2 * y) = 2 * y := by
  have ha : a = 2 * d - y := by
    calc a = (a + y) - y := by lib_int
      _ = 2 * d - y := by rw [h]
  rw [ha]
  exact ⟨by lib_int, by lib_int⟩

/-- **uniqueness**: the linear system 2 + 3j + 9k = X, k − j = Y has at most one solution. -/
theorem uniq (j k j' k' : Int) (h1 : 3 * j + 9 * k = 3 * j' + 9 * k') (h2 : k - j = k' - j') : j = j' ∧ k = k' := by
  have hk : k - k' = 0 := by
    apply twelve_cancel
    calc 12 * (k - k') = (3 * j + 9 * k) - (3 * j' + 9 * k') + 3 * ((k - j) - (k' - j')) := by lib_int
      _ = 0 := by rw [h1, h2]; lib_int
  have hj : j - j' = 0 := by
    calc j - j' = (k - k') - ((k - j) - (k' - j')) := by lib_int
      _ = 0 := by rw [hk, h2]; lib_int
  exact ⟨by calc j = (j - j') + j' := by lib_int
              _ = j' := by rw [hj]; lib_int,
         by calc k = (k - k') + k' := by lib_int
              _ = k' := by rw [hk]; lib_int⟩

/-- **existence (odd case)**: for y = 2e + 1, x = 3b − 5e, (j, k) = (−1 − b, −b + 2e) satisfies k − j = y and
    4x + y = −(2 + 3j + 9k) (uniqueness: uniq). -/
theorem ex_odd (b e : Int) :
    (-b + 2 * e) - (-1 - b) = 2 * e + 1 ∧ 4 * (3 * b - 5 * e) + (2 * e + 1) = -(2 + 3 * (-1 - b) + 9 * (-b + 2 * e)) :=
  ⟨by lib_int, by lib_int⟩

end Bij27w

#print axioms Bij27w.rot27
#print axioms Bij27w.even_rep
#print axioms Bij27w.even_x_mod3
#print axioms Bij27w.odd_rep
#print axioms Bij27w.even_inv
#print axioms Bij27w.odd_inv
#print axioms Bij27w.odd27
#print axioms Bij27w.odd7
#print axioms Bij27w.three_ne_one
#print axioms Bij27w.split3
#print axioms Bij27w.odd_sel
#print axioms Bij27w.twelve_cancel
#print axioms Bij27w.ex_even
#print axioms Bij27w.uniq
#print axioms Bij27w.ex_odd
