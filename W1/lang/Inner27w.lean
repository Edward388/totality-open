/-
  lang/Inner27w — T47, cycle 826 (27a weight-one factor, the inner direction): **for each (j, k), the (x, y) related to it is
  unique**, and when the exponent condition holds it exists:
    two_cancel     2c = 0 ⇒ c = 0 (Int constructors)
    RE_xy_uniq     RE x y j k ∧ RE x' y' j k ⇒ x = x' ∧ y = y'          (even relation of All27wE)
    RO_xy_uniq     RO x y j k ∧ RO x' y' j k ⇒ x = x' ∧ y = y'          (odd relation of All27wO)
    RE_of_even     k = j + 2e ⇒ RE (1 + 6j + 9e) e j k
    RO_of_odd      k = j + 2e + 1 ⇒ RO (−3 − 3j − 5e) (2e + 1) j k
  (with Bij27w.even_rep / odd_rep the exponent of (j, k) is then the value of the form at (x, y)).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.All27wO
import W1.lib.IntRing

namespace All27w

/-- **2c = 0 ⇒ c = 0.** -/
theorem two_cancel (c : Int) (h : 2 * c = 0) : c = 0 := by
  cases c with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m =>
      have h' : 2 * (m + 1) = 0 := Int.ofNat.inj (show Int.ofNat (2 * (m + 1)) = Int.ofNat 0 from h)
      have h2 : 2 * m + 1 + 1 = 0 := h'
      nomatch h2
  | negSucc m => exact Int.noConfusion (show Int.negSucc (2 * m + 1) = Int.ofNat 0 from h)

theorem RE_xy_uniq (x y x' y' j k : Int) (h : RE x y j k) (h' : RE x' y' j k) : x = x' ∧ y = y' := by
  have hx : x - x' = 0 := two_cancel _ (by
    calc 2 * (x - x') = 2 * x - 2 * x' := by lib_int
      _ = (2 + 3 * j + 9 * k) - (2 + 3 * j + 9 * k) := by rw [← h.1, ← h'.1]
      _ = 0 := by lib_int)
  have hy : y - y' = 0 := two_cancel _ (by
    calc 2 * (y - y') = 2 * y - 2 * y' := by lib_int
      _ = (k - j) - (k - j) := by rw [← h.2, ← h'.2]
      _ = 0 := by lib_int)
  exact ⟨by calc x = (x - x') + x' := by lib_int
              _ = x' := by rw [hx]; lib_int,
         by calc y = (y - y') + y' := by lib_int
              _ = y' := by rw [hy]; lib_int⟩

theorem RO_xy_uniq (x y x' y' j k : Int) (h : RO x y j k) (h' : RO x' y' j k) : x = x' ∧ y = y' := by
  have hy : y = y' := h.2.symm.trans h'.2
  have hx4 : 4 * (x - x') = 0 := by
    calc 4 * (x - x') = (4 * x + y) - (4 * x' + y') + (y' - y) := by lib_int
      _ = (-(2 + 3 * j + 9 * k)) - (-(2 + 3 * j + 9 * k)) + (y' - y) := by rw [h.1, h'.1]
      _ = y' - y := by lib_int
      _ = 0 := by rw [hy]; lib_int
  have hx : x - x' = 0 := two_cancel _ (two_cancel _ (by
    calc 2 * (2 * (x - x')) = 4 * (x - x') := by lib_int
      _ = 0 := hx4))
  exact ⟨by calc x = (x - x') + x' := by lib_int
              _ = x' := by rw [hx]; lib_int, hy⟩

theorem RE_of_even (j e : Int) : RE (1 + 6 * j + 9 * e) e j (j + 2 * e) :=
  And.intro (by lib_int) (by lib_int)

theorem RO_of_odd (j e : Int) : RO (-3 - 3 * j - 5 * e) (2 * e + 1) j (j + 2 * e + 1) :=
  And.intro (by lib_int) (by lib_int)

/-- the odd-side congruence x + y ≡ 1 (mod 3), y = 2e + 1, gives Bij27w's form x = 3b − 5e. -/
theorem odd_cond (x e t : Int) (h : x + (2 * e + 1) = 3 * t + 1) : x = 3 * (t + e) - 5 * e := by
  calc x = (x + (2 * e + 1)) - 2 * e - 1 := by lib_int
    _ = (3 * t + 1) - 2 * e - 1 := by rw [h]
    _ = 3 * (t + e) - 5 * e := by lib_int

/-- the (x, y) of an even (j, k) has x ≡ 1 (mod 3). -/
theorem even_x (j e : Int) : 1 + 6 * j + 9 * e = 3 * (2 * j + 3 * e) + 1 := by lib_int

/-- the (x, y) of an odd (j, k) has x + y ≡ 1 (mod 3). -/
theorem odd_xy (j e : Int) : (-3 - 3 * j - 5 * e) + (2 * e + 1) = 3 * (-1 - j - e) + 1 := by lib_int

end All27w

#print axioms All27w.two_cancel
#print axioms All27w.RE_xy_uniq
#print axioms All27w.RO_xy_uniq
#print axioms All27w.RE_of_even
#print axioms All27w.RO_of_odd
#print axioms All27w.odd_cond
#print axioms All27w.even_x
#print axioms All27w.odd_xy
