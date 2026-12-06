/-
  lib/IntOrder.lean — T46 shared library, cycle 62: the order of the integers as a positive cone (without axioms).

    intPos : LibCS.Pos intR          nn x := ∃ n, x = ofNat n
    int_total, int_antisymm          x ≥ 0 ∨ −x ≥ 0;  x ≥ 0, −x ≥ 0 ⇒ x = 0
    le_iff_core                      core a ≤ b  ↔  LibGron.le intR intPos a b
  So the cone theorems of lib (Cauchy–Schwarz, Chebyshev, Grönwall, Bernoulli …) apply to core integer inequalities as they are.
  (Most core Int.le lemmas use propext, so only the definition of Int.NonNeg is used here.)

  Lean 4 core, hand proofs, no axioms.
-/
import W3.lib.OField
import W3.lib.IntRing

namespace LibIntOrder
open DetChain LibRing LibInt LibCS LibGron

theorem nn_ofNat_mul (a b : Nat) : Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := rfl

/-- x·x ≥ 0. -/
theorem sq_nonneg' : ∀ x : Int, ∃ n, intR.mul x x = Int.ofNat n
  | .ofNat a => ⟨a * a, rfl⟩
  | .negSucc a => ⟨(a + 1) * (a + 1), rfl⟩

def intPos : Pos intR where
  nn x := ∃ n, x = Int.ofNat n
  nn_sq x := let ⟨n, h⟩ := sq_nonneg' x; ⟨n, h⟩
  nn_add a b := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by rw [hm, hn]; rfl⟩
  nn_mul a b := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m * n, by rw [hm, hn]; rfl⟩
  nn_zero := ⟨0, rfl⟩

theorem int_total (x : Int) : intPos.nn x ∨ intPos.nn (intR.neg x) := by
  cases x with
  | ofNat n => exact Or.inl ⟨n, rfl⟩
  | negSucc n => exact Or.inr ⟨n + 1, rfl⟩

theorem int_antisymm (x : Int) (h1 : intPos.nn x) (h2 : intPos.nn (intR.neg x)) : x = 0 := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  rw [hm] at hn
  cases m with
  | zero => rw [hm]; rfl
  | succ m =>
    have : Int.negSucc m = Int.ofNat n := hn
    exact Int.noConfusion this

theorem nonneg_ofNat {x : Int} (h : Int.NonNeg x) : ∃ n, x = Int.ofNat n := by
  cases h with
  | mk n => exact ⟨n, rfl⟩

/-- **Agrees with core ≤.** -/
theorem le_iff_core (a b : Int) : a ≤ b ↔ le intR intPos a b := by
  constructor
  · intro h
    have h' : Int.NonNeg (b - a) := h
    exact nonneg_ofNat h'
  · intro ⟨n, hn⟩
    show Int.NonNeg (b - a)
    have e : b - a = Int.ofNat n := hn
    rw [e]; exact Int.NonNeg.mk n

/-- Test: a cone theorem on a core inequality — 2ab ≤ a² + b². (rw [le_iff_core] brings in propext, so .2 is used.) -/
theorem amgm_int (a b : Int) : 2 * (a * b) ≤ a * a + b * b :=
  (le_iff_core _ _).2 (amgm2 intR intPos a b)

end LibIntOrder

#print axioms LibIntOrder.int_total
#print axioms LibIntOrder.int_antisymm
#print axioms LibIntOrder.le_iff_core
#print axioms LibIntOrder.amgm_int
