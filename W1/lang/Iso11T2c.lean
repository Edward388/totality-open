/-
  lang/Iso11T2c — T51 / G4 (b2), step (E1b-T2): **every element of a Quat11X class is M v** (converse of Iso11T2b):
  if the two parity conditions of the class hold for x = (a₁, a₂, b₁, b₂), then x = M v with v = K x / 2 integral
  (K = 2M⁻¹, open/E1bT2), written out after solving a₁, a₂ from the conditions (Chi11.sg_val).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.Chi11
import W1.lib.IntRing

namespace Iso11T2c

open All27w (sg)

theorem mem_M0 (a1 a2 b1 b2 : Int) (h1 : sg (a1 + (b1 + b2)) = 1) (h2 : sg (a2 + -b2) = 1) :
    ∃ v1 v2 v3 v4 : Int, a1 = (-1) * v1 + (-1) * v3 ∧ a2 = (-1) * v2 + (-1) * v4 ∧ b1 = (1) * v1 + (1) * v2 + (-1) * v3 + (-1) * v4 ∧ b2 = (-1) * v2 + (1) * v4 := by
  match Chi11.sg_val (a1 + (b1 + b2)), Chi11.sg_val (a2 + -b2) with
  | Or.inr ⟨h', _⟩, _ => exact absurd (h'.symm.trans h1) Chi11.mne
  | _, Or.inr ⟨h', _⟩ => exact absurd (h'.symm.trans h2) Chi11.mne
  | Or.inl ⟨_, q1, hq1⟩, Or.inl ⟨_, q2, hq2⟩ =>
    have ha1 : a1 = 2 * q1 - (b1 + b2) := by
      calc a1 = (a1 + (b1 + b2)) - (b1 + b2) := by lib_int
        _ = 2 * q1 - (b1 + b2) := by rw [hq1]
    have ha2 : a2 = 2 * q2 + b2 := by
      calc a2 = (a2 + -b2) + b2 := by lib_int
        _ = 2 * q2 + b2 := by rw [hq2]
    subst ha1
    subst ha2
    exact ⟨((-1) * q1 + (1) * b1 + (1) * b2), ((-1) * b2 + (-1) * q2), ((-1) * q1), ((-1) * q2), by lib_int, by lib_int, by lib_int, by lib_int⟩

theorem mem_M1 (a1 a2 b1 b2 : Int) (h1 : sg (b1 + a1) = 1) (h2 : sg (b2 + (a1 + a2)) = 1) :
    ∃ v1 v2 v3 v4 : Int, a1 = (-2) * v1 + (-1) * v2 + (-1) * v3 + (-1) * v4 ∧ a2 = (1) * v3 + (1) * v4 ∧ b1 = (1) * v2 + (1) * v3 + (-1) * v4 ∧ b2 = (-1) * v2 := by
  match Chi11.sg_val (b1 + a1), Chi11.sg_val (b2 + (a1 + a2)) with
  | Or.inr ⟨h', _⟩, _ => exact absurd (h'.symm.trans h1) Chi11.mne
  | _, Or.inr ⟨h', _⟩ => exact absurd (h'.symm.trans h2) Chi11.mne
  | Or.inl ⟨_, q1, hq1⟩, Or.inl ⟨_, q2, hq2⟩ =>
    have ha1 : a1 = 2 * q1 - b1 := by
      calc a1 = (b1 + a1) - b1 := by lib_int
        _ = 2 * q1 - b1 := by rw [hq1]
    have ha2 : a2 = 2 * q2 - b2 - a1 := by
      calc a2 = (b2 + (a1 + a2)) - b2 - a1 := by lib_int
        _ = 2 * q2 - b2 - a1 := by rw [hq2]
    rw [ha1] at ha2
    subst ha1
    subst ha2
    exact ⟨((-1) * q2 + (1) * b2), ((-1) * b2), ((-1) * q1 + (1) * b1 + (1) * q2), ((-1) * q1 + (1) * q2 + (-1) * b2), by lib_int, by lib_int, by lib_int, by lib_int⟩

theorem mem_M2 (a1 a2 b1 b2 : Int) (h1 : sg (b2 + a1) = 1) (h2 : sg (b1 + a2) = 1) :
    ∃ v1 v2 v3 v4 : Int, a1 = (-2) * v1 + (-1) * v2 ∧ a2 = (-1) * v3 + (-1) * v4 ∧ b1 = (1) * v3 + (-1) * v4 ∧ b2 = (1) * v2 := by
  match Chi11.sg_val (b2 + a1), Chi11.sg_val (b1 + a2) with
  | Or.inr ⟨h', _⟩, _ => exact absurd (h'.symm.trans h1) Chi11.mne
  | _, Or.inr ⟨h', _⟩ => exact absurd (h'.symm.trans h2) Chi11.mne
  | Or.inl ⟨_, q1, hq1⟩, Or.inl ⟨_, q2, hq2⟩ =>
    have ha1 : a1 = 2 * q1 - b2 := by
      calc a1 = (b2 + a1) - b2 := by lib_int
        _ = 2 * q1 - b2 := by rw [hq1]
    have ha2 : a2 = 2 * q2 - b1 := by
      calc a2 = (b1 + a2) - b1 := by lib_int
        _ = 2 * q2 - b1 := by rw [hq2]
    subst ha1
    subst ha2
    exact ⟨((-1) * q1), ((1) * b2), ((-1) * q2 + (1) * b1), ((-1) * q2), by lib_int, by lib_int, by lib_int, by lib_int⟩

end Iso11T2c

#print axioms Iso11T2c.mem_M0
#print axioms Iso11T2c.mem_M1
#print axioms Iso11T2c.mem_M2
