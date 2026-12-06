/-
  lang/Iso11T2f — T51 / G4 (b2), step (E1b-T2): **the principal class of the T₂ split is counted by q ⊕ q**.
  For x = (α, β) ∈ Λ with N x = 2n in the class (1 + j)Λ (cls0, the Quat11X parity conditions) and any weight G,
    Σ_(x ∈ box4 (24n)) [N x = 2n][cls0 x] G x = Σ_(v ∈ box4 (192n)) [q(v₁, v₂) + q(v₃, v₄) = n] G (M0 v)
  via BijCount.bij_count with φ = M0 (Iso11T2.norm_M0, Iso11T2b.cls_M0_i) and ψ = half ∘ K0 (Iso11T2c.mem_M0,
  Iso11T2g.kinv_M0_i, Half.half_eq), box bounds from Iso11T2e.quat_bound, Iso11T2d.lin4_le, Half.half_abs.
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.BijCount
import W1.lang.Half
import W1.lang.Iso11T2
import W1.lang.Iso11T2b
import W1.lang.Iso11T2c
import W1.lang.Iso11T2d
import W1.lang.Iso11T2e
import W1.lang.Iso11T2g
import W1.lib.IntRing

namespace Iso11T2f

open BijCount (P4 ZZ inB box4)
open FiniteRecChain (ite_pos' ite_neg')
open YMChain (sumK)
open Euc11 (en)
open All27w (sg)

/-- the reindexing map M0 (x = M0 v). -/
def mv0 (v : P4) : P4 :=
  (((-1) * v.1.1 + (-1) * v.2.1, (-1) * v.1.2 + (-1) * v.2.2),
   ((1) * v.1.1 + (1) * v.1.2 + (-1) * v.2.1 + (-1) * v.2.2, (-1) * v.1.2 + (1) * v.2.2))

/-- its inverse on the class, v = K0 x / 2. -/
def ps0 (x : P4) : P4 :=
  ((Half.half ((-1) * x.1.1 + (1) * x.2.1 + (1) * x.2.2), Half.half ((-1) * x.1.2 + (-1) * x.2.2)),
   (Half.half ((-1) * x.1.1 + (-1) * x.2.1 + (-1) * x.2.2), Half.half ((-1) * x.1.2 + (1) * x.2.2)))

def qn (x : P4) : Int := en x.1 + en x.2

abbrev cls0 (x : P4) : Prop := sg (x.1.1 + (x.2.1 + x.2.2)) = 1 ∧ sg (x.1.2 + -x.2.2) = 1

def P (n : Nat) (G : P4 → Int) (x : P4) : Int := if qn x = Int.ofNat (2 * n) ∧ cls0 x then G x else ZZ.zero
def Q (n : Nat) (G : P4 → Int) (v : P4) : Int := if qn v = Int.ofNat n then G (mv0 v) else ZZ.zero

theorem ps0_mv0 (v : P4) : ps0 (mv0 v) = v := by
  obtain ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩ := v
  exact Prod.ext (Prod.ext (Half.half_eq v1 _ (Iso11T2g.kinv_M0_1 v1 v2 v3 v4).symm)
      (Half.half_eq v2 _ (Iso11T2g.kinv_M0_2 v1 v2 v3 v4).symm))
    (Prod.ext (Half.half_eq v3 _ (Iso11T2g.kinv_M0_3 v1 v2 v3 v4).symm)
      (Half.half_eq v4 _ (Iso11T2g.kinv_M0_4 v1 v2 v3 v4).symm))

theorem qn_mv0 (v : P4) : qn (mv0 v) = 2 * qn v := by
  obtain ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩ := v
  exact Iso11T2.norm_M0 v1 v2 v3 v4

theorem cls_mv0 (v : P4) : cls0 (mv0 v) := by
  obtain ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩ := v
  exact ⟨Iso11T2b.cls_M0_1 v1 v2 v3 v4, Iso11T2b.cls_M0_2 v1 v2 v3 v4⟩

theorem mem_mv0 (x : P4) (h : cls0 x) : ∃ v, x = mv0 v := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := x
  obtain ⟨v1, v2, v3, v4, h1, h2, h3, h4⟩ := Iso11T2c.mem_M0 a1 a2 b1 b2 h.1 h.2
  subst h1
  subst h2
  subst h3
  subst h4
  exact ⟨((v1, v2), (v3, v4)), rfl⟩

theorem two_cancel (a b : Int) (h : 2 * a = 2 * b) : a = b :=
  (Half.half_dbl a).symm.trans ((congrArg Half.half h).trans (Half.half_dbl b))

theorem c0 : (0 : Int) = 0 ∨ (0 : Int) = 1 ∨ (0 : Int) = -1 ∨ (0 : Int) = 2 ∨ (0 : Int) = -2 := Or.inl rfl
theorem c1 : (1 : Int) = 0 ∨ (1 : Int) = 1 ∨ (1 : Int) = -1 ∨ (1 : Int) = 2 ∨ (1 : Int) = -2 := Or.inr (Or.inl rfl)
theorem cm1 : (-1 : Int) = 0 ∨ (-1 : Int) = 1 ∨ (-1 : Int) = -1 ∨ (-1 : Int) = 2 ∨ (-1 : Int) = -2 :=
  Or.inr (Or.inr (Or.inl rfl))

theorem row_bound (n : Nat) (d1 d2 d3 d4 a1 a2 b1 b2 : Int)
    (h1 : d1 = 0 ∨ d1 = 1 ∨ d1 = -1 ∨ d1 = 2 ∨ d1 = -2) (h2 : d2 = 0 ∨ d2 = 1 ∨ d2 = -1 ∨ d2 = 2 ∨ d2 = -2)
    (h3 : d3 = 0 ∨ d3 = 1 ∨ d3 = -1 ∨ d3 = 2 ∨ d3 = -2) (h4 : d4 = 0 ∨ d4 = 1 ∨ d4 = -1 ∨ d4 = 2 ∨ d4 = -2)
    (k1 : Int.natAbs a1 ≤ 24 * n) (k2 : Int.natAbs a2 ≤ 24 * n) (k3 : Int.natAbs b1 ≤ 24 * n) (k4 : Int.natAbs b2 ≤ 24 * n) :
    Int.natAbs (Half.half (d1 * a1 + d2 * a2 + d3 * b1 + d4 * b2)) ≤ 192 * n :=
  Nat.le_trans (Half.half_abs _) (Nat.le_trans (Iso11T2d.lin4_le d1 d2 d3 d4 a1 a2 b1 b2 h1 h2 h3 h4)
    (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add k1 k2) k3) k4))
      (Nat.le_of_eq (by lib_nat))))

theorem ps0_bound (n : Nat) (a1 a2 b1 b2 : Int)
    (k1 : Int.natAbs a1 ≤ 24 * n) (k2 : Int.natAbs a2 ≤ 24 * n) (k3 : Int.natAbs b1 ≤ 24 * n) (k4 : Int.natAbs b2 ≤ 24 * n) :
    inB (192 * n) (ps0 ((a1, a2), (b1, b2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Int.natAbs (Half.half ((-1) * a1 + (1) * b1 + (1) * b2)) ≤ 192 * n
    rw [show (-1) * a1 + (1) * b1 + (1) * b2 = (-1) * a1 + 0 * a2 + 1 * b1 + 1 * b2 by lib_int]
    exact row_bound n _ _ _ _ a1 a2 b1 b2 cm1 c0 c1 c1 k1 k2 k3 k4
  · show Int.natAbs (Half.half ((-1) * a2 + (-1) * b2)) ≤ 192 * n
    rw [show (-1) * a2 + (-1) * b2 = 0 * a1 + (-1) * a2 + 0 * b1 + (-1) * b2 by lib_int]
    exact row_bound n _ _ _ _ a1 a2 b1 b2 c0 cm1 c0 cm1 k1 k2 k3 k4
  · show Int.natAbs (Half.half ((-1) * a1 + (-1) * b1 + (-1) * b2)) ≤ 192 * n
    rw [show (-1) * a1 + (-1) * b1 + (-1) * b2 = (-1) * a1 + 0 * a2 + (-1) * b1 + (-1) * b2 by lib_int]
    exact row_bound n _ _ _ _ a1 a2 b1 b2 cm1 c0 cm1 cm1 k1 k2 k3 k4
  · show Int.natAbs (Half.half ((-1) * a2 + (1) * b2)) ≤ 192 * n
    rw [show (-1) * a2 + (1) * b2 = 0 * a1 + (-1) * a2 + 0 * b1 + 1 * b2 by lib_int]
    exact row_bound n _ _ _ _ a1 a2 b1 b2 c0 cm1 c0 c1 k1 k2 k3 k4

/-- norm 2n ⇒ every coordinate is at most 24n. -/
theorem coord_bound (n : Nat) (x : P4) (h : qn x = Int.ofNat (2 * n)) :
    Int.natAbs x.1.1 ≤ 24 * n ∧ Int.natAbs x.1.2 ≤ 24 * n ∧ Int.natAbs x.2.1 ≤ 24 * n ∧ Int.natAbs x.2.2 ≤ 24 * n := by
  have t : 12 * (2 * n) = 24 * n := by lib_nat
  obtain ⟨b1, b2, b3, b4⟩ := Iso11T2e.quat_bound x.1 x.2 (2 * n) h
  exact ⟨Nat.le_trans b1 (Nat.le_of_eq t), Nat.le_trans b2 (Nat.le_of_eq t),
    Nat.le_trans b3 (Nat.le_of_eq t), Nat.le_trans b4 (Nat.le_of_eq t)⟩

theorem two_ofNat (n : Nat) : 2 * Int.ofNat n = Int.ofNat (2 * n) := rfl

/-- **the principal class of norm 2n is counted by q ⊕ q at level n.** -/
theorem cls0_count (n : Nat) (G : P4 → Int) :
    sumK ZZ (P n G) (box4 (24 * n)) = sumK ZZ (Q n G) (box4 (192 * n)) := by
  refine BijCount.bij_count (24 * n) (192 * n) (P n G) (Q n G) ps0 mv0 ?_ ?_
  · intro x hp
    have hc : qn x = Int.ofNat (2 * n) ∧ cls0 x := by
      by_cases h : qn x = Int.ofNat (2 * n) ∧ cls0 x
      · exact h
      · exact (hp (ite_neg' _ _ h)).elim
    obtain ⟨v, hv⟩ := mem_mv0 x hc.2
    have hψ : ps0 x = v := by rw [hv]; exact ps0_mv0 v
    have e : 2 * qn v = 2 * Int.ofNat n :=
      (qn_mv0 v).symm.trans ((congrArg qn hv).symm.trans (hc.1.trans (two_ofNat n).symm))
    have hq : qn v = Int.ofNat n := two_cancel _ _ e
    obtain ⟨k1, k2, k3, k4⟩ := coord_bound n x hc.1
    refine ⟨?_, by rw [hψ]; exact hv.symm, ?_⟩
    · obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := x
      exact ps0_bound n a1 a2 b1 b2 k1 k2 k3 k4
    · rw [hψ]
      show (if qn v = Int.ofNat n then G (mv0 v) else ZZ.zero) =
        (if qn x = Int.ofNat (2 * n) ∧ cls0 x then G x else ZZ.zero)
      rw [ite_pos' _ _ hq, ite_pos' _ _ hc, hv]
  · intro v hq'
    have hq : qn v = Int.ofNat n := by
      by_cases h : qn v = Int.ofNat n
      · exact h
      · exact (hq' (ite_neg' _ _ h)).elim
    have e : qn (mv0 v) = Int.ofNat (2 * n) := (qn_mv0 v).trans (by rw [hq] <;> rfl)
    obtain ⟨k1, k2, k3, k4⟩ := coord_bound n (mv0 v) e
    refine ⟨⟨k1, k2, k3, k4⟩, ps0_mv0 v, ?_⟩
    show (if qn (mv0 v) = Int.ofNat (2 * n) ∧ cls0 (mv0 v) then G (mv0 v) else ZZ.zero) =
      (if qn v = Int.ofNat n then G (mv0 v) else ZZ.zero)
    rw [ite_pos' _ _ (⟨e, cls_mv0 v⟩ : qn (mv0 v) = Int.ofNat (2 * n) ∧ cls0 (mv0 v)), ite_pos' _ _ hq]

end Iso11T2f

#print axioms Iso11T2f.mv0
#print axioms Iso11T2f.ps0
#print axioms Iso11T2f.qn
#print axioms Iso11T2f.P
#print axioms Iso11T2f.Q
#print axioms Iso11T2f.ps0_mv0
#print axioms Iso11T2f.qn_mv0
#print axioms Iso11T2f.cls_mv0
#print axioms Iso11T2f.mem_mv0
#print axioms Iso11T2f.two_cancel
#print axioms Iso11T2f.c0
#print axioms Iso11T2f.c1
#print axioms Iso11T2f.cm1
#print axioms Iso11T2f.row_bound
#print axioms Iso11T2f.ps0_bound
#print axioms Iso11T2f.coord_bound
#print axioms Iso11T2f.two_ofNat
#print axioms Iso11T2f.cls0_count
