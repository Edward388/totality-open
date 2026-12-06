/-
  lang/EisPrim — T50, cycle 613: primary normalisation in ℤ[ω].

  Prim3 z :⇔ z ≡ 1 (mod 3), i.e. a ≡ 1, b ≡ 0 (mod 3) for z = a + bω. This class is closed under products, and for 3 ∤ N(α)
  exactly one of the six units u (±1, ±ω, ±ω²) makes uα primary (existence here):
    no3            3x ∉ {1, 2}
    res3           every integer is 3q, 3q + 1 or 3q − 1                       (GaussEuclid.rnd with M = 2)
    prim3_mul      Prim3 x, Prim3 y ⇒ Prim3 (xy)
    prim3_c3       Prim3 x ⇒ N(x) ≡ 1 (mod 3)
    normalize3     N(α) ≢ 0 (mod 3) ⇒ ∃ u, N(u) = 1 and Prim3 (uα)            (the nine residue classes of (a, b) mod 3)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.EisCoprime

namespace EisPrim

open FTAChain DetChain LibInt EisEuclid

def Prim3 (z : Int × Int) : Prop := ∃ e f : Int, z.1 = 3 * e + 1 ∧ z.2 = 3 * f
def C3 (x : Int) : Prop := ∃ k : Int, x = 3 * k + 1 ∨ x = 3 * k + 2

theorem no3_nat (n : Nat) : 3 * n ≠ 1 ∧ 3 * n ≠ 2 := by
  cases n with
  | zero => exact ⟨fun h => Nat.noConfusion h, fun h => Nat.noConfusion h⟩
  | succ n =>
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by lib_nat]
    exact ⟨fun h => Nat.noConfusion (Nat.succ.inj h), fun h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))⟩

theorem no3 (x : Int) : 3 * x ≠ 1 ∧ 3 * x ≠ 2 := by
  cases x with
  | ofNat n =>
    exact ⟨fun h => (no3_nat n).1 (Int.ofNat.inj h), fun h => (no3_nat n).2 (Int.ofNat.inj h)⟩
  | negSucc n => exact ⟨fun h => Int.noConfusion h, fun h => Int.noConfusion h⟩

theorem c3_ne (x K : Int) (hc : C3 x) (h : x = 3 * K) : False := by
  obtain ⟨k, hk | hk⟩ := hc
  · exact (no3 (K + -k)).1 (by rw [show 3 * (K + -k) = 3 * K + -(3 * k) by lib_int, ← h, hk]; lib_int)
  · exact (no3 (K + -k)).2 (by rw [show 3 * (K + -k) = 3 * K + -(3 * k) by lib_int, ← h, hk]; lib_int)

theorem res3 (a : Int) : ∃ q, a = 3 * q ∨ a = 3 * q + 1 ∨ a = 3 * q + -1 := by
  obtain ⟨q, r, h, hr⟩ := GaussEuclid.rnd a 2
  refine ⟨q, ?_⟩
  have e : a = 3 * q + r := by rw [h]; show q * 3 + r = 3 * q + r; lib_int
  cases r with
  | ofNat t =>
    cases t with
    | zero => exact Or.inl (by rw [e]; show 3 * q + 0 = 3 * q; lib_int)
    | succ t =>
      cases t with
      | zero => exact Or.inr (Or.inl e)
      | succ t =>
        exfalso
        have : 2 * (t + 2) ≤ 3 := hr
        rw [show 2 * (t + 2) = 2 * t + 1 + 3 by lib_nat] at this
        exact Nat.not_succ_le_self 3 (Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (2 * t)) 4) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) this))
  | negSucc t =>
    cases t with
    | zero => exact Or.inr (Or.inr e)
    | succ t =>
      exfalso
      have : 2 * (t + 2) ≤ 3 := hr
      rw [show 2 * (t + 2) = 2 * t + 1 + 3 by lib_nat] at this
      exact Nat.not_succ_le_self 3 (Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (2 * t)) 4) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) this))

theorem prim3_mul (x y : Int × Int) (hx : Prim3 x) (hy : Prim3 y) : Prim3 ((Cyclo3.cyc3 LibInt.intR).mul x y) := by
  obtain ⟨e, f, h1, h2⟩ := hx
  obtain ⟨g, h, h3, h4⟩ := hy
  refine ⟨3 * e * g + e + g + -(3 * f * h), (3 * e + 1) * h + f * (3 * g + 1) + -(3 * f * h), ?_, ?_⟩
  · show x.1 * y.1 + -(x.2 * y.2) = _; rw [h1, h2, h3, h4]; lib_int
  · show x.1 * y.2 + x.2 * y.1 + -(x.2 * y.2) = _; rw [h1, h2, h3, h4]; lib_int


theorem prim3_c3 (x : Int × Int) (hx : Prim3 x) : C3 (en x) := by
  obtain ⟨e, f, h1, h2⟩ := hx
  refine ⟨3 * e * e + 2 * e + -(3 * e * f) + -f + 3 * f * f, Or.inl ?_⟩
  unfold en; rw [h1, h2]; lib_int

/-- the six units. -/
theorem unit_mul1 (u1 u2 a b : Int) : ((Cyclo3.cyc3 LibInt.intR).mul (u1, u2) (a, b)).1 = u1 * a + -(u2 * b) := rfl
theorem unit_mul2 (u1 u2 a b : Int) : ((Cyclo3.cyc3 LibInt.intR).mul (u1, u2) (a, b)).2 = u1 * b + u2 * a + -(u2 * b) := rfl

/-- **Primary normalisation in ℤ[ω].** -/
theorem normalize3 (α : Int × Int) (hα : C3 (en α)) : ∃ u, en u = 1 ∧ Prim3 ((Cyclo3.cyc3 LibInt.intR).mul u α) := by
  obtain ⟨a, b⟩ := α
  obtain ⟨e, he⟩ := res3 a
  obtain ⟨f, hf⟩ := res3 b
  have hn : en (a, b) = a * a + -(a * b) + b * b := rfl
  rw [hn] at hα
  rcases he with ha | ha | ha <;> rcases hf with hb | hb | hb
  · exact (c3_ne _ (3 * (e * e + -(e * f) + f * f)) hα (by rw [ha, hb]; lib_int)).elim
  · -- (0, 1): u = ω² = (−1, −1)
    exact ⟨(-1, -1), rfl, f + -e, -e, by rw [unit_mul1, ha, hb]; lib_int, by rw [unit_mul2, ha, hb]; lib_int⟩
  · -- (0, −1): u = −ω² = (1, 1)
    exact ⟨(1, 1), rfl, e + -f, e, by rw [unit_mul1, ha, hb]; lib_int, by rw [unit_mul2, ha, hb]; lib_int⟩
  · -- (1, 0): u = 1
    exact ⟨(1, 0), rfl, e, f, by rw [unit_mul1, ha, hb]; lib_int, by rw [unit_mul2, ha, hb]; lib_int⟩
  · -- (1, 1): u = −ω = (0, −1)
    exact ⟨(0, -1), rfl, f, f + -e, by rw [unit_mul1, ha, hb]; lib_int, by rw [unit_mul2, ha, hb]; lib_int⟩
  · exact (c3_ne _ (3 * (e * e + -(e * f) + f * f) + 3 * e + -(3 * f) + 1) hα (by rw [ha, hb]; lib_int)).elim
  · -- (−1, 0): u = −1
    exact ⟨(-1, 0), rfl, -e, -f, by rw [unit_mul1, ha, hb]; lib_int, by rw [unit_mul2, ha, hb]; lib_int⟩
  · exact (c3_ne _ (3 * (e * e + -(e * f) + f * f) + -(3 * e) + 3 * f + 1) hα (by rw [ha, hb]; lib_int)).elim
  · -- (−1, −1): u = ω = (0, 1)
    exact ⟨(0, 1), rfl, -f, e + -f, by rw [unit_mul1, ha, hb]; lib_int, by rw [unit_mul2, ha, hb]; lib_int⟩

end EisPrim

#print axioms EisPrim.no3_nat
#print axioms EisPrim.no3
#print axioms EisPrim.c3_ne
#print axioms EisPrim.res3
#print axioms EisPrim.prim3_mul
#print axioms EisPrim.prim3_c3
#print axioms EisPrim.unit_mul1
#print axioms EisPrim.unit_mul2
#print axioms EisPrim.normalize3
