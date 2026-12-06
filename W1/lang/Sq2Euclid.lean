/-
  lang/Sq2Euclid — T48/T50, cycle 626: ℤ[√−2] is Euclidean: division with remainder, gcd as a combination, and Euclid's lemma.

  ℤ[√−2] = Quad.quad ℤ (−2) (pairs a + b√−2), N(a + b√−2) = a² + 2b², conjugate a − b√−2:
    nrm_cast       (nrm z : ℤ) = N(z) (nrm = |a|² + 2|b|² in ℕ);   en_mul   N(xy) = N(x)N(y)
    edivr          β ≠ 0:  α = qβ + ρ with nrm ρ < nrm β   (round αβ̄ / N(β) componentwise; 4N(r) ≤ 3N(β)²)
    egcd_exists    d = xα + yβ dividing α and β
    eeuclid        xα + yβ = 1 and α | βγ ⇒ α | γ
  The ℤ[√−2] analogue of GaussEuclid/EisEuclid.
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Quad
import W1.lang.GaussEuclid

namespace Sq2Euclid

open FTAChain DetChain LibInt


def en (z : Int × Int) : Int := z.1 * z.1 + 2 * (z.2 * z.2)
def nrm (z : Int × Int) : Nat := Int.natAbs z.1 * Int.natAbs z.1 + 2 * (Int.natAbs z.2 * Int.natAbs z.2)
def cj (z : Int × Int) : Int × Int := (z.1, -z.2)
def Dvd' (a b : Int × Int) : Prop := ∃ c, b = (Quad.quad LibInt.intR (-2)).mul a c

theorem nrm_cast (z : Int × Int) : Int.ofNat (nrm z) = en z := by
  show Int.ofNat (Int.natAbs z.1 * Int.natAbs z.1) + 2 * Int.ofNat (Int.natAbs z.2 * Int.natAbs z.2) = _
  rw [GaussEuclid.nas, GaussEuclid.nas]; rfl

theorem mul_cj (z : Int × Int) : (Quad.quad LibInt.intR (-2)).mul z (cj z) = (en z, 0) := by
  apply Prod.ext
  · show z.1 * z.1 + -2 * (z.2 * -z.2) = z.1 * z.1 + 2 * (z.2 * z.2)
    lib_int
  · show z.1 * -z.2 + z.2 * z.1 = 0
    lib_int

theorem en_mul (x y : Int × Int) : en ((Quad.quad LibInt.intR (-2)).mul x y) = en x * en y := by
  show (x.1 * y.1 + -2 * (x.2 * y.2)) * (x.1 * y.1 + -2 * (x.2 * y.2)) + 2 * ((x.1 * y.2 + x.2 * y.1) * (x.1 * y.2 + x.2 * y.1)) =
    (x.1 * x.1 + 2 * (x.2 * x.2)) * (y.1 * y.1 + 2 * (y.2 * y.2))
  lib_int

theorem en_cj (z : Int × Int) : en (cj z) = en z := by
  show z.1 * z.1 + 2 * (-z.2 * -z.2) = z.1 * z.1 + 2 * (z.2 * z.2)
  lib_int

/-- **Division with remainder in ℤ[ω].** -/
theorem edivr (α β : Int × Int) (M : Nat) (hβ : nrm β = M + 1) :
    ∃ q, nrm ((Quad.quad LibInt.intR (-2)).add α ((Quad.quad LibInt.intR (-2)).neg ((Quad.quad LibInt.intR (-2)).mul q β))) < M + 1 := by
  have hN : en β = Int.ofNat (M + 1) := by rw [← nrm_cast, hβ]
  match GaussEuclid.rnd ((Quad.quad LibInt.intR (-2)).mul α (cj β)).1 M, GaussEuclid.rnd ((Quad.quad LibInt.intR (-2)).mul α (cj β)).2 M with
  | ⟨q1, r1, h1, b1⟩, ⟨q2, r2, h2, b2⟩ =>
    refine ⟨(q1, q2), ?_⟩
    generalize hρ : (Quad.quad LibInt.intR (-2)).add α ((Quad.quad LibInt.intR (-2)).neg ((Quad.quad LibInt.intR (-2)).mul (q1, q2) β)) = ρ
    have hρc : (Quad.quad LibInt.intR (-2)).mul ρ (cj β) = (r1, r2) := by
      rw [← hρ]
      have e : (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).add α ((Quad.quad LibInt.intR (-2)).neg ((Quad.quad LibInt.intR (-2)).mul (q1, q2) β))) (cj β) = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul α (cj β)) ((Quad.quad LibInt.intR (-2)).neg ((Quad.quad LibInt.intR (-2)).mul (q1, q2) ((Quad.quad LibInt.intR (-2)).mul β (cj β)))) := by lib_ring
      rw [e, mul_cj, hN]
      apply Prod.ext
      · show ((Quad.quad LibInt.intR (-2)).mul α (cj β)).1 + -(q1 * Int.ofNat (M + 1) + -2 * (q2 * 0)) = r1
        rw [h1]; lib_int
      · show ((Quad.quad LibInt.intR (-2)).mul α (cj β)).2 + -(q1 * 0 + q2 * Int.ofNat (M + 1)) = r2
        rw [h2]; lib_int
    have hn : en ρ * Int.ofNat (M + 1) = en (r1, r2) := by
      rw [← hN, ← en_cj β, ← en_mul, hρc]
    have hnN : nrm ρ * (M + 1) = nrm (r1, r2) := by
      apply Int.ofNat.inj
      show Int.ofNat (nrm ρ) * Int.ofNat (M + 1) = Int.ofNat (nrm (r1, r2))
      rw [nrm_cast, nrm_cast]; exact hn
    have hb : nrm (r1, r2) = Int.natAbs r1 * Int.natAbs r1 + 2 * (Int.natAbs r2 * Int.natAbs r2) := rfl
    generalize Int.natAbs r1 = A at hb b1
    generalize Int.natAbs r2 = B at hb b2
    have hle : (M + 1) * (4 * nrm ρ) ≤ (M + 1) * (3 * (M + 1)) := by
      calc (M + 1) * (4 * nrm ρ) = 4 * nrm (r1, r2) := by rw [← hnN]; lib_nat
        _ = (2 * A) * (2 * A) + (2 * B) * (2 * B) + (2 * B) * (2 * B) := by rw [hb]; lib_nat
        _ ≤ (M + 1) * (M + 1) + (M + 1) * (M + 1) + (M + 1) * (M + 1) :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul b1 b1) (Nat.mul_le_mul b2 b2)) (Nat.mul_le_mul b2 b2)
        _ = (M + 1) * (3 * (M + 1)) := by lib_nat
    have h4 := Nat.le_of_mul_le_mul_left hle (Nat.zero_lt_succ M)
    cases Nat.lt_or_ge (nrm ρ) (M + 1) with
    | inl h => exact h
    | inr h =>
      exfalso
      have : 4 * (M + 1) ≤ 3 * (M + 1) := Nat.le_trans (Nat.mul_le_mul_left 4 h) h4
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (show 3 * (M + 1) < 4 * (M + 1) by
        rw [show 4 * (M + 1) = 3 * (M + 1) + (M + 1) by lib_nat]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) this)

theorem nrm_zero (z : Int × Int) (h : nrm z = 0) : z = (Quad.quad LibInt.intR (-2)).zero := by
  have h' : Int.natAbs z.1 * Int.natAbs z.1 + 2 * (Int.natAbs z.2 * Int.natAbs z.2) = 0 := h
  have h1 : Int.natAbs z.1 * Int.natAbs z.1 = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h')) (Nat.zero_le _)
  have h2 : 2 * (Int.natAbs z.2 * Int.natAbs z.2) = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h')) (Nat.zero_le _)
  have h2' : Int.natAbs z.2 * Int.natAbs z.2 = 0 := by cases nat_mul_zero _ _ h2 with | inl e => exact Nat.noConfusion e | inr e => exact e
  have a1 : z.1 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ h1 with | inl e => exact e | inr e => exact e)
  have a2 : z.2 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ h2' with | inl e => exact e | inr e => exact e)
  exact Prod.ext a1 a2

theorem egcd_base (α β : Int × Int) (hb : β = (Quad.quad LibInt.intR (-2)).zero) :
    ∃ d x y, d = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul x α) ((Quad.quad LibInt.intR (-2)).mul y β) ∧ Dvd' d α ∧ Dvd' d β :=
  ⟨α, (Quad.quad LibInt.intR (-2)).one, (Quad.quad LibInt.intR (-2)).zero, by rw [hb]; lib_ring, ⟨(Quad.quad LibInt.intR (-2)).one, by lib_ring⟩, ⟨(Quad.quad LibInt.intR (-2)).zero, by rw [hb]; lib_ring⟩⟩

/-- **gcd as a combination in ℤ[ω].** -/
theorem egcd_exists : ∀ G (α β : Int × Int), nrm β ≤ G →
    ∃ d x y, d = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul x α) ((Quad.quad LibInt.intR (-2)).mul y β) ∧ Dvd' d α ∧ Dvd' d β
  | 0, α, β, hG => egcd_base α β (nrm_zero β (Nat.le_antisymm hG (Nat.zero_le _)))
  | G + 1, α, β, hG => by
    cases h : nrm β with
    | zero => exact egcd_base α β (nrm_zero β h)
    | succ M =>
        match edivr α β M h with
        | ⟨q, hq⟩ =>
          have hρ : nrm ((Quad.quad LibInt.intR (-2)).add α ((Quad.quad LibInt.intR (-2)).neg ((Quad.quad LibInt.intR (-2)).mul q β))) ≤ G :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hq (Nat.le_trans (Nat.le_of_eq h.symm) hG))
          match egcd_exists G β _ hρ with
          | ⟨d, x, y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
            refine ⟨d, y, (Quad.quad LibInt.intR (-2)).add x ((Quad.quad LibInt.intR (-2)).neg ((Quad.quad LibInt.intR (-2)).mul y q)), by rw [hd]; lib_ring, ⟨(Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul q c1) c2, ?_⟩, ⟨c1, hc1⟩⟩
            have e : α = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul q β) ((Quad.quad LibInt.intR (-2)).add α ((Quad.quad LibInt.intR (-2)).neg ((Quad.quad LibInt.intR (-2)).mul q β))) := by lib_ring
            rw [e, hc2, hc1]
            lib_ring

/-- **Euclid's lemma in ℤ[ω].** -/
theorem eeuclid (α β γ x y : Int × Int) (h1 : (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul x α) ((Quad.quad LibInt.intR (-2)).mul y β) = (Quad.quad LibInt.intR (-2)).one) (h : Dvd' α ((Quad.quad LibInt.intR (-2)).mul β γ)) : Dvd' α γ :=
  match h with
  | ⟨c, hc⟩ => ⟨(Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul x γ) ((Quad.quad LibInt.intR (-2)).mul y c), by
      calc γ = (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul x α) ((Quad.quad LibInt.intR (-2)).mul y β)) γ := by rw [h1]; lib_ring
        _ = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul x α) γ) ((Quad.quad LibInt.intR (-2)).mul y ((Quad.quad LibInt.intR (-2)).mul β γ)) := by lib_ring
        _ = (Quad.quad LibInt.intR (-2)).mul α ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul x γ) ((Quad.quad LibInt.intR (-2)).mul y c)) := by rw [hc]; lib_ring⟩

end Sq2Euclid

#print axioms Sq2Euclid.nrm_cast
#print axioms Sq2Euclid.mul_cj
#print axioms Sq2Euclid.en_mul
#print axioms Sq2Euclid.en_cj
#print axioms Sq2Euclid.edivr
#print axioms Sq2Euclid.nrm_zero
#print axioms Sq2Euclid.egcd_base
#print axioms Sq2Euclid.egcd_exists
#print axioms Sq2Euclid.eeuclid
