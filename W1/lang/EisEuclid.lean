/-
  lang/EisEuclid — T50, cycle 611: ℤ[ω] is Euclidean: division with remainder, gcd as a combination, and Euclid's lemma.

  ℤ[ω] = Cyclo3.cyc3 ℤ (pairs a + bω, ω² = −1 − ω), N(a + bω) = a² − ab + b², conjugate (a − b) − bω:
    en_rep         N(z) = c ∈ ℕ with c ≤ A² + B² + AB   (A = |a|, B = |b|; sign cases, no natAbs_mul)
    nrm_cast       (nrm z : ℤ) = N(z);   en_mul   N(xy) = N(x)N(y)
    edivr          β ≠ 0:  α = qβ + ρ with nrm ρ < nrm β   (round αβ̄ / N(β) componentwise; 4N(r) ≤ 3N(β)²)
    egcd_exists    d = xα + yβ dividing α and β
    eeuclid        xα + yβ = 1 and α | βγ ⇒ α | γ
  The ℤ[ω] analogue of GaussEuclid: the input for unique splitting by coprime norms and the multiplicativity of the
  Hecke theta series of ℚ(√−3).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Cyclo3
import W1.lang.GaussEuclid

namespace EisEuclid

open FTAChain DetChain LibInt


def en (z : Int × Int) : Int := z.1 * z.1 + -(z.1 * z.2) + z.2 * z.2
def nrm (z : Int × Int) : Nat := Int.natAbs (en z)
def cj (z : Int × Int) : Int × Int := (z.1 + -z.2, -z.2)
def Dvd' (a b : Int × Int) : Prop := ∃ c, b = (Cyclo3.cyc3 LibInt.intR).mul a c

theorem sgn (x : Int) : x = Int.ofNat (Int.natAbs x) ∨ x = -Int.ofNat (Int.natAbs x) := by
  cases x with
  | ofNat n => exact Or.inl rfl
  | negSucc n => exact Or.inr rfl

theorem le_dest (a b : Nat) (h : a ≤ b) : ∃ c, c + a = b := by
  induction h with
  | refl => exact ⟨0, Nat.zero_add a⟩
  | step _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1, by rw [← hc]; lib_nat⟩

theorem ab_le (A B : Nat) : A * B ≤ A * A + B * B := by
  cases Nat.le_total A B with
  | inl h => exact Nat.le_trans (Nat.mul_le_mul_right B h) (Nat.le_add_left _ _)
  | inr h => exact Nat.le_trans (Nat.mul_le_mul_left A h) (Nat.le_add_right _ _)

theorem en_rep (z : Int × Int) : ∃ c : Nat, en z = Int.ofNat c ∧
    c ≤ Int.natAbs z.1 * Int.natAbs z.1 + Int.natAbs z.2 * Int.natAbs z.2 + Int.natAbs z.1 * Int.natAbs z.2 := by
  generalize hA : Int.natAbs z.1 = A
  generalize hB : Int.natAbs z.2 = B
  obtain ⟨c, hc⟩ := le_dest _ _ (ab_le A B)
  have e : Int.ofNat c + Int.ofNat A * Int.ofNat B = Int.ofNat A * Int.ofNat A + Int.ofNat B * Int.ofNat B := congrArg Int.ofNat hc
  have same : en z = Int.ofNat A * Int.ofNat A + Int.ofNat B * Int.ofNat B + -(Int.ofNat A * Int.ofNat B) → ∃ c : Nat, en z = Int.ofNat c ∧ c ≤ A * A + B * B + A * B :=
    fun h => ⟨c, by rw [h, ← e]; lib_int, Nat.le_trans (Nat.le_trans (Nat.le_add_right c (A * B)) (Nat.le_of_eq hc)) (Nat.le_add_right _ _)⟩
  have opp : en z = Int.ofNat A * Int.ofNat A + Int.ofNat B * Int.ofNat B + Int.ofNat A * Int.ofNat B → ∃ c : Nat, en z = Int.ofNat c ∧ c ≤ A * A + B * B + A * B :=
    fun h => ⟨A * A + B * B + A * B, h, Nat.le_refl _⟩
  unfold en
  rcases sgn z.1 with h1 | h1 <;> rcases sgn z.2 with h2 | h2 <;> rw [hA] at h1 <;> rw [hB] at h2
  · exact same (by unfold en; rw [h1, h2]; lib_int)
  · exact opp (by unfold en; rw [h1, h2]; lib_int)
  · exact opp (by unfold en; rw [h1, h2]; lib_int)
  · exact same (by unfold en; rw [h1, h2]; lib_int)

theorem nrm_cast (z : Int × Int) : Int.ofNat (nrm z) = en z := by
  obtain ⟨c, hc, _⟩ := en_rep z
  unfold nrm; rw [hc]; rfl

theorem nrm_le (z : Int × Int) : nrm z ≤ Int.natAbs z.1 * Int.natAbs z.1 + Int.natAbs z.2 * Int.natAbs z.2 + Int.natAbs z.1 * Int.natAbs z.2 := by
  obtain ⟨c, hc, hle⟩ := en_rep z
  unfold nrm; rw [hc]; exact hle

theorem mul_cj (z : Int × Int) : (Cyclo3.cyc3 LibInt.intR).mul z (cj z) = (en z, 0) := by
  apply Prod.ext
  · show z.1 * (z.1 + -z.2) + -(z.2 * -z.2) = z.1 * z.1 + -(z.1 * z.2) + z.2 * z.2
    lib_int
  · show z.1 * -z.2 + z.2 * (z.1 + -z.2) + -(z.2 * -z.2) = 0
    lib_int

theorem en_mul (x y : Int × Int) : en ((Cyclo3.cyc3 LibInt.intR).mul x y) = en x * en y := by
  show (x.1 * y.1 + -(x.2 * y.2)) * (x.1 * y.1 + -(x.2 * y.2)) + -((x.1 * y.1 + -(x.2 * y.2)) * (x.1 * y.2 + x.2 * y.1 + -(x.2 * y.2)))
      + (x.1 * y.2 + x.2 * y.1 + -(x.2 * y.2)) * (x.1 * y.2 + x.2 * y.1 + -(x.2 * y.2)) =
    (x.1 * x.1 + -(x.1 * x.2) + x.2 * x.2) * (y.1 * y.1 + -(y.1 * y.2) + y.2 * y.2)
  lib_int

theorem en_cj (z : Int × Int) : en (cj z) = en z := by
  show (z.1 + -z.2) * (z.1 + -z.2) + -((z.1 + -z.2) * -z.2) + -z.2 * -z.2 = z.1 * z.1 + -(z.1 * z.2) + z.2 * z.2
  lib_int

/-- **Division with remainder in ℤ[ω].** -/
theorem edivr (α β : Int × Int) (M : Nat) (hβ : nrm β = M + 1) :
    ∃ q, nrm ((Cyclo3.cyc3 LibInt.intR).add α ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul q β))) < M + 1 := by
  have hN : en β = Int.ofNat (M + 1) := by rw [← nrm_cast, hβ]
  match GaussEuclid.rnd ((Cyclo3.cyc3 LibInt.intR).mul α (cj β)).1 M, GaussEuclid.rnd ((Cyclo3.cyc3 LibInt.intR).mul α (cj β)).2 M with
  | ⟨q1, r1, h1, b1⟩, ⟨q2, r2, h2, b2⟩ =>
    refine ⟨(q1, q2), ?_⟩
    generalize hρ : (Cyclo3.cyc3 LibInt.intR).add α ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul (q1, q2) β)) = ρ
    have hρc : (Cyclo3.cyc3 LibInt.intR).mul ρ (cj β) = (r1, r2) := by
      rw [← hρ]
      have e : (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add α ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul (q1, q2) β))) (cj β) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul α (cj β)) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul (q1, q2) ((Cyclo3.cyc3 LibInt.intR).mul β (cj β)))) := by lib_ring
      rw [e, mul_cj, hN]
      apply Prod.ext
      · show ((Cyclo3.cyc3 LibInt.intR).mul α (cj β)).1 + -(q1 * Int.ofNat (M + 1) + -(q2 * 0)) = r1
        rw [h1]; lib_int
      · show ((Cyclo3.cyc3 LibInt.intR).mul α (cj β)).2 + -(q1 * 0 + q2 * Int.ofNat (M + 1) + -(q2 * 0)) = r2
        rw [h2]; lib_int
    have hn : en ρ * Int.ofNat (M + 1) = en (r1, r2) := by
      rw [← hN, ← en_cj β, ← en_mul, hρc]
    have hnN : nrm ρ * (M + 1) = nrm (r1, r2) := by
      apply Int.ofNat.inj
      show Int.ofNat (nrm ρ) * Int.ofNat (M + 1) = Int.ofNat (nrm (r1, r2))
      rw [nrm_cast, nrm_cast]; exact hn
    have hb := nrm_le (r1, r2)
    generalize Int.natAbs r1 = A at hb b1
    generalize Int.natAbs r2 = B at hb b2
    have hle : (M + 1) * (4 * nrm ρ) ≤ (M + 1) * (3 * (M + 1)) := by
      calc (M + 1) * (4 * nrm ρ) = 4 * nrm (r1, r2) := by rw [← hnN]; lib_nat
        _ ≤ 4 * (A * A + B * B + A * B) := Nat.mul_le_mul_left 4 hb
        _ = (2 * A) * (2 * A) + (2 * B) * (2 * B) + (2 * A) * (2 * B) := by lib_nat
        _ ≤ (M + 1) * (M + 1) + (M + 1) * (M + 1) + (M + 1) * (M + 1) :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul b1 b1) (Nat.mul_le_mul b2 b2)) (Nat.mul_le_mul b1 b2)
        _ = (M + 1) * (3 * (M + 1)) := by lib_nat
    have h4 := Nat.le_of_mul_le_mul_left hle (Nat.zero_lt_succ M)
    cases Nat.lt_or_ge (nrm ρ) (M + 1) with
    | inl h => exact h
    | inr h =>
      exfalso
      have : 4 * (M + 1) ≤ 3 * (M + 1) := Nat.le_trans (Nat.mul_le_mul_left 4 h) h4
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (show 3 * (M + 1) < 4 * (M + 1) by
        rw [show 4 * (M + 1) = 3 * (M + 1) + (M + 1) by lib_nat]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) this)

theorem nrm_zero (z : Int × Int) (h : nrm z = 0) : z = (Cyclo3.cyc3 LibInt.intR).zero := by
  have hen : en z = 0 := by rw [← nrm_cast, h]; rfl
  have h4 : Int.ofNat (Int.natAbs (2 * z.1 + -z.2) * Int.natAbs (2 * z.1 + -z.2) + (Int.natAbs z.2 * Int.natAbs z.2 + (Int.natAbs z.2 * Int.natAbs z.2 + Int.natAbs z.2 * Int.natAbs z.2))) = Int.ofNat 0 := by
    show Int.ofNat (Int.natAbs (2 * z.1 + -z.2) * Int.natAbs (2 * z.1 + -z.2)) + (Int.ofNat (Int.natAbs z.2 * Int.natAbs z.2) + (Int.ofNat (Int.natAbs z.2 * Int.natAbs z.2) + Int.ofNat (Int.natAbs z.2 * Int.natAbs z.2))) = 0
    rw [GaussEuclid.nas, GaussEuclid.nas]
    calc _ = 4 * en z := by unfold en; lib_int
      _ = 0 := by rw [hen]; lib_int
  have h4' := Int.ofNat.inj h4
  have hB : Int.natAbs z.2 * Int.natAbs z.2 = 0 :=
    Nat.le_antisymm (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (Nat.le_of_eq h4')) (Nat.zero_le _)
  have b0 : z.2 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ hB with | inl e => exact e | inr e => exact e)
  have hA : Int.ofNat (Int.natAbs z.1 * Int.natAbs z.1) = Int.ofNat 0 := by
    rw [GaussEuclid.nas]
    calc z.1 * z.1 = en z := by unfold en; rw [b0]; lib_int
      _ = _ := hen
  have hA' := Int.ofNat.inj hA
  have a0 : z.1 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ hA' with | inl e => exact e | inr e => exact e)
  exact Prod.ext a0 b0

theorem egcd_base (α β : Int × Int) (hb : β = (Cyclo3.cyc3 LibInt.intR).zero) :
    ∃ d x y, d = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul x α) ((Cyclo3.cyc3 LibInt.intR).mul y β) ∧ Dvd' d α ∧ Dvd' d β :=
  ⟨α, (Cyclo3.cyc3 LibInt.intR).one, (Cyclo3.cyc3 LibInt.intR).zero, by rw [hb]; lib_ring, ⟨(Cyclo3.cyc3 LibInt.intR).one, by lib_ring⟩, ⟨(Cyclo3.cyc3 LibInt.intR).zero, by rw [hb]; lib_ring⟩⟩

/-- **gcd as a combination in ℤ[ω].** -/
theorem egcd_exists : ∀ G (α β : Int × Int), nrm β ≤ G →
    ∃ d x y, d = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul x α) ((Cyclo3.cyc3 LibInt.intR).mul y β) ∧ Dvd' d α ∧ Dvd' d β
  | 0, α, β, hG => egcd_base α β (nrm_zero β (Nat.le_antisymm hG (Nat.zero_le _)))
  | G + 1, α, β, hG => by
    cases h : nrm β with
    | zero => exact egcd_base α β (nrm_zero β h)
    | succ M =>
        match edivr α β M h with
        | ⟨q, hq⟩ =>
          have hρ : nrm ((Cyclo3.cyc3 LibInt.intR).add α ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul q β))) ≤ G :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hq (Nat.le_trans (Nat.le_of_eq h.symm) hG))
          match egcd_exists G β _ hρ with
          | ⟨d, x, y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
            refine ⟨d, y, (Cyclo3.cyc3 LibInt.intR).add x ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul y q)), by rw [hd]; lib_ring, ⟨(Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul q c1) c2, ?_⟩, ⟨c1, hc1⟩⟩
            have e : α = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul q β) ((Cyclo3.cyc3 LibInt.intR).add α ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul q β))) := by lib_ring
            rw [e, hc2, hc1]
            lib_ring

/-- **Euclid's lemma in ℤ[ω].** -/
theorem eeuclid (α β γ x y : Int × Int) (h1 : (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul x α) ((Cyclo3.cyc3 LibInt.intR).mul y β) = (Cyclo3.cyc3 LibInt.intR).one) (h : Dvd' α ((Cyclo3.cyc3 LibInt.intR).mul β γ)) : Dvd' α γ :=
  match h with
  | ⟨c, hc⟩ => ⟨(Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul x γ) ((Cyclo3.cyc3 LibInt.intR).mul y c), by
      calc γ = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul x α) ((Cyclo3.cyc3 LibInt.intR).mul y β)) γ := by rw [h1]; lib_ring
        _ = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul x α) γ) ((Cyclo3.cyc3 LibInt.intR).mul y ((Cyclo3.cyc3 LibInt.intR).mul β γ)) := by lib_ring
        _ = (Cyclo3.cyc3 LibInt.intR).mul α ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul x γ) ((Cyclo3.cyc3 LibInt.intR).mul y c)) := by rw [hc]; lib_ring⟩

end EisEuclid

#print axioms EisEuclid.sgn
#print axioms EisEuclid.le_dest
#print axioms EisEuclid.ab_le
#print axioms EisEuclid.en_rep
#print axioms EisEuclid.nrm_cast
#print axioms EisEuclid.nrm_le
#print axioms EisEuclid.mul_cj
#print axioms EisEuclid.en_mul
#print axioms EisEuclid.en_cj
#print axioms EisEuclid.edivr
#print axioms EisEuclid.nrm_zero
#print axioms EisEuclid.egcd_base
#print axioms EisEuclid.egcd_exists
#print axioms EisEuclid.eeuclid
