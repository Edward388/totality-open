/-
  lang/Euc11 — T48/T50, cycle 647: ℤ[θ], θ = (1 + √−11)/2, is Euclidean.
  N(a + bθ) = a² + ab + 3b², 4N = (2a + b)² + 11b², conjugate (a + b) − bθ:
    en_rep, nrm_cast, en_mul, en_cj, four_nrm      norm facts (4·nrm = |2a + b|² + 11|b|² in ℕ)
    edivr          β ≠ 0: α = qβ + ρ, nrm ρ < nrm β  — two-step rounding: r₂ by N, then 2r₁ + r₂ by 2N, 16N(r) ≤ 15N²
    egcd_exists, eeuclid
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Ring11
import W1.lang.GaussEuclid
import W1.lang.W36Mul

namespace Euc11

open FTAChain DetChain LibInt


def en (z : Int × Int) : Int := z.1 * z.1 + z.1 * z.2 + 3 * (z.2 * z.2)
def nrm (z : Int × Int) : Nat := Int.natAbs (en z)
def cj (z : Int × Int) : Int × Int := (z.1 + z.2, -z.2)
def Dvd' (a b : Int × Int) : Prop := ∃ c, b = (Ring11.ring11 LibInt.intR).mul a c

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

theorem ab_le (A B : Nat) : A * B ≤ A * A + 3 * (B * B) := by
  cases Nat.le_total A B with
  | inl h => exact Nat.le_trans (Nat.mul_le_mul_right B h) (Nat.le_trans (Nat.le_add_left _ (A * A)) (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (Nat.le_succ 1)))) _))
  | inr h => exact Nat.le_trans (Nat.mul_le_mul_left A h) (Nat.le_add_right _ _)

theorem en_rep (z : Int × Int) : ∃ c : Nat, en z = Int.ofNat c := by
  generalize hA : Int.natAbs z.1 = A
  generalize hB : Int.natAbs z.2 = B
  obtain ⟨c, hc⟩ := le_dest _ _ (ab_le A B)
  have e : Int.ofNat c + Int.ofNat A * Int.ofNat B = Int.ofNat A * Int.ofNat A + 3 * (Int.ofNat B * Int.ofNat B) := congrArg Int.ofNat hc
  have opp : en z = Int.ofNat A * Int.ofNat A + 3 * (Int.ofNat B * Int.ofNat B) + -(Int.ofNat A * Int.ofNat B) → ∃ c : Nat, en z = Int.ofNat c :=
    fun h => ⟨c, by rw [h, ← e]; lib_int⟩
  have same : en z = Int.ofNat A * Int.ofNat A + 3 * (Int.ofNat B * Int.ofNat B) + Int.ofNat A * Int.ofNat B → ∃ c : Nat, en z = Int.ofNat c :=
    fun h => ⟨A * A + 3 * (B * B) + A * B, h⟩
  unfold en
  rcases sgn z.1 with h1 | h1 <;> rcases sgn z.2 with h2 | h2 <;> rw [hA] at h1 <;> rw [hB] at h2
  · exact same (by unfold en; rw [h1, h2]; lib_int)
  · exact opp (by unfold en; rw [h1, h2]; lib_int)
  · exact opp (by unfold en; rw [h1, h2]; lib_int)
  · exact same (by unfold en; rw [h1, h2]; lib_int)

theorem nrm_cast (z : Int × Int) : Int.ofNat (nrm z) = en z := by
  obtain ⟨c, hc⟩ := en_rep z
  unfold nrm; rw [hc]; rfl

theorem four_nrm (z : Int × Int) : 4 * nrm z = Int.natAbs (2 * z.1 + z.2) * Int.natAbs (2 * z.1 + z.2) + 11 * (Int.natAbs z.2 * Int.natAbs z.2) := by
  apply Int.ofNat.inj
  show 4 * Int.ofNat (nrm z) = Int.ofNat (Int.natAbs (2 * z.1 + z.2) * Int.natAbs (2 * z.1 + z.2)) + 11 * Int.ofNat (Int.natAbs z.2 * Int.natAbs z.2)
  rw [nrm_cast, GaussEuclid.nas, GaussEuclid.nas]; unfold en; lib_int

theorem mul_cj (z : Int × Int) : (Ring11.ring11 LibInt.intR).mul z (cj z) = (en z, 0) := by
  apply Prod.ext
  · show z.1 * (z.1 + z.2) + -(z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2) = z.1 * z.1 + z.1 * z.2 + 3 * (z.2 * z.2)
    lib_int
  · show z.1 * -z.2 + z.2 * (z.1 + z.2) + z.2 * -z.2 = 0
    lib_int

theorem en_mul (x y : Int × Int) : en ((Ring11.ring11 LibInt.intR).mul x y) = en x * en y := by
  show (x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2 + x.2 * y.2)) * (x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2 + x.2 * y.2)) + (x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2 + x.2 * y.2)) * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
      + 3 * ((x.1 * y.2 + x.2 * y.1 + x.2 * y.2) * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2)) =
    (x.1 * x.1 + x.1 * x.2 + 3 * (x.2 * x.2)) * (y.1 * y.1 + y.1 * y.2 + 3 * (y.2 * y.2))
  lib_int

theorem en_cj (z : Int × Int) : en (cj z) = en z := by
  show (z.1 + z.2) * (z.1 + z.2) + (z.1 + z.2) * -z.2 + 3 * (-z.2 * -z.2) = z.1 * z.1 + z.1 * z.2 + 3 * (z.2 * z.2)
  lib_int

/-- **Division with remainder in ℤ[θ].** -/
theorem edivr (α β : Int × Int) (M : Nat) (hβ : nrm β = M + 1) :
    ∃ q, nrm ((Ring11.ring11 LibInt.intR).add α ((Ring11.ring11 LibInt.intR).neg ((Ring11.ring11 LibInt.intR).mul q β))) < M + 1 := by
  have hN : en β = Int.ofNat (M + 1) := by rw [← nrm_cast, hβ]
  match GaussEuclid.rnd ((Ring11.ring11 LibInt.intR).mul α (cj β)).2 M with
  | ⟨q2, r2, h2, b2⟩ =>
  match GaussEuclid.rnd (2 * ((Ring11.ring11 LibInt.intR).mul α (cj β)).1 + r2) (2 * M + 1) with
  | ⟨q1, t, h1, b1⟩ =>
    refine ⟨(q1, q2), ?_⟩
    generalize hρ : (Ring11.ring11 LibInt.intR).add α ((Ring11.ring11 LibInt.intR).neg ((Ring11.ring11 LibInt.intR).mul (q1, q2) β)) = ρ
    have hρc : (Ring11.ring11 LibInt.intR).mul ρ (cj β) = (((Ring11.ring11 LibInt.intR).mul α (cj β)).1 + -(q1 * Int.ofNat (M + 1)), r2) := by
      rw [← hρ]
      have e : (Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).add α ((Ring11.ring11 LibInt.intR).neg ((Ring11.ring11 LibInt.intR).mul (q1, q2) β))) (cj β) = (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul α (cj β)) ((Ring11.ring11 LibInt.intR).neg ((Ring11.ring11 LibInt.intR).mul (q1, q2) ((Ring11.ring11 LibInt.intR).mul β (cj β)))) := by lib_ring
      rw [e, mul_cj, hN]
      apply Prod.ext
      · show ((Ring11.ring11 LibInt.intR).mul α (cj β)).1 + -(q1 * Int.ofNat (M + 1) + -(q2 * 0 + q2 * 0 + q2 * 0)) = ((Ring11.ring11 LibInt.intR).mul α (cj β)).1 + -(q1 * Int.ofNat (M + 1))
        lib_int
      · show ((Ring11.ring11 LibInt.intR).mul α (cj β)).2 + -(q1 * 0 + q2 * Int.ofNat (M + 1) + q2 * 0) = r2
        rw [h2]; lib_int
    generalize hr1 : ((Ring11.ring11 LibInt.intR).mul α (cj β)).1 + -(q1 * Int.ofNat (M + 1)) = r1 at hρc
    have ht : 2 * r1 + r2 = t := by
      rw [← hr1]
      calc 2 * (((Ring11.ring11 LibInt.intR).mul α (cj β)).1 + -(q1 * Int.ofNat (M + 1))) + r2 = (2 * ((Ring11.ring11 LibInt.intR).mul α (cj β)).1 + r2) + -(q1 * Int.ofNat (2 * M + 1 + 1)) := by
            show _ = _ + -(q1 * (2 * Int.ofNat M + 1 + 1)); show 2 * (_ + -(q1 * (Int.ofNat M + 1))) + r2 = _; lib_int
        _ = t := by rw [h1]; lib_int
    have hn : en ρ * Int.ofNat (M + 1) = en (r1, r2) := by
      rw [← hN, ← en_cj β, ← en_mul, hρc]
    have hnN : nrm ρ * (M + 1) = nrm (r1, r2) := by
      apply Int.ofNat.inj
      show Int.ofNat (nrm ρ) * Int.ofNat (M + 1) = Int.ofNat (nrm (r1, r2))
      rw [nrm_cast, nrm_cast]; exact hn
    have h4 := four_nrm (r1, r2)
    have hT : Int.natAbs (2 * r1 + r2) ≤ M + 1 := by
      rw [ht]
      apply Nat.le_of_mul_le_mul_left (show 2 * Int.natAbs t ≤ 2 * (M + 1) from Nat.le_trans b1 (Nat.le_of_eq (by lib_nat))) (Nat.zero_lt_succ 1)
    generalize Int.natAbs (2 * r1 + r2) = T at h4 hT
    have h4' : 4 * nrm (r1, r2) = T * T + 11 * (Int.natAbs r2 * Int.natAbs r2) := h4
    generalize Int.natAbs r2 = B at h4' b2
    have hle : (M + 1) * (16 * nrm ρ) ≤ (M + 1) * (15 * (M + 1)) := by
      calc (M + 1) * (16 * nrm ρ) = 4 * (4 * nrm (r1, r2)) := by rw [← hnN]; lib_nat
        _ = 4 * (T * T) + 11 * ((2 * B) * (2 * B)) := by rw [h4']; lib_nat
        _ ≤ 4 * ((M + 1) * (M + 1)) + 11 * ((M + 1) * (M + 1)) := Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hT hT)) (Nat.mul_le_mul_left 11 (Nat.mul_le_mul b2 b2))
        _ = (M + 1) * (15 * (M + 1)) := by lib_nat
    have h16 := Nat.le_of_mul_le_mul_left hle (Nat.zero_lt_succ M)
    cases Nat.lt_or_ge (nrm ρ) (M + 1) with
    | inl h => exact h
    | inr h =>
      exfalso
      have : 16 * (M + 1) ≤ 15 * (M + 1) := Nat.le_trans (Nat.mul_le_mul_left 16 h) h16
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (show 15 * (M + 1) < 16 * (M + 1) by
        rw [show 16 * (M + 1) = 15 * (M + 1) + (M + 1) by lib_nat]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) this)

theorem nrm_zero (z : Int × Int) (h : nrm z = 0) : z = (Ring11.ring11 LibInt.intR).zero := by
  have h4 := four_nrm z
  rw [h] at h4
  have hB : Int.natAbs z.2 * Int.natAbs z.2 = 0 := by
    have : 11 * (Int.natAbs z.2 * Int.natAbs z.2) = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h4.symm)) (Nat.zero_le _)
    cases nat_mul_zero _ _ this with
    | inl e => exact Nat.noConfusion e
    | inr e => exact e
  have hT : Int.natAbs (2 * z.1 + z.2) * Int.natAbs (2 * z.1 + z.2) = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h4.symm)) (Nat.zero_le _)
  have b0 : z.2 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ hB with | inl e => exact e | inr e => exact e)
  have t0 : 2 * z.1 + z.2 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ hT with | inl e => exact e | inr e => exact e)
  have a0 : z.1 = 0 := W36Mul.two_cancel_int z.1 0 (by rw [show 2 * z.1 = 2 * z.1 + z.2 by rw [b0]; lib_int, t0]; rfl)
  exact Prod.ext a0 b0

theorem egcd_base (α β : Int × Int) (hb : β = (Ring11.ring11 LibInt.intR).zero) :
    ∃ d x y, d = (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul x α) ((Ring11.ring11 LibInt.intR).mul y β) ∧ Dvd' d α ∧ Dvd' d β :=
  ⟨α, (Ring11.ring11 LibInt.intR).one, (Ring11.ring11 LibInt.intR).zero, by rw [hb]; lib_ring, ⟨(Ring11.ring11 LibInt.intR).one, by lib_ring⟩, ⟨(Ring11.ring11 LibInt.intR).zero, by rw [hb]; lib_ring⟩⟩

/-- **gcd as a combination in ℤ[ω].** -/
theorem egcd_exists : ∀ G (α β : Int × Int), nrm β ≤ G →
    ∃ d x y, d = (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul x α) ((Ring11.ring11 LibInt.intR).mul y β) ∧ Dvd' d α ∧ Dvd' d β
  | 0, α, β, hG => egcd_base α β (nrm_zero β (Nat.le_antisymm hG (Nat.zero_le _)))
  | G + 1, α, β, hG => by
    cases h : nrm β with
    | zero => exact egcd_base α β (nrm_zero β h)
    | succ M =>
        match edivr α β M h with
        | ⟨q, hq⟩ =>
          have hρ : nrm ((Ring11.ring11 LibInt.intR).add α ((Ring11.ring11 LibInt.intR).neg ((Ring11.ring11 LibInt.intR).mul q β))) ≤ G :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hq (Nat.le_trans (Nat.le_of_eq h.symm) hG))
          match egcd_exists G β _ hρ with
          | ⟨d, x, y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
            refine ⟨d, y, (Ring11.ring11 LibInt.intR).add x ((Ring11.ring11 LibInt.intR).neg ((Ring11.ring11 LibInt.intR).mul y q)), by rw [hd]; lib_ring, ⟨(Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul q c1) c2, ?_⟩, ⟨c1, hc1⟩⟩
            have e : α = (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul q β) ((Ring11.ring11 LibInt.intR).add α ((Ring11.ring11 LibInt.intR).neg ((Ring11.ring11 LibInt.intR).mul q β))) := by lib_ring
            rw [e, hc2, hc1]
            lib_ring

/-- **Euclid's lemma in ℤ[ω].** -/
theorem eeuclid (α β γ x y : Int × Int) (h1 : (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul x α) ((Ring11.ring11 LibInt.intR).mul y β) = (Ring11.ring11 LibInt.intR).one) (h : Dvd' α ((Ring11.ring11 LibInt.intR).mul β γ)) : Dvd' α γ :=
  match h with
  | ⟨c, hc⟩ => ⟨(Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul x γ) ((Ring11.ring11 LibInt.intR).mul y c), by
      calc γ = (Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul x α) ((Ring11.ring11 LibInt.intR).mul y β)) γ := by rw [h1]; lib_ring
        _ = (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul x α) γ) ((Ring11.ring11 LibInt.intR).mul y ((Ring11.ring11 LibInt.intR).mul β γ)) := by lib_ring
        _ = (Ring11.ring11 LibInt.intR).mul α ((Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul x γ) ((Ring11.ring11 LibInt.intR).mul y c)) := by rw [hc]; lib_ring⟩

end Euc11

#print axioms Euc11.sgn
#print axioms Euc11.le_dest
#print axioms Euc11.ab_le
#print axioms Euc11.en_rep
#print axioms Euc11.nrm_cast
#print axioms Euc11.four_nrm
#print axioms Euc11.mul_cj
#print axioms Euc11.en_mul
#print axioms Euc11.en_cj
#print axioms Euc11.edivr
#print axioms Euc11.nrm_zero
#print axioms Euc11.egcd_base
#print axioms Euc11.egcd_exists
#print axioms Euc11.eeuclid
