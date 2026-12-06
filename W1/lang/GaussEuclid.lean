/-
  lang/GaussEuclid — G3 (T43): ℤ[i] is Euclidean: division with remainder, gcd as a combination, and Euclid's lemma.

  ℤ[i] = Cyclo4.cyc4 ℤ (pairs), |z|² = nrm z ∈ ℕ (natAbs² + natAbs², so that order arguments stay in ℕ):
    rnd            a = q(M + 1) + r with 2|r| ≤ M + 1                    (FTAChain.div_exists, both signs)
    nrm_cast       (nrm z : ℤ) = z.1² + z.2²;   norm_mul   N(xy) = N(x)N(y)
    gdiv           β ≠ 0:  α = qβ + ρ with nrm ρ < nrm β                 (round αβ̄ / N(β) componentwise; 4|ρ|²N ≤ 2N²)
    gcd_exists     d = xα + yβ dividing α and β                          (strong induction on nrm β)
    euclid_coprime xα + yβ = 1 and α | βγ ⇒ α | γ
  The input for unique factorisation in ℤ[i] and the multiplicativity of the Hecke coefficients c_n (G3).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Cyclo4
import W1.lib.IntRing

namespace GaussEuclid

open FTAChain DetChain LibInt

def nrm (z : Int × Int) : Nat := Int.natAbs z.1 * Int.natAbs z.1 + Int.natAbs z.2 * Int.natAbs z.2
def gn (z : Int × Int) : Int := z.1 * z.1 + z.2 * z.2
def cj (z : Int × Int) : Int × Int := (z.1, -z.2)
def Dvd' (a b : Int × Int) : Prop := ∃ c, b = (Cyclo4.cyc4 LibInt.intR).mul a c

theorem nas (a : Int) : Int.ofNat (Int.natAbs a * Int.natAbs a) = a * a := Int.natAbs_mul_self

theorem nrm_cast (z : Int × Int) : Int.ofNat (nrm z) = gn z := by
  show Int.ofNat (Int.natAbs z.1 * Int.natAbs z.1) + Int.ofNat (Int.natAbs z.2 * Int.natAbs z.2) = _
  rw [nas, nas]; rfl

theorem mul_cj (z : Int × Int) : (Cyclo4.cyc4 LibInt.intR).mul z (cj z) = (gn z, 0) := by
  apply Prod.ext
  · show z.1 * z.1 + -(z.2 * -z.2) = z.1 * z.1 + z.2 * z.2
    lib_int
  · show z.1 * -z.2 + z.2 * z.1 = 0
    lib_int

theorem norm_mul (x y : Int × Int) : gn ((Cyclo4.cyc4 LibInt.intR).mul x y) = gn x * gn y := by
  show (x.1 * y.1 + -(x.2 * y.2)) * (x.1 * y.1 + -(x.2 * y.2)) + (x.1 * y.2 + x.2 * y.1) * (x.1 * y.2 + x.2 * y.1) = (x.1 * x.1 + x.2 * x.2) * (y.1 * y.1 + y.2 * y.2)
  lib_int

theorem gn_cj (z : Int × Int) : gn (cj z) = gn z := by
  show z.1 * z.1 + -z.2 * -z.2 = z.1 * z.1 + z.2 * z.2; lib_int

theorem le_cancel (a b : Nat) : ∀ c, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c + 1, h => le_cancel a b c (Nat.le_of_succ_le_succ h)

theorem half_split (r k M : Nat) (h : r + (k + 1) = M + 1) : 2 * r ≤ M + 1 ∨ 2 * (k + 1) ≤ M + 1 := by
  cases Nat.le_total (2 * r) (M + 1) with
  | inl h1 => exact Or.inl h1
  | inr h2 =>
    apply Or.inr
    apply le_cancel _ _ (M + 1)
    calc 2 * (k + 1) + (M + 1) ≤ 2 * (k + 1) + 2 * r := Nat.add_le_add_left h2 _
      _ = (M + 1) + (M + 1) := by rw [show 2 * (k + 1) + 2 * r = 2 * (r + (k + 1)) by lib_nat, h]; lib_nat

/-- **rounding division**: a = q(M + 1) + r with 2|r| ≤ M + 1. -/
theorem rnd (a : Int) (M : Nat) : ∃ q r : Int, a = q * Int.ofNat (M + 1) + r ∧ 2 * Int.natAbs r ≤ M + 1 := by
  cases a with
  | ofNat t =>
    match div_exists M t with
    | ⟨q, r, k, ht, hr⟩ =>
      cases half_split r k M hr with
      | inl h => exact ⟨Int.ofNat q, Int.ofNat r, congrArg Int.ofNat ht, h⟩
      | inr h =>
        refine ⟨Int.ofNat (q + 1), Int.negSucc k, ?_, h⟩
        have e : t + (k + 1) = (q + 1) * (M + 1) := by rw [ht, show q * (M + 1) + r + (k + 1) = q * (M + 1) + (r + (k + 1)) by lib_nat, hr]; lib_nat
        have eI : Int.ofNat t + Int.ofNat (k + 1) = Int.ofNat (q + 1) * Int.ofNat (M + 1) := congrArg Int.ofNat e
        show Int.ofNat t = Int.ofNat (q + 1) * Int.ofNat (M + 1) + -Int.ofNat (k + 1)
        rw [← eI]; lib_int
  | negSucc t =>
    match div_exists M (t + 1) with
    | ⟨q, r, k, ht, hr⟩ =>
      cases half_split r k M hr with
      | inl h =>
        refine ⟨-Int.ofNat q, -Int.ofNat r, ?_, by rw [Int.natAbs_neg]; exact h⟩
        have eI : Int.ofNat (t + 1) = Int.ofNat q * Int.ofNat (M + 1) + Int.ofNat r := congrArg Int.ofNat ht
        show -Int.ofNat (t + 1) = _
        rw [eI]; lib_int
      | inr h =>
        refine ⟨-Int.ofNat (q + 1), Int.ofNat (k + 1), ?_, h⟩
        have e : (t + 1) + (k + 1) = (q + 1) * (M + 1) := by rw [ht, show q * (M + 1) + r + (k + 1) = q * (M + 1) + (r + (k + 1)) by lib_nat, hr]; lib_nat
        have eI : Int.ofNat (t + 1) + Int.ofNat (k + 1) = Int.ofNat (q + 1) * Int.ofNat (M + 1) := congrArg Int.ofNat e
        show -Int.ofNat (t + 1) = _
        rw [show -Int.ofNat (t + 1) = -(Int.ofNat (t + 1) + Int.ofNat (k + 1)) + Int.ofNat (k + 1) by lib_int, eI]; lib_int

theorem sq_bound (r : Int) (M : Nat) (h : 2 * Int.natAbs r ≤ M + 1) : 4 * (Int.natAbs r * Int.natAbs r) ≤ (M + 1) * (M + 1) := by
  rw [show 4 * (Int.natAbs r * Int.natAbs r) = (2 * Int.natAbs r) * (2 * Int.natAbs r) by lib_nat]
  exact Nat.mul_le_mul h h

/-- **Division with remainder in ℤ[i].** -/
theorem gdiv (α β : Int × Int) (M : Nat) (hβ : nrm β = M + 1) :
    ∃ q, nrm ((Cyclo4.cyc4 LibInt.intR).add α ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul q β))) < M + 1 := by
  have hN : gn β = Int.ofNat (M + 1) := by rw [← nrm_cast, hβ]
  match rnd ((Cyclo4.cyc4 LibInt.intR).mul α (cj β)).1 M, rnd ((Cyclo4.cyc4 LibInt.intR).mul α (cj β)).2 M with
  | ⟨q1, r1, h1, b1⟩, ⟨q2, r2, h2, b2⟩ =>
    refine ⟨(q1, q2), ?_⟩
    generalize hρ : (Cyclo4.cyc4 LibInt.intR).add α ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul (q1, q2) β)) = ρ
    have hρc : (Cyclo4.cyc4 LibInt.intR).mul ρ (cj β) = (r1, r2) := by
      rw [← hρ]
      have e : (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add α ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul (q1, q2) β))) (cj β) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul α (cj β)) ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul (q1, q2) ((Cyclo4.cyc4 LibInt.intR).mul β (cj β)))) := by lib_ring
      rw [e, mul_cj, hN]
      apply Prod.ext
      · show ((Cyclo4.cyc4 LibInt.intR).mul α (cj β)).1 + -(q1 * Int.ofNat (M + 1) + -(q2 * 0)) = r1
        rw [h1]; lib_int
      · show ((Cyclo4.cyc4 LibInt.intR).mul α (cj β)).2 + -(q1 * 0 + q2 * Int.ofNat (M + 1)) = r2
        rw [h2]; lib_int
    have hn : gn ρ * Int.ofNat (M + 1) = r1 * r1 + r2 * r2 := by
      rw [← hN, ← gn_cj β, ← norm_mul, hρc]; rfl
    have hnN : nrm ρ * (M + 1) = Int.natAbs r1 * Int.natAbs r1 + Int.natAbs r2 * Int.natAbs r2 := by
      apply Int.ofNat.inj
      show Int.ofNat (nrm ρ) * Int.ofNat (M + 1) = Int.ofNat (Int.natAbs r1 * Int.natAbs r1) + Int.ofNat (Int.natAbs r2 * Int.natAbs r2)
      rw [nrm_cast, nas, nas]; exact hn
    have hle : (M + 1) * (4 * nrm ρ) ≤ (M + 1) * (2 * (M + 1)) := by
      calc (M + 1) * (4 * nrm ρ) = 4 * (Int.natAbs r1 * Int.natAbs r1) + 4 * (Int.natAbs r2 * Int.natAbs r2) := by rw [← show 4 * (nrm ρ * (M + 1)) = (M + 1) * (4 * nrm ρ) by lib_nat, hnN]; lib_nat
        _ ≤ (M + 1) * (M + 1) + (M + 1) * (M + 1) := Nat.add_le_add (sq_bound r1 M b1) (sq_bound r2 M b2)
        _ = (M + 1) * (2 * (M + 1)) := by lib_nat
    have h4 := Nat.le_of_mul_le_mul_left hle (Nat.zero_lt_succ M)
    cases Nat.lt_or_ge (nrm ρ) (M + 1) with
    | inl h => exact h
    | inr h =>
      exfalso
      have : 4 * (M + 1) ≤ 2 * (M + 1) := Nat.le_trans (Nat.mul_le_mul_left 4 h) h4
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (show 2 * (M + 1) < 4 * (M + 1) by
        rw [show 4 * (M + 1) = 2 * (M + 1) + (2 * M + 2) by lib_nat]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) this)

theorem natAbs_zero (a : Int) (h : Int.natAbs a = 0) : a = 0 := by
  cases a with
  | ofNat t => exact congrArg Int.ofNat h
  | negSucc t => exact absurd h (fun e => Nat.noConfusion e)

theorem nrm_zero (z : Int × Int) (h : nrm z = 0) : z = (Cyclo4.cyc4 LibInt.intR).zero := by
  have h' : Int.natAbs z.1 * Int.natAbs z.1 + Int.natAbs z.2 * Int.natAbs z.2 = 0 := h
  have h1 : Int.natAbs z.1 * Int.natAbs z.1 = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h')) (Nat.zero_le _)
  have h2 : Int.natAbs z.2 * Int.natAbs z.2 = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h')) (Nat.zero_le _)
  have a1 : z.1 = 0 := natAbs_zero _ (by cases nat_mul_zero _ _ h1 with | inl e => exact e | inr e => exact e)
  have a2 : z.2 = 0 := natAbs_zero _ (by cases nat_mul_zero _ _ h2 with | inl e => exact e | inr e => exact e)
  exact Prod.ext a1 a2

/-- **gcd as a combination.** -/
theorem gcd_base (α β : Int × Int) (hb : β = (Cyclo4.cyc4 LibInt.intR).zero) :
    ∃ d x y, d = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul x α) ((Cyclo4.cyc4 LibInt.intR).mul y β) ∧ Dvd' d α ∧ Dvd' d β :=
  ⟨α, (Cyclo4.cyc4 LibInt.intR).one, (Cyclo4.cyc4 LibInt.intR).zero, by rw [hb]; lib_ring, ⟨(Cyclo4.cyc4 LibInt.intR).one, by lib_ring⟩, ⟨(Cyclo4.cyc4 LibInt.intR).zero, by rw [hb]; lib_ring⟩⟩

theorem gcd_exists : ∀ G (α β : Int × Int), nrm β ≤ G →
    ∃ d x y, d = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul x α) ((Cyclo4.cyc4 LibInt.intR).mul y β) ∧ Dvd' d α ∧ Dvd' d β
  | 0, α, β, hG => gcd_base α β (nrm_zero β (Nat.le_antisymm hG (Nat.zero_le _)))
  | G + 1, α, β, hG => by
    cases h : nrm β with
    | zero => exact gcd_base α β (nrm_zero β h)
    | succ M =>
        match gdiv α β M h with
        | ⟨q, hq⟩ =>
          have hρ : nrm ((Cyclo4.cyc4 LibInt.intR).add α ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul q β))) ≤ G :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hq (Nat.le_trans (Nat.le_of_eq h.symm) hG))
          match gcd_exists G β _ hρ with
          | ⟨d, x, y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
            refine ⟨d, y, (Cyclo4.cyc4 LibInt.intR).add x ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul y q)), by rw [hd]; lib_ring, ⟨(Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul q c1) c2, ?_⟩, ⟨c1, hc1⟩⟩
            have e : α = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul q β) ((Cyclo4.cyc4 LibInt.intR).add α ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul q β))) := by lib_ring
            rw [e, hc2, hc1]
            lib_ring

/-- **Euclid's lemma in ℤ[i].** -/
theorem euclid_coprime (α β γ x y : Int × Int) (h1 : (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul x α) ((Cyclo4.cyc4 LibInt.intR).mul y β) = (Cyclo4.cyc4 LibInt.intR).one) (h : Dvd' α ((Cyclo4.cyc4 LibInt.intR).mul β γ)) : Dvd' α γ :=
  match h with
  | ⟨c, hc⟩ => ⟨(Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul x γ) ((Cyclo4.cyc4 LibInt.intR).mul y c), by
      calc γ = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul x α) ((Cyclo4.cyc4 LibInt.intR).mul y β)) γ := by rw [h1]; lib_ring
        _ = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul x α) γ) ((Cyclo4.cyc4 LibInt.intR).mul y ((Cyclo4.cyc4 LibInt.intR).mul β γ)) := by lib_ring
        _ = (Cyclo4.cyc4 LibInt.intR).mul α ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul x γ) ((Cyclo4.cyc4 LibInt.intR).mul y c)) := by rw [hc]; lib_ring⟩

end GaussEuclid

#print axioms GaussEuclid.nrm_cast
#print axioms GaussEuclid.mul_cj
#print axioms GaussEuclid.norm_mul
#print axioms GaussEuclid.half_split
#print axioms GaussEuclid.rnd
#print axioms GaussEuclid.gdiv
#print axioms GaussEuclid.nrm_zero
#print axioms GaussEuclid.gcd_base
#print axioms GaussEuclid.gcd_exists
#print axioms GaussEuclid.euclid_coprime
