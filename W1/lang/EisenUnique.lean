/-
  lang/EisenUnique — T43, cycle 154: uniqueness of p = x² + 3y² (p prime, p ≠ 3).

    lagrange3      (xu + 3yv)² + 3(xv − yu)² = (x² + 3y²)(u² + 3v²)
    no_three_sq    3Z² ≠ P² for P prime ≠ 3                            (Euclid in ℤ/3, then 3 | P)
    case_plus3     P | xu + 3yv ⇒ u = ±x
    eisen_unique   x² + 3y² = p = u² + 3v² ⇒ u² = x², v² = y²          ((xu + 3yv)(xu − 3yv) = p(x² + u² − p))
  The Eisenstein analogue of FermatUnique: the prime of ℤ[ω] above a split p is unique up to units and conjugation,
  so the Hecke character of ℚ(√−3) has a well-defined value at p up to the sextic units.

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.FermatUnique
import W1.lang.Eisen

namespace EisenUnique

open FTAChain LibInt FermatUnique

theorem lagrange3 (x y u v : Int) :
    (x * u + 3 * (y * v)) * (x * u + 3 * (y * v)) + 3 * ((x * v - y * u) * (x * v - y * u))
      = (x * x + 3 * (y * y)) * (u * u + 3 * (v * v)) := by lib_int

theorem nat_of_three (n : Nat) (k : Int) (h : Int.ofNat n = 3 * k) : ∃ q : Nat, n = q * 3 := by
  cases k with
  | ofNat q => exact ⟨q, Int.ofNat.inj (h.trans (by show Int.ofNat (3 * q) = Int.ofNat (q * 3); rw [Nat.mul_comm]))⟩
  | negSucc q =>
    exfalso
    have e : (3 : Int) * Int.negSucc q = Int.negSucc (3 * q + 2) := by
      show -(3 * Int.ofNat (q + 1)) = Int.negSucc (3 * q + 2)
      rw [show (3 : Int) * Int.ofNat (q + 1) = Int.ofNat (3 * q + 2 + 1) by
        show Int.ofNat (3 * (q + 1)) = Int.ofNat (3 * q + 2 + 1); rw [show 3 * (q + 1) = 3 * q + 2 + 1 by lib_nat]]
      rfl
    rw [e] at h
    exact Int.noConfusion h

theorem no_three_sq (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (h3 : p + 1 + 1 ≠ 3) (Z : Int)
    (h : 3 * (Z * Z) = Int.ofNat (p + 1 + 1) * Int.ofNat (p + 1 + 1)) : False := by
  have bad : ∀ k, Int.ofNat (p + 1 + 1) = 3 * k → False := fun k hk => by
    match nat_of_three _ k hk with
    | ⟨q, hq⟩ =>
      cases hp 3 ⟨q, hq⟩ with
      | inl e => exact Nat.noConfusion (Nat.succ.inj e)
      | inr e => exact h3 e.symm
  cases int_euclid 1 Eisen.prime3 _ _ (Z * Z) h.symm with
  | inl hu => match hu with | ⟨k, hk⟩ => exact bad k hk
  | inr hu => match hu with | ⟨k, hk⟩ => exact bad k hk

theorem case_plus3 (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (h3 : p + 1 + 1 ≠ 3)
    (x y u v w : Int) (h1 : x * x + 3 * (y * y) = Int.ofNat (p + 1 + 1))
    (h2 : u * u + 3 * (v * v) = Int.ofNat (p + 1 + 1)) (hw : x * u + 3 * (y * v) = Int.ofNat (p + 1 + 1) * w) :
    u = x ∨ u = -x := by
  have hLag := lagrange3 x y u v
  have hu : (x * x + 3 * (y * y)) * u = x * (x * u + 3 * (y * v)) - 3 * (y * (x * v - y * u)) := by lib_int
  rw [h1, h2, hw] at hLag
  rw [h1, hw] at hu
  generalize x * v - y * u = Zz at hLag hu
  have hthree := no_three_sq p hp h3 Zz
  generalize hP : Int.ofNat (p + 1 + 1) = P at hLag hu hthree
  match FinCubicSign.sq_nn w, FinCubicSign.sq_nn Zz, FinCubicSign.sq_nn P with
  | ⟨nw, hnw⟩, ⟨nz, hnz⟩, ⟨pp, hpp⟩ =>
    have key : Int.ofNat (pp * nw + 3 * nz) = Int.ofNat (pp + 0) := by
      show Int.ofNat pp * Int.ofNat nw + 3 * Int.ofNat nz = Int.ofNat pp
      rw [← hpp, ← hnw, ← hnz, show P * P * (w * w) + 3 * (Zz * Zz) = P * w * (P * w) + 3 * (Zz * Zz) by lib_int]; exact hLag
    have hk := Int.ofNat.inj key
    have hpp0 : pp ≠ 0 := fun e => by
      have h0 : P * P = 0 := by rw [hpp, e]; rfl
      have hP0 := HasseDavenport.sq_zero P h0
      rw [← hP] at hP0; exact Nat.noConfusion (Int.ofNat.inj hP0)
    match nw with
    | 0 =>
      exfalso
      apply hthree
      have e : 3 * nz = pp := by rw [show pp * 0 + 3 * nz = 3 * nz by lib_nat] at hk; exact hk
      rw [hnz, hpp, ← e]; rfl
    | 1 =>
      have hz0 : 3 * nz = 0 := add_cancel pp _ _ ((show pp + 3 * nz = pp * 1 + 3 * nz by lib_nat).trans hk)
      have hz0' : nz = 0 := (HasseDavenport.nat_sum_zero nz (nz + nz) ((show nz + (nz + nz) = 3 * nz by lib_nat).trans hz0)).1
      have z0 : Zz = 0 := HasseDavenport.sq_zero Zz (by rw [hnz, hz0']; rfl)
      rw [z0] at hu
      cases QuarticFamily.sq_eq w 1 (by rw [hnw]; rfl) with
      | inl e =>
        left; rw [e] at hu
        exact cancelQ p P hP u x (by rw [hu]; lib_int)
      | inr e =>
        right; rw [e] at hu
        exact cancelQ p P hP u (-x) (by rw [hu]; lib_int)
    | n + 2 =>
      exfalso
      have h3' : pp * (n + 1) + 3 * nz = 0 := add_cancel pp _ _ ((show pp + (pp * (n + 1) + 3 * nz) = pp * (n + 2) + 3 * nz by lib_nat).trans hk)
      have h4 := (HasseDavenport.nat_sum_zero _ _ h3').1
      have h5 : pp + pp * n = 0 := (show pp + pp * n = pp * (n + 1) by lib_nat).trans h4
      exact hpp0 (HasseDavenport.nat_sum_zero _ _ h5).1

/-- **Uniqueness of p = x² + 3y².** -/
theorem eisen_unique (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (h3 : p + 1 + 1 ≠ 3) (x y u v : Int)
    (h1 : x * x + 3 * (y * y) = Int.ofNat (p + 1 + 1)) (h2 : u * u + 3 * (v * v) = Int.ofNat (p + 1 + 1)) :
    u * u = x * x := by
  have key : (x * u + 3 * (y * v)) * (x * u + 3 * (y * (-v))) = Int.ofNat (p + 1 + 1) * (x * x + u * u + -1 * Int.ofNat (p + 1 + 1)) := by
    have hy : 3 * (y * y) = Int.ofNat (p + 1 + 1) + -1 * (x * x) := by rw [← h1]; lib_int
    have hv : 3 * (v * v) = Int.ofNat (p + 1 + 1) + -1 * (u * u) := by rw [← h2]; lib_int
    rw [show (x * u + 3 * (y * v)) * (x * u + 3 * (y * (-v))) = x * x * (u * u) + -1 * (3 * (y * y) * (3 * (v * v))) by lib_int, hy, hv]
    lib_int
  have fin : u = x ∨ u = -x → u * u = x * x := fun h => by
    cases h with
    | inl e => rw [e]
    | inr e => rw [e]; lib_int
  cases int_euclid p hp _ _ _ key with
  | inl h => match h with | ⟨w, hw⟩ => exact fin (case_plus3 p hp h3 x y u v w h1 h2 hw)
  | inr h => match h with | ⟨w, hw⟩ => exact fin (case_plus3 p hp h3 x y u (-v) w h1 (by rw [← h2]; lib_int) hw)

end EisenUnique

#print axioms EisenUnique.lagrange3
#print axioms EisenUnique.nat_of_three
#print axioms EisenUnique.no_three_sq
#print axioms EisenUnique.case_plus3
#print axioms EisenUnique.eisen_unique
