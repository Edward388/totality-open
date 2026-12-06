/-
  lang/FermatUnique — T43, cycle 148: uniqueness in Fermat's two-squares theorem, and of the primary π above p.

  If a² + b² = p = c² + d² with p prime, then (c, d) = (±a, ±b) or (±b, ∓a) up to the sign of d:
    lagrange       (ac + bd)² + (ad − bc)² = (a² + b²)(c² + d²) = p²
    case_plus      p | ac + bd ⇒ (ac+bd)/p = ±1 and ad − bc = 0, or ac + bd = 0 and ad − bc = ±p
    fermat_unique  (ac + bd)(ac − bd) = p(a² + c² − p), so one factor is divisible by p: the eight possibilities
    squares_unique {c², d²} = {a², b²}
  So the Gaussian prime above a split p is unique up to units and conjugation, and the Hecke character value ψ(𝔭) = π
  (π primary) is determined up to conjugation: a_p = 2 Re π has a unique value.

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.HasseDavenport
import W1.lang.QuarticFamily
import W1.lang.CubicTrace
import W1.lang.FinCubicSign

namespace FermatUnique

open FTAChain LibInt LibRing

/-- p | xy with p prime (as Int, P = ofNat p) ⇒ p | x or p | y. -/
theorem int_euclid (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (x y q : Int)
    (h : x * y = Int.ofNat (p + 1 + 1) * q) :
    (∃ u, x = Int.ofNat (p + 1 + 1) * u) ∨ (∃ u, y = Int.ofNat (p + 1 + 1) * u) := by
  have h0 := HasseDavenport.castZ_mul (ZMod.ring (p + 1)) x y
  rw [h, HasseDavenport.castZ_mul] at h0
  have hP : castZ (ZMod.ring (p + 1)) (Int.ofNat (p + 1 + 1)) = (ZMod.ring (p + 1)).zero := by
    show castN (ZMod.ring (p + 1)) (p + 1 + 1) = _
    rw [IntCast.castN_mk]; exact Subtype.ext (ZMod.dv_md_zero (p + 1) _ ⟨1, by lib_nat⟩)
  rw [hP, DetChain.zero_mul'] at h0
  cases ZMod.nozd p hp _ _ h0.symm with
  | inl h1 => exact Or.inl (HasseDavenport.castZ_zero_dvd (p + 1) x h1)
  | inr h1 => exact Or.inr (HasseDavenport.castZ_zero_dvd (p + 1) y h1)

theorem cancelP (p : Nat) (x y : Int) (h : Int.ofNat (p + 1 + 1) * x = Int.ofNat (p + 1 + 1) * y) : x = y :=
  CubicTrace.cancel_N (p + 1 + 1) (fun e => Nat.noConfusion e) x y h

theorem add_cancel (a : Nat) : ∀ b c : Nat, a + b = a + c → b = c := by
  induction a with
  | zero => intro b c h; rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ k ih => intro b c h; apply ih; rw [Nat.succ_add, Nat.succ_add] at h; exact Nat.succ.inj h

theorem lagrange (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) = (a * a + b * b) * (c * c + d * d) := by lib_int

theorem cancelQ (p : Nat) (P : Int) (hP : Int.ofNat (p + 1 + 1) = P) (x y : Int) (h : P * x = P * y) : x = y := by
  rw [← hP] at h; exact cancelP p x y h

/-- the case p | ac + bd: (c, d) ∈ {(a, b), (−a, −b), (−b, a), (b, −a)}. -/
theorem case_plus (p : Nat) (a b c d u : Int) (h1 : a * a + b * b = Int.ofNat (p + 1 + 1))
    (h2 : c * c + d * d = Int.ofNat (p + 1 + 1)) (hu : a * c + b * d = Int.ofNat (p + 1 + 1) * u) :
    (c = a ∧ d = b) ∨ (c = -a ∧ d = -b) ∨ (c = -b ∧ d = a) ∨ (c = b ∧ d = -a) := by
  have hLag := lagrange a b c d
  have hc : (a * a + b * b) * c = a * (a * c + b * d) - b * (a * d - b * c) := by lib_int
  have hd : (a * a + b * b) * d = b * (a * c + b * d) + a * (a * d - b * c) := by lib_int
  rw [h1, h2, hu] at hLag
  rw [h1, hu] at hc hd
  generalize a * d - b * c = Zz at hLag hc hd
  generalize hP : Int.ofNat (p + 1 + 1) = P at hLag hc hd
  match FinCubicSign.sq_nn u, FinCubicSign.sq_nn Zz, FinCubicSign.sq_nn P with
  | ⟨nu, hnu⟩, ⟨nz, hnz⟩, ⟨pp, hpp⟩ =>
    have key : Int.ofNat (pp * nu + nz) = Int.ofNat (pp + 0) := by
      show Int.ofNat pp * Int.ofNat nu + Int.ofNat nz = Int.ofNat pp
      rw [← hpp, ← hnu, ← hnz, show P * P * (u * u) + Zz * Zz = P * u * (P * u) + Zz * Zz by lib_int]; exact hLag
    have hk := Int.ofNat.inj key
    have hpp0 : pp ≠ 0 := fun e => by
      have h0 : P * P = 0 := by rw [hpp, e]; rfl
      have hP0 := HasseDavenport.sq_zero P h0
      rw [← hP] at hP0; exact Nat.noConfusion (Int.ofNat.inj hP0)
    match nu with
    | 0 =>
      have u0 : u = 0 := HasseDavenport.sq_zero u hnu
      have hnzp : nz = pp := by
        have e : pp * 0 + nz = nz := by lib_nat
        rw [e] at hk; exact hk
      have hz : Zz * Zz = P * P := by rw [hnz, hpp, hnzp]
      rw [u0] at hc hd
      cases QuarticFamily.sq_eq Zz P hz with
      | inl e =>
        right; right; left
        rw [e] at hc hd
        exact ⟨cancelQ p P hP c (-b) (by rw [hc]; lib_int), cancelQ p P hP d a (by rw [hd]; lib_int)⟩
      | inr e =>
        right; right; right
        rw [e] at hc hd
        exact ⟨cancelQ p P hP c b (by rw [hc]; lib_int), cancelQ p P hP d (-a) (by rw [hd]; lib_int)⟩
    | 1 =>
      have hz0 : nz = 0 := add_cancel pp _ _ ((show pp + nz = pp * 1 + nz by lib_nat).trans hk)
      have z0 : Zz = 0 := HasseDavenport.sq_zero Zz (by rw [hnz, hz0]; rfl)
      rw [z0] at hc hd
      cases QuarticFamily.sq_eq u 1 (by rw [hnu]; rfl) with
      | inl e =>
        left
        rw [e] at hc hd
        exact ⟨cancelQ p P hP c a (by rw [hc]; lib_int), cancelQ p P hP d b (by rw [hd]; lib_int)⟩
      | inr e =>
        right; left
        rw [e] at hc hd
        exact ⟨cancelQ p P hP c (-a) (by rw [hc]; lib_int), cancelQ p P hP d (-b) (by rw [hd]; lib_int)⟩
    | n + 2 =>
      exfalso
      have h3 : pp * (n + 1) + nz = 0 := add_cancel pp _ _ ((show pp + (pp * (n + 1) + nz) = pp * (n + 2) + nz by lib_nat).trans hk)
      have h4 := (HasseDavenport.nat_sum_zero _ _ h3).1
      have h5 : pp + pp * n = 0 := (show pp + pp * n = pp * (n + 1) by lib_nat).trans h4
      exact hpp0 (HasseDavenport.nat_sum_zero _ _ h5).1

def Four (a b c d : Int) : Prop := (c = a ∧ d = b) ∨ (c = -a ∧ d = -b) ∨ (c = -b ∧ d = a) ∨ (c = b ∧ d = -a)

/-- **Uniqueness in Fermat's two-squares theorem**: a² + b² = p = c² + d² (p prime) ⇒ (c, ±d) ∈ {(a, b), (−a, −b), (−b, a), (b, −a)}. -/
theorem fermat_unique (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (a b c d : Int)
    (h1 : a * a + b * b = Int.ofNat (p + 1 + 1)) (h2 : c * c + d * d = Int.ofNat (p + 1 + 1)) :
    Four a b c d ∨ Four a b c (-d) := by
  have key : (a * c + b * d) * (a * c + -1 * (b * d)) = Int.ofNat (p + 1 + 1) * (a * a + c * c + -1 * Int.ofNat (p + 1 + 1)) := by
    have hb : b * b = Int.ofNat (p + 1 + 1) + -1 * (a * a) := by rw [← h1]; lib_int
    have hd : d * d = Int.ofNat (p + 1 + 1) + -1 * (c * c) := by rw [← h2]; lib_int
    rw [show (a * c + b * d) * (a * c + -1 * (b * d)) = a * a * (c * c) + -1 * ((b * b) * (d * d)) by lib_int, hb, hd]
    lib_int
  cases int_euclid p hp _ _ _ key with
  | inl h =>
    match h with
    | ⟨u, hu⟩ => exact Or.inl (case_plus p a b c d u h1 h2 hu)
  | inr h =>
    match h with
    | ⟨u, hu⟩ =>
      exact Or.inr (case_plus p a b c (-d) u h1 (by rw [← h2]; lib_int) (by rw [← hu]; lib_int))

/-- the squares {a², b²} are determined by p. -/
theorem squares_unique (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (a b c d : Int)
    (h1 : a * a + b * b = Int.ofNat (p + 1 + 1)) (h2 : c * c + d * d = Int.ofNat (p + 1 + 1)) :
    c * c = a * a ∨ c * c = b * b := by
  have aux : ∀ dd : Int, Four a b c dd → c * c = a * a ∨ c * c = b * b := fun dd h => by
    rcases h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · left; rw [e]
    · left; rw [e]; lib_int
    · right; rw [e]; lib_int
    · right; rw [e]
  cases fermat_unique p hp a b c d h1 h2 with
  | inl h => exact aux d h
  | inr h => exact aux (-d) h

end FermatUnique

#print axioms FermatUnique.int_euclid
#print axioms FermatUnique.cancelP
#print axioms FermatUnique.add_cancel
#print axioms FermatUnique.lagrange
#print axioms FermatUnique.cancelQ
#print axioms FermatUnique.case_plus
#print axioms FermatUnique.Four
#print axioms FermatUnique.fermat_unique
#print axioms FermatUnique.squares_unique
