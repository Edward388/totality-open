/-
  lang/Prim32 — T47, cycle 563: the parametrization of primary Gaussian integers used for 32a:
    φ(e, j) = (s·(2j + 1), 2e),  s = (−1)^(|e| + j),   e ∈ ℤ, j ∈ ℕ.

    sg2, sg2_mod, sg2_pm, sg2_add, sg2_sq, sg2_odd    (−1)^k and its residues mod 4
    phi_prim          φ(e, j) is primary
    phi_norm          N(φ(e, j)) = 4e² + (2j + 1)²
    prim_param        every primary (a, b) is φ(e, j) with b = 2e, |a| = 2j + 1
    two_cancel, phi_inj    φ is injective
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.HeckePrime
import W1.lang.InertFq

namespace Hecke32

open GaussInt GaussUnique GaussEuclid LibInt LibGcd

def sg2 : Nat → Int
  | 0 => 1
  | k + 1 => -sg2 k

theorem sg2_mod : ∀ k, ∃ t, sg2 k - 1 + 2 * Int.ofNat k = 4 * t
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨t, ht⟩ := sg2_mod k
    refine ⟨Int.ofNat k - t, ?_⟩
    show -sg2 k - 1 + 2 * (Int.ofNat k + 1) = _
    have e : sg2 k = 4 * t + 1 - 2 * Int.ofNat k := by
      calc sg2 k = (sg2 k - 1 + 2 * Int.ofNat k) + 1 - 2 * Int.ofNat k := by lib_int
        _ = _ := by rw [ht]
    rw [e]; lib_int

theorem sg2_pm : ∀ k, sg2 k = 1 ∨ sg2 k = -1
  | 0 => Or.inl rfl
  | k + 1 => by
    cases sg2_pm k with
    | inl h => exact Or.inr (by show -sg2 k = -1; rw [h])
    | inr h => exact Or.inl (by show -sg2 k = 1; rw [h]; rfl)

theorem sg2_add (a : Nat) : ∀ b, sg2 (a + b) = sg2 a * sg2 b
  | 0 => by show sg2 a = sg2 a * 1; lib_int
  | b + 1 => by show -sg2 (a + b) = sg2 a * -sg2 b; rw [sg2_add a b]; lib_int

theorem sg2_sq (k : Nat) : sg2 k * sg2 k = 1 := by
  cases sg2_pm k with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

theorem sg2_odd (j : Nat) : ∃ t, sg2 j * (2 * Int.ofNat j + 1) - 1 = 4 * t := by
  obtain ⟨t, ht⟩ := sg2_mod j
  have e : sg2 j = 4 * t + 1 - 2 * Int.ofNat j := by
    calc sg2 j = (sg2 j - 1 + 2 * Int.ofNat j) + 1 - 2 * Int.ofNat j := by lib_int
      _ = _ := by rw [ht]
  exact ⟨2 * Int.ofNat j * t - Int.ofNat j * Int.ofNat j + t, by rw [e]; lib_int⟩

def phi (e : Int) (j : Nat) : Int × Int := (sg2 (Int.natAbs e + j) * (2 * Int.ofNat j + 1), 2 * e)

theorem phi_prim (e : Int) (j : Nat) : Prim (phi e j) := by
  refine ⟨⟨e, rfl⟩, ?_⟩
  show IDv 4 (sg2 (Int.natAbs e + j) * (2 * Int.ofNat j + 1) + 2 * e - 1)
  rw [sg2_add]
  obtain ⟨t, ht⟩ := sg2_odd j
  have eA : sg2 j * (2 * Int.ofNat j + 1) = 4 * t + 1 := by
    calc _ = (sg2 j * (2 * Int.ofNat j + 1) - 1) + 1 := by lib_int
      _ = _ := by rw [ht]
  obtain ⟨t', ht'⟩ := sg2_mod (Int.natAbs e)
  have eS : sg2 (Int.natAbs e) = 4 * t' + 1 - 2 * Int.ofNat (Int.natAbs e) := by
    calc _ = (sg2 (Int.natAbs e) - 1 + 2 * Int.ofNat (Int.natAbs e)) + 1 - 2 * Int.ofNat (Int.natAbs e) := by lib_int
      _ = _ := by rw [ht']
  have r : sg2 (Int.natAbs e) * sg2 j * (2 * Int.ofNat j + 1) + 2 * e - 1 =
      sg2 (Int.natAbs e) * (sg2 j * (2 * Int.ofNat j + 1)) + 2 * e - 1 := by lib_int
  rw [r, eA, eS]
  cases e with
  | ofNat k => exact ⟨4 * t * t' + t' - 2 * Int.ofNat k * t + t, by
      show (4 * t' + 1 - 2 * Int.ofNat k) * (4 * t + 1) + 2 * Int.ofNat k - 1 = _; lib_int⟩
  | negSucc k =>
    refine ⟨4 * t * t' + t' - t - 2 * Int.ofNat k * t - Int.ofNat k - 1, ?_⟩
    show (4 * t' + 1 - 2 * (Int.ofNat k + 1)) * (4 * t + 1) + 2 * -(Int.ofNat k + 1) - 1 = _
    lib_int

theorem phi_norm (e : Int) (j : Nat) : gn (phi e j) = 4 * (e * e) + (2 * Int.ofNat j + 1) * (2 * Int.ofNat j + 1) := by
  show sg2 (Int.natAbs e + j) * (2 * Int.ofNat j + 1) * (sg2 (Int.natAbs e + j) * (2 * Int.ofNat j + 1)) + 2 * e * (2 * e) = _
  have h := sg2_sq (Int.natAbs e + j)
  generalize sg2 (Int.natAbs e + j) = s at h
  calc _ = (s * s) * ((2 * Int.ofNat j + 1) * (2 * Int.ofNat j + 1)) + 4 * (e * e) := by lib_int
    _ = _ := by rw [h]; lib_int

theorem natAbs_sg2 (k j : Nat) : Int.natAbs (sg2 k * (2 * Int.ofNat j + 1)) = 2 * j + 1 := by
  cases sg2_pm k with
  | inl h => rw [h, show (1 : Int) * (2 * Int.ofNat j + 1) = 2 * Int.ofNat j + 1 by lib_int]; rfl
  | inr h => rw [h, show (-1 : Int) * (2 * Int.ofNat j + 1) = -(2 * Int.ofNat j + 1) by lib_int]; rfl

/-- Every primary (a, b) is φ(e, j) with b = 2e, |a| = 2j + 1. -/
theorem prim_param (a b : Int) (h : Prim (a, b)) : ∃ e j, phi e j = (a, b) := by
  obtain ⟨w, c, ha, hb⟩ := HeckePrime.odd_a a b h
  have hP : IDv 4 (a + b - 1) := h.2
  have key : ∀ j : Nat, (a = 2 * Int.ofNat j + 1 ∨ a = -(2 * Int.ofNat j + 1)) → ∃ e j, phi e j = (a, b) := by
    intro j hj
    refine ⟨c, j, ?_⟩
    have hX := (phi_prim c j).2
    obtain ⟨t1, h1⟩ := hX
    obtain ⟨t2, h2⟩ := hP
    have h1' : sg2 (Int.natAbs c + j) * (2 * Int.ofNat j + 1) + 2 * c - 1 = 4 * t1 := h1
    rw [hb] at h2
    show (sg2 (Int.natAbs c + j) * (2 * Int.ofNat j + 1), 2 * c) = (a, b)
    rw [hb]
    have hs := sg2_pm (Int.natAbs c + j)
    cases hs with
    | inl hs1 =>
      rw [hs1] at h1' ⊢
      cases hj with
      | inl ha1 => rw [ha1]; try exact congrArg (fun x => (x, 2 * c)) (by lib_int)
      | inr ha1 =>
        rw [ha1] at h2
        exact absurd (show 4 * Int.ofNat j + 3 - 1 = 4 * (t1 - t2) by
          calc _ = (1 * (2 * Int.ofNat j + 1) + 2 * c - 1) - (-(2 * Int.ofNat j + 1) + 2 * c - 1) := by lib_int
            _ = _ := by rw [h1', h2]; lib_int) (fun hh => InertFq.odd_ne_even4 _ _ hh)
    | inr hs1 =>
      rw [hs1] at h1' ⊢
      cases hj with
      | inr ha1 => rw [ha1]; try exact congrArg (fun x => (x, 2 * c)) (by lib_int)
      | inl ha1 =>
        rw [ha1] at h2
        exact absurd (show 4 * Int.ofNat j + 3 - 1 = 4 * (t2 - t1) by
          calc _ = (2 * Int.ofNat j + 1 + 2 * c - 1) - (-1 * (2 * Int.ofNat j + 1) + 2 * c - 1) := by lib_int
            _ = _ := by rw [h1', h2]; lib_int) (fun hh => InertFq.odd_ne_even4 _ _ hh)
  cases w with
  | ofNat t => exact key t (Or.inl (by rw [ha]))
  | negSucc t => exact key t (Or.inr (by rw [ha]; show 2 * -(Int.ofNat t + 1) + 1 = _; lib_int))

theorem two_cancel (c e : Int) (h : 2 * c = 2 * e) : c = e := by
  have hd : 2 * (c - e) = 0 := by rw [show 2 * (c - e) = 2 * c - 2 * e by lib_int, h]; lib_int
  have hz : c - e = 0 := by
    generalize c - e = d at hd
    cases d with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ k => exact absurd (Int.ofNat.inj (show Int.ofNat (2 * (k + 1)) = Int.ofNat 0 from hd)) (fun hh => Nat.noConfusion (show 2 * k + 1 + 1 = 0 by rw [← hh]; lib_nat))
    | negSucc k => exact absurd hd (fun hh => Int.noConfusion (show Int.negSucc (2 * k + 1) = Int.ofNat 0 from hh))
  calc c = (c - e) + e := by lib_int
    _ = e := by rw [hz]; lib_int

theorem phi_inj (e e' : Int) (j j' : Nat) (h : phi e j = phi e' j') : e = e' ∧ j = j' := by
  have h1 : sg2 (Int.natAbs e + j) * (2 * Int.ofNat j + 1) = sg2 (Int.natAbs e' + j') * (2 * Int.ofNat j' + 1) := congrArg Prod.fst h
  have h2 : 2 * e = 2 * e' := congrArg Prod.snd h
  refine ⟨two_cancel e e' h2, ?_⟩
  have h3 := congrArg Int.natAbs h1
  rw [natAbs_sg2, natAbs_sg2] at h3
  have h4 : 2 * j = 2 * j' := Nat.succ.inj h3
  exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) h4

end Hecke32

#print axioms Hecke32.sg2_mod
#print axioms Hecke32.sg2_pm
#print axioms Hecke32.sg2_add
#print axioms Hecke32.sg2_sq
#print axioms Hecke32.sg2_odd
#print axioms Hecke32.phi_prim
#print axioms Hecke32.phi_norm
#print axioms Hecke32.natAbs_sg2
#print axioms Hecke32.prim_param
#print axioms Hecke32.two_cancel
#print axioms Hecke32.phi_inj
