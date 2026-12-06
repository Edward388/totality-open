/-
  lang/CubeTrace — T43, cycle 147: y² = x³ − x over 𝔽_{p³} (p ≡ 1 mod 12): a = 2 Re π with π primary of norm p³.

  i ∈ 𝔽_p (p ≡ 1 mod 4) embeds as (i, 0, 0) with (i, 0, 0)² = −1 in 𝔽_{p³}; an injective key on triples; FinPrimary.
    key3, key3_inj, i3_sq, cube_trace
  Hasse's bound and the CM shape over the odd-degree field 𝔽_{p³}.

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.CubicInst
import W1.lang.FinPrimary
import W1.lang.Fp2Count

namespace CubeTrace

open FTAChain ZMod YMChain FiniteRecChain

def key3 (r : Nat) (x : Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1)) : Nat :=
  x.1.val * ((2 * r + 1 + 1 + 1) * (2 * r + 1 + 1 + 1)) + (x.2.1.val * (2 * r + 1 + 1 + 1) + x.2.2.val)

theorem key3_inj (r : Nat) (x y : Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1)) (h : key3 r x = key3 r y) : x = y := by
  have lt2 : ∀ z : Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1), z.1.val * (2 * r + 1 + 1 + 1) + z.2.val < (2 * r + 1 + 1 + 1) * (2 * r + 1 + 1 + 1) := fun z =>
    calc z.1.val * (2 * r + 1 + 1 + 1) + z.2.val < z.1.val * (2 * r + 1 + 1 + 1) + (2 * r + 1 + 1 + 1) := Nat.add_lt_add_left z.2.property _
      _ = (z.1.val + 1) * (2 * r + 1 + 1 + 1) := (Nat.succ_mul z.1.val (2 * r + 1 + 1 + 1)).symm
      _ ≤ (2 * r + 1 + 1 + 1) * (2 * r + 1 + 1 + 1) := Nat.mul_le_mul_right _ z.1.property
  match Fp2Count.divmod_unique _ _ _ _ _ (lt2 x.2) (lt2 y.2) h with
  | ⟨h1, h2⟩ =>
    match Fp2Count.divmod_unique _ _ _ _ _ x.2.2.property y.2.2.property h2 with
    | ⟨h3, h4⟩ => exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h3) (Subtype.ext h4))

theorem i3_sq (r : Nat) (c : Zp (2 * r + 1 + 1)) (i : Zp (2 * r + 1 + 1)) (hi : (ring (2 * r + 1 + 1)).mul i i = (ring (2 * r + 1 + 1)).neg (ring (2 * r + 1 + 1)).one) :
    (Cubic.cubic (ring (2 * r + 1 + 1)) c).mul (i, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero) (i, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero) = (Cubic.cubic (ring (2 * r + 1 + 1)) c).neg (Cubic.cubic (ring (2 * r + 1 + 1)) c).one := by
  rw [CubicFrob.scal_mul, hi]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · show (ring (2 * r + 1 + 1)).mul i (ring (2 * r + 1 + 1)).zero = (ring (2 * r + 1 + 1)).neg (ring (2 * r + 1 + 1)).zero; rw [DetChain.mul_zero]; exact (DetChain.neg_unique (ring (2 * r + 1 + 1)) _ _ ((ring (2 * r + 1 + 1)).zero_add _))
    · show (ring (2 * r + 1 + 1)).mul i (ring (2 * r + 1 + 1)).zero = (ring (2 * r + 1 + 1)).neg (ring (2 * r + 1 + 1)).zero; rw [DetChain.mul_zero]; exact (DetChain.neg_unique (ring (2 * r + 1 + 1)) _ _ ((ring (2 * r + 1 + 1)).zero_add _))

/-- **y² = x³ − x over 𝔽_{p³}: a = 2 Re π, π primary of norm p³** (given i ∈ 𝔽_p). -/
theorem cube_trace (r : Nat) (c : Zp (2 * r + 1 + 1)) (m : Nat) (hpr : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = (2 * r + 1 + 1 + 1)) (hJ : 2 * r + 1 + 1 = 3 * m) (hc0 : c ≠ (ring (2 * r + 1 + 1)).zero) (hω : (Frobenius.pw (ring (2 * r + 1 + 1)) c m) ≠ (ring (2 * r + 1 + 1)).one) (i : Zp (2 * r + 1 + 1)) (hi : (ring (2 * r + 1 + 1)).mul i i = (ring (2 * r + 1 + 1)).neg (ring (2 * r + 1 + 1)).one) :
    ∃ a b : Int, a * a + b * b = Int.ofNat ((2 * r + 1 + 1 + 1) * ((2 * r + 1 + 1 + 1) * (2 * r + 1 + 1 + 1))) ∧ GaussInt.Primary ⟨a, b⟩ ∧
      -sumK LibInt.intR (fun x => FinField.chi (CubicInst.ffc r c m hpr hJ hc0 hω) (FinSign.f (CubicInst.ffc r c m hpr hJ hc0 hω) x)) (CubicInst.ffc r c m hpr hJ hc0 hω).els = 2 * a := by
  match FinPrimary.fin_ap_primary (CubicInst.ffc r c m hpr hJ hc0 hω) (key3 r) (key3_inj r) (i, (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero) (i3_sq r c i hi) with
  | ⟨a, b, hab, hP, hS⟩ =>
    refine ⟨a, b, ?_, hP, hS⟩
    rw [hab, CubicInst.cube_form]; rfl

end CubeTrace

#print axioms CubeTrace.key3
#print axioms CubeTrace.key3_inj
#print axioms CubeTrace.i3_sq
#print axioms CubeTrace.cube_trace
