/-
  lang/SexticFamily — T43, cycle 61: the CM family y² = x³ + D (all sextic twists of y² = x³ + 1).

  a_p(y² = x³ + D) = −ψ(D), ψ(D) = Σ_x χ(x³ + D) (CubicJacob).
    psi_inert       p ≡ 2 (mod 3) (3e = 2(p − 1) + 1): ψ(D) = 0 for every D        (cubing is a bijection, then shift)
    psi_classes     p ≡ 1 (mod 3), D ≠ 0: ψ(D)² ∈ {ψ(1)², ψ(g)², ψ(g²)²}          (D = g^r (g^q)³, CubicJacob.psi_sq_const)
  With CubicTrace/CubicSign (ψ(1) = −2a, p = a² + 3b², and A₀ − A₁ + A₂ = 0): every curve y² = x³ + D has a_p = 0 at the
  inert primes of ℤ[ω] and a_p² ∈ {A₀², A₁², A₂²} at the split ones — the sextic twists of the Hecke character of ℚ(√−3).

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.CubicSign
import W1.lang.CMEisen

namespace SexticFamily

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum JacobMoment CubicJacob DLog OrdMul

variable (m : Nat)

theorem cube_pw (x : Zp (2 * m + 1 + 1)) : cube m x = Frobenius.pw (ring (2 * m + 1 + 1)) x 3 := by
  unfold cube; show _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one x) x) x; lib_ring

/-- **a_p = 0 at the inert primes of ℤ[ω], for every D.** -/
theorem psi_inert (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (e : Nat)
    (he : 3 * e = 2 * (2 * m + 1 + 1) + 1) (D : Zp (2 * m + 1 + 1)) : psi m D = 0 := by
  have hr := reindex Z (L m) (compL m) (cube m) (fun x => Frobenius.pw (ring (2 * m + 1 + 1)) x e)
    (fun x => by rw [cube_pw]; exact CMEisen.cube_inv (2 * m + 1) hpr e he x)
    (fun y => by rw [cube_pw]; exact CMEisen.inv_cube (2 * m + 1) hpr e he y) (fun y => chi m ((ring (2 * m + 1 + 1)).add y D))
  show sumK Z (fun x => chi m ((ring (2 * m + 1 + 1)).add (cube m x) D)) (L m) = 0
  rw [hr, shift_sum m (chi m) D]
  exact chi_sum m hpr

/-- **ψ(D)² takes one of the three class values.** -/
theorem psi_classes (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (g : Zp (2 * m + 1 + 1))
    (hg : Ord (ring (2 * m + 1 + 1)) g (2 * m + 1 + 1)) (D : Zp (2 * m + 1 + 1)) (hD : D ≠ (ring (2 * m + 1 + 1)).zero) :
    psi m D * psi m D = psi m (ring (2 * m + 1 + 1)).one * psi m (ring (2 * m + 1 + 1)).one ∨ psi m D * psi m D = psi m g * psi m g ∨
      psi m D * psi m D = psi m ((ring (2 * m + 1 + 1)).mul g g) * psi m ((ring (2 * m + 1 + 1)).mul g g) := by
  have hg0 : g ≠ (ring (2 * m + 1 + 1)).zero := fun h => by
    have := hg.1; rw [h, HasseCM.pw_zero_succ] at this; exact PowerSum.one_ne_zero' (2 * m + 1) this.symm
  match mem_pows (2 * m + 1) g D _ (every_unit (2 * m + 1) hpr g hg D hD) with
  | ⟨k, _, hk⟩ =>
    match Order.divmod 2 k with
    | ⟨q, r, hqr, hr3⟩ =>
      have hD' : D = (ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) g r) (cube m (Frobenius.pw (ring (2 * m + 1 + 1)) g q)) := by
        rw [hk, hqr, show q * (2 + 1) + r = 3 * q + r by lib_nat, CubicClass.pw_split]; rfl
      have hgq := DLog.pw_ne_zero (2 * m + 1) hpr g hg0 q
      rw [hD', psi_sq_const m hpr _ _ hgq]
      cases r with
      | zero => left; rfl
      | succ r =>
        cases r with
        | zero => right; left; rw [show Frobenius.pw (ring (2 * m + 1 + 1)) g 1 = g from (ring (2 * m + 1 + 1)).one_mul g]
        | succ r =>
          cases r with
          | zero =>
            right; right
            rw [show Frobenius.pw (ring (2 * m + 1 + 1)) g 2 = (ring (2 * m + 1 + 1)).mul g g by show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one g) g = _; rw [(ring (2 * m + 1 + 1)).one_mul]]
          | succ r => exact absurd hr3 (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r)))))

end SexticFamily

#print axioms SexticFamily.cube_pw
#print axioms SexticFamily.psi_inert
#print axioms SexticFamily.psi_classes
