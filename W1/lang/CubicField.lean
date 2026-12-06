/-
  lang/CubicField — T43, cycle 145: 𝔽_p[t]/(t³ − c) has no zero divisors when c is a non-cube (p = 3m + 1).

  σ(x) = x^p = (a, ωb, ω²d), ω = c^m ≠ 1, ω³ = 1:
    omega3, omega_ne, omega2_ne      ω³ = 1, ω ≠ 1, ω² ≠ 1
    fixed_scalar                     σ(x) = x ⇒ x = (a, 0, 0)
    norm_fixed                       N(x) = x^(1+p+p²) satisfies σ(N) = N              (σ³ = id)
    norm_zero                        N(x) = 0 ⇒ x = 0                                   (x = x^(p³) = N(x)·x^(…))
    inverse3, nozd3                  x ≠ 0 ⇒ x · (x^(p+p²)·N⁻¹) = 1; no zero divisors

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.CubicFrob
import W1.lang.ConicSum

namespace CubicField

open FTAChain ZMod Frobenius CubicFrob

variable (J : Nat) (c : Zp (J + 1)) (m : Nat)

theorem omega3 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 = 3 * m) (hc0 : c ≠ (ring (J + 1)).zero) :
    (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m)) = (ring (J + 1)).one := by
  rw [show (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m)) = pw (ring (J + 1)) (Frobenius.pw (ring (J + 1)) c m) 3 by show _ = (ring (J + 1)).mul ((ring (J + 1)).mul ((ring (J + 1)).mul (ring (J + 1)).one _) _) _; lib_ring,
    TwoPower.pwpow, show m * 3 = J + 1 by rw [hJ]; lib_nat]
  exact unit_pow J hpr c hc0

theorem omega2_ne (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 = 3 * m) (hc0 : c ≠ (ring (J + 1)).zero)
    (hω : (Frobenius.pw (ring (J + 1)) c m) ≠ (ring (J + 1)).one) : (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m) ≠ (ring (J + 1)).one := fun e => hω (by
  have h3 := omega3 J c m hpr hJ hc0
  rw [e, (ring (J + 1)).mul_comm, (ring (J + 1)).one_mul] at h3; exact h3)

theorem cancel (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (u y : Zp (J + 1)) (hu : u ≠ (ring (J + 1)).one)
    (h : (ring (J + 1)).mul u y = y) : y = (ring (J + 1)).zero := by
  have e : (ring (J + 1)).mul ((ring (J + 1)).add u ((ring (J + 1)).neg (ring (J + 1)).one)) y = (ring (J + 1)).zero := by
    rw [DetChain.right_distrib, h, DetChain.neg_mul_left, (ring (J + 1)).one_mul, (ring (J + 1)).add_neg]
  cases nozd J hpr _ _ e with
  | inl h1 =>
    exfalso; apply hu
    have := congrArg (fun z => (ring (J + 1)).add z (ring (J + 1)).one) h1
    show u = (ring (J + 1)).one
    have h2 : (ring (J + 1)).add ((ring (J + 1)).add u ((ring (J + 1)).neg (ring (J + 1)).one)) (ring (J + 1)).one = (ring (J + 1)).add (ring (J + 1)).zero (ring (J + 1)).one := this
    rw [(ring (J + 1)).add_assoc, DetChain.add_neg' (ring (J + 1)) (ring (J + 1)).one, DetChain.add_zero', (ring (J + 1)).zero_add] at h2
    exact h2
  | inr h2 => exact h2

/-- **σ-fixed elements are scalars.** -/
theorem fixed_scalar (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 = 3 * m) (hc0 : c ≠ (ring (J + 1)).zero)
    (hω : (Frobenius.pw (ring (J + 1)) c m) ≠ (ring (J + 1)).one) (x : Zp (J + 1) × Zp (J + 1) × Zp (J + 1))
    (h : pw (Cubic.cubic (ring (J + 1)) c) x (J + 1 + 1) = x) : x = (x.1, (ring (J + 1)).zero, (ring (J + 1)).zero) := by
  rw [frob3 J c hpr m hJ] at h
  have h2 : (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) x.2.1 = x.2.1 := congrArg (fun z => z.2.1) h
  have h3 : (ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m)) x.2.2 = x.2.2 := congrArg (fun z => z.2.2) h
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact cancel J hpr _ _ hω h2
    · exact cancel J hpr _ _ (omega2_ne J c m hpr hJ hc0 hω) h3

def Nm (x : Zp (J + 1) × Zp (J + 1) × Zp (J + 1)) : Zp (J + 1) × Zp (J + 1) × Zp (J + 1) :=
  (Cubic.cubic (ring (J + 1)) c).mul x ((Cubic.cubic (ring (J + 1)) c).mul (pw (Cubic.cubic (ring (J + 1)) c) x (J + 1 + 1)) (pw (Cubic.cubic (ring (J + 1)) c) x ((J + 1 + 1) * (J + 1 + 1))))

theorem sigma3 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 = 3 * m) (hc0 : c ≠ (ring (J + 1)).zero) (x : Zp (J + 1) × Zp (J + 1) × Zp (J + 1)) :
    pw (Cubic.cubic (ring (J + 1)) c) x ((J + 1 + 1) * (J + 1 + 1) * (J + 1 + 1)) = x := by
  rw [← TwoPower.pwpow, ← TwoPower.pwpow, frob3 J c hpr m hJ, frob3 J c hpr m hJ, frob3 J c hpr m hJ]
  have h3 := omega3 J c m hpr hJ hc0
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · show (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) x.2.1)) = x.2.1
      rw [show (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) x.2.1)) = (ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m))) x.2.1 by lib_ring, h3, (ring (J + 1)).one_mul]
    · show (ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m)) ((ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m)) ((ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m)) x.2.2)) = x.2.2
      rw [show (ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m)) ((ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m)) ((ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m)) x.2.2))
          = (ring (J + 1)).mul ((ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m))) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m)))) x.2.2 by lib_ring, h3]
      rw [(ring (J + 1)).one_mul, (ring (J + 1)).one_mul]

theorem norm_fixed (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 = 3 * m) (hc0 : c ≠ (ring (J + 1)).zero) (x : Zp (J + 1) × Zp (J + 1) × Zp (J + 1)) : pw (Cubic.cubic (ring (J + 1)) c) (Nm J c x) (J + 1 + 1) = Nm J c x := by
  unfold Nm
  rw [pw_mul, pw_mul, TwoPower.pwpow, TwoPower.pwpow, show (J + 1 + 1) * (J + 1 + 1) * (J + 1 + 1) = (J + 1 + 1) * (J + 1 + 1) * (J + 1 + 1) from rfl, sigma3 J c m hpr hJ hc0]
  lib_ring

theorem norm_pw (x : Zp (J + 1) × Zp (J + 1) × Zp (J + 1)) : pw (Cubic.cubic (ring (J + 1)) c) x (1 + (J + 1 + 1) + (J + 1 + 1) * (J + 1 + 1)) = Nm J c x := by
  rw [HasseCM.pw_add', HasseCM.pw_add']
  unfold Nm
  rw [show pw (Cubic.cubic (ring (J + 1)) c) x 1 = x from (Cubic.cubic (ring (J + 1)) c).one_mul x]
  lib_ring

theorem norm_zero (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 = 3 * m) (hc0 : c ≠ (ring (J + 1)).zero) (x : Zp (J + 1) × Zp (J + 1) × Zp (J + 1)) (h : Nm J c x = (Cubic.cubic (ring (J + 1)) c).zero) : x = (Cubic.cubic (ring (J + 1)) c).zero := by
  rw [← sigma3 J c m hpr hJ hc0 x, show (J + 1 + 1) * (J + 1 + 1) * (J + 1 + 1) = (1 + (J + 1 + 1) + (J + 1 + 1) * (J + 1 + 1)) + (J * J * J + 5 * J * J + 7 * J + 1) by lib_nat,
    HasseCM.pw_add', norm_pw, h]
  exact DetChain.zero_mul' (Cubic.cubic (ring (J + 1)) c) _

theorem norm_scalar (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 = 3 * m) (hc0 : c ≠ (ring (J + 1)).zero) (hω : (Frobenius.pw (ring (J + 1)) c m) ≠ (ring (J + 1)).one) (x : Zp (J + 1) × Zp (J + 1) × Zp (J + 1)) :
    Nm J c x = ((Nm J c x).1, (ring (J + 1)).zero, (ring (J + 1)).zero) :=
  fixed_scalar J c m hpr hJ hc0 hω _ (norm_fixed J c m hpr hJ hc0 x)

/-- **Inverses in 𝔽_p[∛c].** -/
theorem inverse3 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 = 3 * m) (hc0 : c ≠ (ring (J + 1)).zero) (hω : (Frobenius.pw (ring (J + 1)) c m) ≠ (ring (J + 1)).one) (x : Zp (J + 1) × Zp (J + 1) × Zp (J + 1)) (hx : x ≠ (Cubic.cubic (ring (J + 1)) c).zero) :
    (Cubic.cubic (ring (J + 1)) c).mul x ((Cubic.cubic (ring (J + 1)) c).mul ((Cubic.cubic (ring (J + 1)) c).mul (pw (Cubic.cubic (ring (J + 1)) c) x (J + 1 + 1)) (pw (Cubic.cubic (ring (J + 1)) c) x ((J + 1 + 1) * (J + 1 + 1)))) (pw (ring (J + 1)) (Nm J c x).1 J, (ring (J + 1)).zero, (ring (J + 1)).zero)) = (Cubic.cubic (ring (J + 1)) c).one := by
  have hs := norm_scalar J c m hpr hJ hc0 hω x
  have hn : (Nm J c x).1 ≠ (ring (J + 1)).zero := fun e => hx (norm_zero J c m hpr hJ hc0 x (by rw [hs, e]; rfl))
  have hinv := inv_exists J hpr _ hn
  rw [← (Cubic.cubic (ring (J + 1)) c).mul_assoc, show (Cubic.cubic (ring (J + 1)) c).mul x ((Cubic.cubic (ring (J + 1)) c).mul (pw (Cubic.cubic (ring (J + 1)) c) x (J + 1 + 1)) (pw (Cubic.cubic (ring (J + 1)) c) x ((J + 1 + 1) * (J + 1 + 1)))) = Nm J c x from rfl, hs, scal_mul]
  apply Prod.ext
  · show (ring (J + 1)).mul (Nm J c x).1 (pw (ring (J + 1)) (Nm J c x).1 J) = (ring (J + 1)).one; rw [(ring (J + 1)).mul_comm]; exact hinv
  · apply Prod.ext
    · show (ring (J + 1)).mul (Nm J c x).1 (ring (J + 1)).zero = (ring (J + 1)).zero; exact DetChain.mul_zero (ring (J + 1)) _
    · show (ring (J + 1)).mul (Nm J c x).1 (ring (J + 1)).zero = (ring (J + 1)).zero; exact DetChain.mul_zero (ring (J + 1)) _

theorem nozd3 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 = 3 * m) (hc0 : c ≠ (ring (J + 1)).zero) (hω : (Frobenius.pw (ring (J + 1)) c m) ≠ (ring (J + 1)).one) : DetChain.NoZD (Cubic.cubic (ring (J + 1)) c) := fun x y e => by
  by_cases hx : x = (Cubic.cubic (ring (J + 1)) c).zero
  · exact Or.inl hx
  · right
    have hi := inverse3 J c m hpr hJ hc0 hω x hx
    generalize (Cubic.cubic (ring (J + 1)) c).mul ((Cubic.cubic (ring (J + 1)) c).mul (pw (Cubic.cubic (ring (J + 1)) c) x (J + 1 + 1)) (pw (Cubic.cubic (ring (J + 1)) c) x ((J + 1 + 1) * (J + 1 + 1)))) (pw (ring (J + 1)) (Nm J c x).1 J, (ring (J + 1)).zero, (ring (J + 1)).zero) = v at hi
    calc y = (Cubic.cubic (ring (J + 1)) c).mul (Cubic.cubic (ring (J + 1)) c).one y := ((Cubic.cubic (ring (J + 1)) c).one_mul y).symm
      _ = (Cubic.cubic (ring (J + 1)) c).mul ((Cubic.cubic (ring (J + 1)) c).mul x v) y := by rw [hi]
      _ = (Cubic.cubic (ring (J + 1)) c).mul v ((Cubic.cubic (ring (J + 1)) c).mul x y) := by lib_ring
      _ = (Cubic.cubic (ring (J + 1)) c).zero := by rw [e]; exact DetChain.mul_zero (Cubic.cubic (ring (J + 1)) c) _

end CubicField

#print axioms CubicField.omega3
#print axioms CubicField.omega2_ne
#print axioms CubicField.cancel
#print axioms CubicField.fixed_scalar
#print axioms CubicField.Nm
#print axioms CubicField.sigma3
#print axioms CubicField.norm_fixed
#print axioms CubicField.norm_pw
#print axioms CubicField.norm_zero
#print axioms CubicField.norm_scalar
#print axioms CubicField.inverse3
#print axioms CubicField.nozd3
