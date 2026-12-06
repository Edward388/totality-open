/-
  lang/CMEisen — T43, cycle 39 (GL2/ℚ, CM by ℤ[ω]): a_p(y² = x³ + 1) = 0 at every prime p ≡ 2 (mod 3).

  p = J + 2 prime, ℤ/p = ring (J + 1). If 3e = 2(p − 1) + 1 (possible exactly when p ≡ 2 mod 3), x ↦ x³ is a bijection
  of 𝔽_p with inverse x ↦ x^e. Then
    cube_inv, inv_cube   (x³)^e = x = (x^e)³
    sum_cube             Σ_x F(x³) = Σ_x F(x)
    sum_shift            Σ_x F(x + 1) = Σ_x F(x)
    char_sum_cube        Σ_x (x³ + 1)^h = Σ_x x^h = 0 for 1 ≤ h ≤ p − 2      (PowerSum)
    cm_eisen_inert       p = 6j + 5:  Σ_x (x³ + 1)^((p−1)/2) = 0, i.e. a_p = 0
  The inert primes of ℤ[ω] (Eisen: −3 is not a square) have a_p = 0 — the Galois side of the induced representation
  Ind ψ (Dihedral.ind_inert) — matching the automorphic side, as CMInert did for ℤ[i].

  Lean 4 core only, proofs by hand (lib_nat from lib_shared), no axioms.
-/
import W1.lang.HasseCM
import W1.lib.Semi

namespace CMEisen

open FTAChain ZMod YMChain FiniteRecChain Frobenius

variable (J : Nat)

theorem pw_self (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (e : Nat) (he : 3 * e = 2 * (J + 1) + 1)
    (x : Zp (J + 1)) : pw (ring (J + 1)) x (3 * e) = x := by
  rw [he]
  by_cases hx : x = (ring (J + 1)).zero
  · rw [hx]; exact HasseCM.pw_zero_succ (ring (J + 1)) _
  · show (ring (J + 1)).mul (pw (ring (J + 1)) x (2 * (J + 1))) x = x
    rw [show 2 * (J + 1) = (J + 1) * 2 by lib_nat, ← TwoPower.pwpow, unit_pow J hpr x hx, TwoPower.pwone, (ring (J + 1)).one_mul]

theorem cube_inv (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (e : Nat) (he : 3 * e = 2 * (J + 1) + 1)
    (x : Zp (J + 1)) : pw (ring (J + 1)) (pw (ring (J + 1)) x 3) e = x := by
  rw [TwoPower.pwpow]; exact pw_self J hpr e he x

theorem inv_cube (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (e : Nat) (he : 3 * e = 2 * (J + 1) + 1)
    (x : Zp (J + 1)) : pw (ring (J + 1)) (pw (ring (J + 1)) x e) 3 = x := by
  rw [TwoPower.pwpow, show e * 3 = 3 * e by lib_nat]; exact pw_self J hpr e he x

theorem sum_cube (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (e : Nat) (he : 3 * e = 2 * (J + 1) + 1)
    (F : Zp (J + 1) → Zp (J + 1)) :
    sumK (ring (J + 1)) (fun x => F (pw (ring (J + 1)) x 3)) (CMInert.allZ (J + 1) (J + 1 + 1)) = sumK (ring (J + 1)) F (CMInert.allZ (J + 1) (J + 1 + 1)) :=
  reindex (ring (J + 1)) _ (CMInert.complete_allZ (J + 1) (ring (J + 1))) (fun x => pw (ring (J + 1)) x 3) (fun x => pw (ring (J + 1)) x e)
    (cube_inv J hpr e he) (inv_cube J hpr e he) F

theorem sum_shift (F : Zp (J + 1) → Zp (J + 1)) :
    sumK (ring (J + 1)) (fun x => F ((ring (J + 1)).add x (ring (J + 1)).one)) (CMInert.allZ (J + 1) (J + 1 + 1)) = sumK (ring (J + 1)) F (CMInert.allZ (J + 1) (J + 1 + 1)) :=
  reindex (ring (J + 1)) _ (CMInert.complete_allZ (J + 1) (ring (J + 1))) (fun x => (ring (J + 1)).add x (ring (J + 1)).one) (fun x => (ring (J + 1)).add x ((ring (J + 1)).neg (ring (J + 1)).one))
    (fun x => by rw [(ring (J + 1)).add_assoc, (ring (J + 1)).add_neg, DetChain.add_zero'])
    (fun y => by rw [(ring (J + 1)).add_assoc, DetChain.add_neg', DetChain.add_zero']) F

/-- **The character sum of y² = x³ + 1 vanishes when cubing is a bijection.** -/
theorem char_sum_cube (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (e : Nat) (he : 3 * e = 2 * (J + 1) + 1)
    (h : Nat) (h1 : 1 ≤ h) (h2 : h ≤ J) :
    sumK (ring (J + 1)) (fun x => pw (ring (J + 1)) ((ring (J + 1)).add (pw (ring (J + 1)) x 3) (ring (J + 1)).one) h) (CMInert.allZ (J + 1) (J + 1 + 1)) = (ring (J + 1)).zero := by
  rw [sum_cube J hpr e he (fun y => pw (ring (J + 1)) ((ring (J + 1)).add y (ring (J + 1)).one) h), sum_shift J (fun y => pw (ring (J + 1)) y h)]
  exact HasseCM.ps_low J hpr h h1 h2

/-- **a_p(y² = x³ + 1) = 0 at p = 6j + 5.** -/
theorem cm_eisen_inert (j : Nat) (hpr : ∀ d, Dv d (6 * j + 3 + 1 + 1) → d = 1 ∨ d = 6 * j + 3 + 1 + 1) :
    sumK (ring (6 * j + 3 + 1)) (fun x => pw (ring (6 * j + 3 + 1)) ((ring (6 * j + 3 + 1)).add (pw (ring (6 * j + 3 + 1)) x 3)
      (ring (6 * j + 3 + 1)).one) (3 * j + 2)) (CMInert.allZ (6 * j + 3 + 1) (6 * j + 3 + 1 + 1))
      = (ring (6 * j + 3 + 1)).zero :=
  char_sum_cube (6 * j + 3) hpr (4 * j + 3) (by lib_nat) (3 * j + 2) (Nat.succ_le_succ (Nat.zero_le _))
    (by rw [show 6 * j + 3 = (3 * j + 2) + (3 * j + 1) by lib_nat]; exact Nat.le_add_right _ _)

end CMEisen

#print axioms CMEisen.pw_self
#print axioms CMEisen.cube_inv
#print axioms CMEisen.inv_cube
#print axioms CMEisen.sum_cube
#print axioms CMEisen.sum_shift
#print axioms CMEisen.char_sum_cube
#print axioms CMEisen.cm_eisen_inert
