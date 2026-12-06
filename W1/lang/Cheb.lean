/-
  lang/Cheb — T43, cycle 401: the identities behind the Euclid proofs for p ≡ −1 (mod ℓ), for every degree at once.

    C s k        C₀ = 2, C₁ = s, C_{k+2} = s·C_{k+1} − C_k            (z^k + z^{−k} as a polynomial in s = z + z^{−1})
    cheb         z·w = 1  ⟹  z^k + w^k = C_k(z + w)                   (all k)
    geo z n      1 + z + … + z^(n−1);   geo_shift: z·geo n + 1 = geo n + z^n
    tsum         T_d = 1 + Σ_{k=1}^{d} (z^k + w^k)
    phi_gen      z·w = 1  ⟹  z^d · T_d = 1 + z + … + z^(2d)
    fd, tsum_fd, phi_fd   f_d = 1 + C₁ + … + C_d, T_d = f_d(z + w), z^d f_d(z + w) = Φ_{2d+1}(z)
  in any commutative ring. Replaces the per-ℓ certificates of Seven7/Nine9/Ell11/Ell13 (whose size grows with ℓ: ℓ = 19 did
  not finish in 120 s). Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.TwoPower
import W1.lib.RingTac
import W1.lib.Semi

namespace Cheb

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

def C (s : R) : Nat → R
  | 0 => K.add K.one K.one
  | 1 => s
  | k + 2 => K.add (K.mul s (C s (k + 1))) (K.neg (C s k))

theorem cheb2 (z w : R) (h : K.mul z w = K.one) : ∀ k,
    K.add (Frobenius.pw K z k) (Frobenius.pw K w k) = C K (K.add z w) k ∧
    K.add (Frobenius.pw K z (k + 1)) (Frobenius.pw K w (k + 1)) = C K (K.add z w) (k + 1)
  | 0 => ⟨rfl, by show K.add (K.mul K.one z) (K.mul K.one w) = K.add z w; lib_ring⟩
  | k + 1 => by
    obtain ⟨h0, h1⟩ := cheb2 z w h k
    refine ⟨h1, ?_⟩
    show _ = K.add (K.mul (K.add z w) (C K (K.add z w) (k + 1))) (K.neg (C K (K.add z w) k))
    rw [← h1, ← h0]
    show K.add (K.mul (K.mul (Frobenius.pw K z k) z) z) (K.mul (K.mul (Frobenius.pw K w k) w) w) =
      K.add (K.mul (K.add z w) (K.add (K.mul (Frobenius.pw K z k) z) (K.mul (Frobenius.pw K w k) w)))
        (K.neg (K.add (Frobenius.pw K z k) (Frobenius.pw K w k)))
    generalize Frobenius.pw K z k = a
    generalize Frobenius.pw K w k = c
    calc _ = K.add (K.add (K.mul (K.add z w) (K.add (K.mul a z) (K.mul c w))) (K.neg (K.add a c)))
          (K.mul (K.add a c) (K.add K.one (K.neg (K.mul z w)))) := by lib_ring
      _ = _ := by rw [h]; lib_ring

theorem cheb (z w : R) (h : K.mul z w = K.one) (k : Nat) :
    K.add (Frobenius.pw K z k) (Frobenius.pw K w k) = C K (K.add z w) k := (cheb2 K z w h k).1

def geo (z : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (geo z n) (Frobenius.pw K z n)

theorem geo_shift (z : R) : ∀ n, K.add (K.mul z (geo K z n)) K.one = K.add (geo K z n) (Frobenius.pw K z n)
  | 0 => by show K.add (K.mul z K.zero) K.one = K.add K.zero K.one; lib_ring
  | n + 1 => by
    show K.add (K.mul z (K.add (geo K z n) (Frobenius.pw K z n))) K.one =
      K.add (K.add (geo K z n) (Frobenius.pw K z n)) (K.mul (Frobenius.pw K z n) z)
    have ih := geo_shift z n
    calc _ = K.add (K.add (K.mul z (geo K z n)) K.one) (K.mul (Frobenius.pw K z n) z) := by lib_ring
      _ = _ := by rw [ih]

def tsum (z w : R) : Nat → R
  | 0 => K.one
  | d + 1 => K.add (tsum z w d) (K.add (Frobenius.pw K z (d + 1)) (Frobenius.pw K w (d + 1)))

theorem phi_gen (z w : R) (h : K.mul z w = K.one) : ∀ d,
    K.mul (Frobenius.pw K z d) (tsum K z w d) = geo K z (2 * d + 1)
  | 0 => by show K.mul K.one K.one = K.add K.zero K.one; lib_ring
  | d + 1 => by
    have ih := phi_gen z w h d
    have e1 : K.mul (Frobenius.pw K z (d + 1)) (Frobenius.pw K z (d + 1)) = Frobenius.pw K z (2 * d + 1 + 1) := by
      rw [show 2 * d + 1 + 1 = (d + 1) + (d + 1) by lib_nat]
      exact (LinkIntegralZN.pw_add K z (d + 1) (d + 1)).symm
    have e2 : K.mul (Frobenius.pw K z (d + 1)) (Frobenius.pw K w (d + 1)) = K.one := by
      rw [← Frobenius.pw_mul, h, TwoPower.pwone]
    have g := geo_shift K z (2 * d + 1)
    rw [show 2 * (d + 1) + 1 = 2 * d + 1 + 1 + 1 by lib_nat]
    show K.mul (K.mul (Frobenius.pw K z d) z) (K.add (tsum K z w d) (K.add (Frobenius.pw K z (d + 1)) (Frobenius.pw K w (d + 1)))) =
      K.add (K.add (geo K z (2 * d + 1)) (Frobenius.pw K z (2 * d + 1))) (Frobenius.pw K z (2 * d + 1 + 1))
    rw [show Frobenius.pw K z (d + 1) = K.mul (Frobenius.pw K z d) z from rfl] at e1 e2 ⊢
    calc _ = K.add (K.add (K.mul z (K.mul (Frobenius.pw K z d) (tsum K z w d))) (K.mul (K.mul (Frobenius.pw K z d) z) (K.mul (Frobenius.pw K z d) z)))
          (K.mul (K.mul (Frobenius.pw K z d) z) (Frobenius.pw K w (d + 1))) := by lib_ring
      _ = K.add (K.add (K.mul z (geo K z (2 * d + 1))) K.one) (Frobenius.pw K z (2 * d + 1 + 1)) := by rw [ih, e1, e2]; lib_ring
      _ = _ := by rw [g]

/-- f_d(s) = 1 + C₁(s) + … + C_d(s): the minimal polynomial of 2cos(2π/(2d + 1)) when 2d + 1 is prime. -/
def fd (s : R) : Nat → R
  | 0 => K.one
  | d + 1 => K.add (fd s d) (C K s (d + 1))

theorem tsum_fd (z w : R) (h : K.mul z w = K.one) : ∀ d, tsum K z w d = fd K (K.add z w) d
  | 0 => rfl
  | d + 1 => by
    show K.add (tsum K z w d) _ = K.add (fd K (K.add z w) d) _
    rw [tsum_fd z w h d, cheb K z w h (d + 1)]

/-- **z^d · f_d(z + w) = 1 + z + … + z^(2d)** whenever z·w = 1. -/
theorem phi_fd (z w : R) (h : K.mul z w = K.one) (d : Nat) :
    K.mul (Frobenius.pw K z d) (fd K (K.add z w) d) = geo K z (2 * d + 1) := by
  rw [← tsum_fd K z w h d]; exact phi_gen K z w h d

end Cheb

#print axioms Cheb.cheb2
#print axioms Cheb.cheb
#print axioms Cheb.geo_shift
#print axioms Cheb.phi_gen
#print axioms Cheb.tsum_fd
#print axioms Cheb.phi_fd
