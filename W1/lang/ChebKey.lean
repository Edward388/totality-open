/-
  lang/ChebKey — T43, cycle 402: the order argument for Φ_ℓ, for every prime ℓ at once.

    geo_mul      (z − 1)·(1 + z + … + z^(n−1)) = z^n − 1
    ellth        geo z n = 0  ⟹  z^n = 1
    one_of       z^ℓ = 1, z^r = 1, r·a = ℓ·b + 1  ⟹  z = 1
    inv_nat      ℓ = j + 2 prime, 0 < r < ℓ  ⟹  r·a = ℓ·b + 1 for some a, b   (from the inverse in ℤ/ℓ)
    key          ℓ prime, geo z ℓ = 0, z^N = 1  ⟹  ℓ | N  or  geo 1 ℓ (= ℓ·1) = 0
  in any commutative ring (with Cheb.phi_fd: a root of f_d gives this situation with ℓ = 2d + 1).
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.Cheb
import W1.lang.Order

namespace Cheb

open FTAChain ZMod

variable {R : Type} (K : DetChain.CRing R)

theorem geo_mul (z : R) : ∀ n, K.mul (K.add z (K.neg K.one)) (geo K z n) = K.add (Frobenius.pw K z n) (K.neg K.one)
  | 0 => by show K.mul (K.add z (K.neg K.one)) K.zero = K.add K.one (K.neg K.one); lib_ring
  | n + 1 => by
    show K.mul (K.add z (K.neg K.one)) (K.add (geo K z n) (Frobenius.pw K z n)) = K.add (K.mul (Frobenius.pw K z n) z) (K.neg K.one)
    have ih := geo_mul z n
    calc _ = K.add (K.mul (K.add z (K.neg K.one)) (geo K z n)) (K.add (K.mul (Frobenius.pw K z n) z) (K.neg (Frobenius.pw K z n))) := by lib_ring
      _ = _ := by rw [ih]; lib_ring

theorem ellth (z : R) (n : Nat) (h : geo K z n = K.zero) : Frobenius.pw K z n = K.one := by
  have e := geo_mul K z n
  rw [h] at e
  calc _ = K.add (K.add (Frobenius.pw K z n) (K.neg K.one)) K.one := by lib_ring
    _ = K.one := by rw [← e]; lib_ring

theorem one_of (u : R) (L : Nat) (hL : Frobenius.pw K u L = K.one) (r a b : Nat) (hr : Frobenius.pw K u r = K.one)
    (hab : r * a = L * b + 1) : u = K.one := by
  calc u = K.mul (Frobenius.pw K (Frobenius.pw K u L) b) u := by rw [hL, TwoPower.pwone]; lib_ring
    _ = Frobenius.pw K u (L * b + 1) := by rw [TwoPower.pwpow]; rfl
    _ = Frobenius.pw K (Frobenius.pw K u r) a := by rw [TwoPower.pwpow, hab]
    _ = K.one := by rw [hr, TwoPower.pwone]

theorem inv_nat (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (r : Nat) (hr : r + 1 < j + 1 + 1) :
    ∃ a b, (r + 1) * a = (j + 1 + 1) * b + 1 := by
  have hx : (⟨r + 1, hr⟩ : Zp (j + 1)) ≠ (ring (j + 1)).zero := fun e => by
    rw [show (ring (j + 1)).zero = mk (j + 1) 0 from rfl] at e
    unfold mk at e
    exact Nat.noConfusion (Subtype.mk.inj e)
  have hinv := inv_exists j hpr ⟨r + 1, hr⟩ hx
  generalize Frobenius.pw (ring (j + 1)) ⟨r + 1, hr⟩ j = y at hinv
  rw [show (ring (j + 1)).mul y ⟨r + 1, hr⟩ = mk (j + 1) (y.val * (r + 1)) from rfl,
    show (ring (j + 1)).one = mk (j + 1) 1 from rfl] at hinv
  unfold mk at hinv
  have h1 : md (j + 1) (y.val * (r + 1)) = md (j + 1) 1 := Subtype.mk.inj hinv
  rw [md_small (j + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ j))] at h1
  obtain ⟨q, hq⟩ := md_spec (j + 1) (y.val * (r + 1))
  rw [h1] at hq
  exact ⟨y.val, q, by rw [Nat.mul_comm, hq]; lib_nat⟩

/-- **Order of a root of Φ_ℓ**: ℓ prime, Φ_ℓ(z) = 0, z^N = 1 ⟹ ℓ | N or ℓ = 0 in the ring. -/
theorem key (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (u : R) (h : geo K u (j + 1 + 1) = K.zero)
    (N : Nat) (hN : Frobenius.pw K u N = K.one) : Dv (j + 1 + 1) N ∨ geo K K.one (j + 1 + 1) = K.zero := by
  have hL := ellth K u _ h
  obtain ⟨q, r, hqr, hr⟩ := Order.divmod (j + 1) N
  have hxr : Frobenius.pw K u r = K.one := by
    rw [← Order.pw_qe K u (j + 1 + 1) r hL q]; rw [← hqr]; exact hN
  match r, hr, hxr, hqr with
  | 0, _, _, hqr => exact Or.inl ⟨q, by rw [hqr]; rfl⟩
  | r + 1, hr, hxr, _ =>
    obtain ⟨a, b, hab⟩ := inv_nat j hpr r hr
    have hu := one_of K u (j + 1 + 1) hL (r + 1) a b hxr hab
    rw [hu] at h
    exact Or.inr h

end Cheb

#print axioms Cheb.geo_mul
#print axioms Cheb.ellth
#print axioms Cheb.one_of
#print axioms Cheb.inv_nat
#print axioms Cheb.key
