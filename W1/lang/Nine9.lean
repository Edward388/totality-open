/-
  lang/Nine9 — T43, cycle 398: Dirichlet for p ≡ 8 (mod 9), part 1 (ring-theoretic tools).

    phi9        z·w = 1, f(X) = X³ − 3X + 1  ⟹  z³ f(z + w) = 1 + z³ + z⁶ = Φ₉(z)   (f = minimal polynomial of 2cos(2π/9))
    ninth       Φ₉(z) = 0  ⟹  z⁹ = 1
    cube_three  Φ₉(z) = 0, z³ = 1  ⟹  3 = 0
    one_of      z⁹ = 1, z^r = 1, r·a = 9b + 1  ⟹  z = 1
    key9        Φ₉(z) = 0, z^N = 1  ⟹  9 | N or 3 = 0
  in any commutative ring. Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.Order
import W1.lang.TwoPower
import W1.lib.RingTac

namespace Nine

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

theorem phi9 (u v : R) (huv : K.mul u v = K.one) :
    K.mul (K.mul u (K.mul u u)) (K.add (K.add (K.mul (K.add (u) (v)) (K.mul (K.add (u) (v)) (K.add (u) (v)))) (K.neg (K.mul (K.add (K.one) (K.add (K.one) (K.one))) (K.add (u) (v))))) (K.one)) = K.add (K.add (K.one) (K.mul (u) (K.mul (u) (u)))) (K.mul (K.mul (u) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u)))) := by
  calc _ = K.add (K.add (K.add (K.one) (K.mul (u) (K.mul (u) (u)))) (K.mul (K.mul (u) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u))))) (K.mul (K.add (K.add (K.one) (K.mul v (u))) (K.add (K.mul v (K.mul v (K.mul u (u)))) (K.add (K.mul (K.add K.one (K.add K.one K.one)) (K.mul v (K.mul u (K.mul u (u))))) (K.mul (K.add K.one (K.add K.one K.one)) (K.mul u (K.mul u (K.mul u (u)))))))) (K.add (K.mul u v) (K.neg K.one))) := by lib_ring
    _ = _ := by rw [huv]; lib_ring

theorem pw9 (u : R) : Frobenius.pw K u 9 = K.mul (K.mul u (K.mul u u)) (K.mul (K.mul u (K.mul u u)) (K.mul u (K.mul u u))) := by
  show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one u) u) u) u) u) u) u) u) u = _
  lib_ring

theorem pw3 (u : R) : Frobenius.pw K u 3 = K.mul u (K.mul u u) := by
  show K.mul (K.mul (K.mul K.one u) u) u = _
  lib_ring

theorem ninth (u : R) (h : K.add (K.add (K.one) (K.mul (u) (K.mul (u) (u)))) (K.mul (K.mul (u) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u)))) = K.zero) : Frobenius.pw K u 9 = K.one := by
  rw [pw9 K u]
  calc _ = K.add (K.mul (K.add (K.mul u (K.mul u u)) (K.neg K.one)) (K.add (K.add (K.one) (K.mul (u) (K.mul (u) (u)))) (K.mul (K.mul (u) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u)))))) K.one := by lib_ring
    _ = K.one := by rw [h]; lib_ring

theorem cube_three (u : R) (h : K.add (K.add (K.one) (K.mul (u) (K.mul (u) (u)))) (K.mul (K.mul (u) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u)))) = K.zero) (hc : Frobenius.pw K u 3 = K.one) : K.add K.one (K.add K.one K.one) = K.zero := by
  rw [pw3 K u] at hc
  calc _ = K.add K.one (K.add (K.mul u (K.mul u u)) (K.mul (K.mul u (K.mul u u)) (K.mul u (K.mul u u)))) := by rw [hc]; lib_ring
    _ = K.add (K.add (K.one) (K.mul (u) (K.mul (u) (u)))) (K.mul (K.mul (u) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u)))) := by lib_ring
    _ = K.zero := h

theorem one_of (u : R) (h9 : Frobenius.pw K u 9 = K.one) (r a b : Nat) (hr : Frobenius.pw K u r = K.one) (hab : r * a = 9 * b + 1) :
    u = K.one := by
  calc u = K.mul (Frobenius.pw K (Frobenius.pw K u 9) b) u := by rw [h9, TwoPower.pwone]; lib_ring
    _ = Frobenius.pw K u (9 * b + 1) := by rw [TwoPower.pwpow]; rfl
    _ = Frobenius.pw K (Frobenius.pw K u r) a := by rw [TwoPower.pwpow, hab]
    _ = K.one := by rw [hr, TwoPower.pwone]

theorem key9 (u : R) (h : K.add (K.add (K.one) (K.mul (u) (K.mul (u) (u)))) (K.mul (K.mul (u) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u)))) = K.zero) (N : Nat) (hN : Frobenius.pw K u N = K.one) :
    Dv 9 N ∨ K.add K.one (K.add K.one K.one) = K.zero := by
  have h9 := ninth K u h
  obtain ⟨q, r, hqr, hr⟩ := Order.divmod 8 N
  have hxr : Frobenius.pw K u r = K.one := by
    rw [← Order.pw_qe K u 9 r h9 q]; rw [← hqr]; exact hN
  match r, hr, hxr, hqr with
  | 0, _, _, hqr => exact Or.inl ⟨q, by rw [hqr]; rfl⟩
  | 1, _, hxr, _ => exact Or.inr (cube_three K u h (by rw [one_of K u h9 1 1 0 hxr rfl]; exact TwoPower.pwone K 3))
  | 2, _, hxr, _ => exact Or.inr (cube_three K u h (by rw [one_of K u h9 2 5 1 hxr rfl]; exact TwoPower.pwone K 3))
  | 4, _, hxr, _ => exact Or.inr (cube_three K u h (by rw [one_of K u h9 4 7 3 hxr rfl]; exact TwoPower.pwone K 3))
  | 5, _, hxr, _ => exact Or.inr (cube_three K u h (by rw [one_of K u h9 5 2 1 hxr rfl]; exact TwoPower.pwone K 3))
  | 7, _, hxr, _ => exact Or.inr (cube_three K u h (by rw [one_of K u h9 7 4 3 hxr rfl]; exact TwoPower.pwone K 3))
  | 8, _, hxr, _ => exact Or.inr (cube_three K u h (by rw [one_of K u h9 8 8 7 hxr rfl]; exact TwoPower.pwone K 3))
  | 3, _, hxr, _ => exact Or.inr (cube_three K u h hxr)
  | 6, _, hxr, _ => exact Or.inr (cube_three K u h (Order.exp_sub K u 6 3 hxr h9))
  | r + 9, hr, _, _ => exact absurd hr (fun h => Nat.lt_irrefl 9 (Nat.lt_of_le_of_lt (Nat.le_add_left 9 r) h))

end Nine

#print axioms Nine.phi9
#print axioms Nine.pw9
#print axioms Nine.pw3
#print axioms Nine.ninth
#print axioms Nine.cube_three
#print axioms Nine.one_of
#print axioms Nine.key9
