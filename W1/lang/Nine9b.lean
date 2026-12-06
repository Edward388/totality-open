/-
  lang/Nine9b — T43, cycle 398: Dirichlet for p ≡ 8 (mod 9), part 2: a root of f(X) = X³ − 3X + 1 in 𝔽_q (q = 2m + 3) forces
  9 | q − 1, 9 | q + 1 or 3 = 0 in 𝔽_q.
    root_D0    D = r² − 4 = 0: r = ±2, f(2) = 3, f(−2) = −1
    root_sq    D a nonzero square: z = (r + s)/2 ∈ 𝔽_q, Φ₉(z) = 0, Fermat
    root_nsq   D a non-square: z = (r + √D)/2 ∈ 𝔽_q[√D], Φ₉(z) = 0, z^(q+1) = N(z) = 1
    root9      the three cases together
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.Nine9
import W1.lang.EulerHard
import W1.lang.Euler
import W1.lang.G4Map
import W1.lang.Fq2

namespace Nine

open FTAChain ZMod YMChain ConicSum G4Gen G4Map

variable (m : Nat)

def fr (x : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) (x)))) ((ring (2 * m + 1 + 1)).one)
def three : Zp (2 * m + 1 + 1) := (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))

theorem root_D0 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) (hf : fr m x = (ring (2 * m + 1 + 1)).zero) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))) = (ring (2 * m + 1 + 1)).zero) : three m = (ring (2 * m + 1 + 1)).zero := by
  unfold fr at hf
  have h := mul_eq_zero m hpr ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) (by rw [← hD]; lib_ring)
  rcases h with e | e
  · have hx : x = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one) := by
      calc x = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) := by lib_ring
        _ = _ := by rw [e]; lib_ring
    rw [hx] at hf
    unfold three
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).one) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := hf
  · have hx : x = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) := by
      calc x = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) := by lib_ring
        _ = _ := by rw [e]; lib_ring
    rw [hx] at hf
    exact absurd (show (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).zero by
      calc (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))) ((ring (2 * m + 1 + 1)).one)) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).zero := by rw [hf]; lib_ring) (one_ne m)

theorem root_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h2 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) (x : Zp (2 * m + 1 + 1)) (hf : fr m x = (ring (2 * m + 1 + 1)).zero)
    (s : Zp (2 * m + 1 + 1)) (hs : (ring (2 * m + 1 + 1)).mul s s = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))))) : Dv 9 (2 * m + 1 + 1) ∨ three m = (ring (2 * m + 1 + 1)).zero := by
  have ei : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ h2
  generalize iv m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) = i at ei
  obtain ⟨u, hu⟩ : ∃ u : Zp (2 * m + 1 + 1), u = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x s) i := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Zp (2 * m + 1 + 1), v = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg s)) i := ⟨_, rfl⟩
  have huv : (ring (2 * m + 1 + 1)).mul u v = (ring (2 * m + 1 + 1)).one := by
    rw [hu, hv]
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i i) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul s s)))) (ring (2 * m + 1 + 1)).zero := by lib_ring
      _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) := by rw [hs]; lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [ei]; lib_ring
  have hsum : (ring (2 * m + 1 + 1)).add u v = x := by
    rw [hu, hv]
    calc _ = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) := by lib_ring
      _ = x := by rw [ei]; lib_ring
  have hp := phi9 (ring (2 * m + 1 + 1)) u v huv
  rw [hsum] at hp
  unfold fr at hf
  rw [hf] at hp
  have hu0 : u ≠ (ring (2 * m + 1 + 1)).zero := fun e => one_ne m (by rw [← huv, e]; lib_ring)
  have hferm : Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1) = (ring (2 * m + 1 + 1)).one := by
    have hF := ZMod.fermat (2 * m + 1) hpr u
    have hz : (ring (2 * m + 1 + 1)).mul u ((ring (2 * m + 1 + 1)).add (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by
      calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) u) ((ring (2 * m + 1 + 1)).neg u) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).zero := by rw [show (ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) u = u from hF]; lib_ring
    rcases mul_eq_zero m hpr _ _ hz with e | e
    · exact absurd e hu0
    · calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [e]; lib_ring
  exact key9 (ring (2 * m + 1 + 1)) u (by rw [← hp]; lib_ring) _ hferm

theorem root_nsq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h2 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) (x : Zp (2 * m + 1 + 1)) (hf : fr m x = (ring (2 * m + 1 + 1)).zero)
    (hn : Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))))) (m + 1) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) : Dv 9 (2 * m + 1 + 1 + 1 + 1) ∨ three m = (ring (2 * m + 1 + 1)).zero := by
  have ei : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ h2
  generalize iv m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) = i at ei
  have hzw : (Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).mul ((ring (2 * m + 1 + 1)).mul x i, i) ((ring (2 * m + 1 + 1)).mul x i, (ring (2 * m + 1 + 1)).neg i) = (Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).one := by
    apply Prod.ext
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).mul x i)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).neg i))) = (ring (2 * m + 1 + 1)).one
      calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [ei]; lib_ring
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).neg i)) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul x i)) = (ring (2 * m + 1 + 1)).zero
      lib_ring
  have hsum : (Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).add ((ring (2 * m + 1 + 1)).mul x i, i) ((ring (2 * m + 1 + 1)).mul x i, (ring (2 * m + 1 + 1)).neg i) = (x, (ring (2 * m + 1 + 1)).zero) := by
    apply Prod.ext
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).mul x i) = x
      calc _ = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) := by lib_ring
        _ = x := by rw [ei]; lib_ring
    · show (ring (2 * m + 1 + 1)).add i ((ring (2 * m + 1 + 1)).neg i) = (ring (2 * m + 1 + 1)).zero
      lib_ring
  have hp := phi9 (Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))) _ _ hzw
  rw [hsum] at hp
  have hfe : (Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).add ((Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).add ((Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).mul ((x, (ring (2 * m + 1 + 1)).zero)) ((Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).mul ((x, (ring (2 * m + 1 + 1)).zero)) ((x, (ring (2 * m + 1 + 1)).zero)))) ((Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).neg ((Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).mul ((Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).add ((Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).one) ((Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).add ((Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).one) ((Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).one))) ((x, (ring (2 * m + 1 + 1)).zero))))) ((Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).one) = (Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).zero := by
    apply Prod.ext
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).zero))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).zero) (x)))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) (x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).zero))) ((ring (2 * m + 1 + 1)).zero)))))) ((ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero
      unfold fr at hf
      calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) (x)))) ((ring (2 * m + 1 + 1)).one) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).zero := hf
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).zero) (x)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).zero)))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).zero))) (x))))) ((ring (2 * m + 1 + 1)).zero) = (ring (2 * m + 1 + 1)).zero
      lib_ring
  rw [hfe, DetChain.mul_zero] at hp
  have hq := Fq2.pw_p1 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))))) (m + 1) hpr rfl hn ((ring (2 * m + 1 + 1)).mul x i, i)
  have hN : Frobenius.pw (Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))) ((ring (2 * m + 1 + 1)).mul x i, i) (2 * m + 1 + 1 + 1 + 1) = (Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))).one := by
    rw [hq]
    apply Prod.ext
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).mul x i)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul i i))) = (ring (2 * m + 1 + 1)).one
      calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one))) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [ei]; lib_ring
    · rfl
  rcases key9 (Fq2.G2 (2 * m + 1) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))))) _ hp.symm _ hN with h | h
  · exact Or.inl h
  · exact Or.inr (congrArg Prod.fst h)

/-- **A root of f in 𝔽_q**: 9 | q − 1, 9 | q + 1, or 3 = 0 in 𝔽_q. -/
theorem root9 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h2 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) (x : Zp (2 * m + 1 + 1)) (hf : fr m x = (ring (2 * m + 1 + 1)).zero) :
    Dv 9 (2 * m + 1 + 1) ∨ Dv 9 (2 * m + 1 + 1 + 1 + 1) ∨ three m = (ring (2 * m + 1 + 1)).zero := by
  by_cases hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)))) = (ring (2 * m + 1 + 1)).zero
  · exact Or.inr (Or.inr (root_D0 m hpr x hf hD))
  · rcases Euler.euler_pm m hpr _ hD with h | h
    · obtain ⟨s, hs⟩ := EulerHard.euler_hard m hpr _ h
      rcases root_sq m hpr h2 x hf s hs with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
    · rcases root_nsq m hpr h2 x hf h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')

end Nine

#print axioms Nine.root_D0
#print axioms Nine.root_sq
#print axioms Nine.root_nsq
#print axioms Nine.root9
