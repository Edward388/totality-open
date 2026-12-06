/-
  lang/ChebM1 — T43, cycle 407: f_d takes the value −1 in 𝔽_ℓ (ℓ = 2d + 1 prime).

    exists_m1    ℓ = 2m + 3 prime: ∃ x ∈ 𝔽_ℓ, f_{m+1}(x) = −1.
  Proof: c a non-residue (c^(m+1) = −1, PowerSum.exists_nonroot + Euler), x = c + c⁻¹. Cheb.phi_fd: c^(m+1) f(x) = 1 + c + … + c^(ℓ−1),
  and (c − 1)(1 + … + c^(ℓ−1)) = c^ℓ − 1 = c − 1 (Fermat), c ≠ 1, so the sum is 1 and f(x) = −1. (No Frobenius additivity.)
  This is the residue class needed for p ≡ −1 (mod ℓ) when ℓ ≡ 1 (mod 8), where f(0) = +1.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.ChebKey
import W1.lang.Euler
import W1.lang.PowerSum
import W1.lang.G4Map

namespace Cheb

open FTAChain ZMod YMChain ConicSum G4Gen G4Map

variable (m : Nat)

theorem exists_m1 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : ∃ x : Zp (2 * m + 1 + 1), fd (ring (2 * m + 1 + 1)) x (m + 1) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one := by
  obtain ⟨c, hc0, hc1⟩ := PowerSum.exists_nonroot (2 * m + 1) hpr m (by rw [Nat.two_mul]; exact Nat.succ_le_succ (Nat.le_add_left m m))
  have hcm : Frobenius.pw (ring (2 * m + 1 + 1)) c (m + 1) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one := by
    rcases Euler.euler_pm m hpr c hc0 with h | h
    · exact absurd h hc1
    · exact h
  have ei : (ring (2 * m + 1 + 1)).mul (iv m c) c = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ hc0
  have hp := phi_fd (ring (2 * m + 1 + 1)) c (iv m c) (by rw [(ring (2 * m + 1 + 1)).mul_comm]; exact ei) (m + 1)
  have hg := geo_mul (ring (2 * m + 1 + 1)) c (2 * (m + 1) + 1)
  have hF : Frobenius.pw (ring (2 * m + 1 + 1)) c (2 * (m + 1) + 1) = c := by
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by lib_nat]
    exact ZMod.fermat (2 * m + 1) hpr c
  rw [hF] at hg
  have hc1' : (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
    have : c = (ring (2 * m + 1 + 1)).one := by
      calc c = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [e]; lib_ring
    rw [this, TwoPower.pwone] at hc1
    exact hc1 rfl
  have hz : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (geo (ring (2 * m + 1 + 1)) c (2 * (m + 1) + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (geo (ring (2 * m + 1 + 1)) c (2 * (m + 1) + 1))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [hg]; lib_ring
  have hg1 : geo (ring (2 * m + 1 + 1)) c (2 * (m + 1) + 1) = (ring (2 * m + 1 + 1)).one := by
    rcases mul_eq_zero m hpr _ _ hz with e | e
    · exact absurd e hc1'
    · calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (geo (ring (2 * m + 1 + 1)) c (2 * (m + 1) + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [e]; lib_ring
  rw [hg1, hcm] at hp
  refine ⟨(ring (2 * m + 1 + 1)).add c (iv m c), ?_⟩
  calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (fd (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).add c (iv m c)) (m + 1))) := by lib_ring
    _ = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one := by rw [hp]

end Cheb

#print axioms Cheb.exists_m1
