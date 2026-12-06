/-
  lang/CycloPow — T43, cycle 30 (GL1 for ℚ(ζ_{ℓ^e})): p splits completely in ℚ(ζ_{ℓ^e}) ⇔ p ≡ 1 (mod ℓ^e).

  p = J + 2, ℓ = t + 2 primes, e = s + 1. A primitive ℓ^e-th root of unity in 𝔽_p is y with y^(ℓ^(s+1)) = 1 and
  y^(ℓ^s) ≠ 1. Then
    split_pow     ℓ^(s+1) | p − 1 ⇒ such y exists   (y = g^f with p − 1 = f ℓ^(s+1), g a non-root of x^((p−1)/ℓ) − 1)
    dvd_of_pow    such y ⇒ ℓ^(s+1) | p − 1         (its order is ℓ^(s+1): PrimePowerOne.proper_div, Order, Fermat)
    cyclo_pow     the equivalence
  With CycloSplit (e = 1) this is Artin reciprocity for every prime-power cyclotomic field; the ℓ-parts multiply to
  ℚ(ζ_N) once orders of commuting elements with coprime orders multiply (next), which also gives 𝔽_p^× cyclic.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.CycloSplit
import W1.lang.PrimePowerOne

namespace CycloPow

open FTAChain ZMod TwoPower Order PrimeOneModQ PrimePowerOne

variable (J : Nat)

theorem split_pow (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (t s : Nat)
    (hd : Dv ((t + 1 + 1) ^ (s + 1)) (J + 1)) :
    ∃ y : Zp (J + 1), Frobenius.pw (ring (J + 1)) y ((t + 1 + 1) ^ (s + 1)) = (ring (J + 1)).one ∧
      Frobenius.pw (ring (J + 1)) y ((t + 1 + 1) ^ s) ≠ (ring (J + 1)).one := by
  match hd, pow_succ_form (t + 1) s with
  | ⟨0, h⟩, _ => exact absurd (h.trans (Nat.zero_mul _)) (fun e => Nat.noConfusion e)
  | ⟨f' + 1, h⟩, ⟨n, hn⟩ =>
    -- F = (f'+1) ℓ^s, J + 1 = F ℓ
    have hF : J + 1 = ((f' + 1) * (t + 1 + 1) ^ s) * (t + 1 + 1) := by
      rw [h, pow_succ', nmul_assoc]
    have hF1 : (f' + 1) * (t + 1 + 1) ^ s = ((f' + 1) * n + f') + 1 := by
      rw [hn]; rfl
    have hFJ := CycloSplit.f_le J ((f' + 1) * (t + 1 + 1) ^ s) t hF (by rw [hF1]; exact Nat.succ_le_succ (Nat.zero_le _))
    rw [hF1] at hFJ
    match PowerSum.exists_nonroot J hpr ((f' + 1) * n + f') hFJ with
    | ⟨g, hg0, hg⟩ =>
      refine ⟨Frobenius.pw (ring (J + 1)) g (f' + 1), ?_, ?_⟩
      · rw [pwpow, ← h]
        exact unit_pow J hpr g hg0
      · rw [pwpow, hF1]
        exact hg

theorem dvd_of_pow (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (t s : Nat)
    (hq : ∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) (x : Zp (J + 1))
    (hxfull : Frobenius.pw (ring (J + 1)) x ((t + 1 + 1) ^ (s + 1)) = (ring (J + 1)).one)
    (hX1 : Frobenius.pw (ring (J + 1)) x ((t + 1 + 1) ^ s) ≠ (ring (J + 1)).one) : Dv ((t + 1 + 1) ^ (s + 1)) (J + 1) := by
  obtain ⟨n, hn⟩ := pow_succ_form (t + 1) (s + 1)
  rw [hn] at hxfull
  obtain ⟨d, hd, hdmin⟩ := ord_exists (ring (J + 1)) x n hxfull
  obtain ⟨c, hc⟩ := ord_dvd (ring (J + 1)) x d hd hdmin (n + 1) hxfull
  have hdq : d + 1 = (t + 1 + 1) ^ (s + 1) := by
    cases c with
    | zero => rw [nzero_mul] at hc; exact absurd hc (Nat.noConfusion)
    | succ c =>
      cases c with
      | zero => rw [hn, hc, nmul_comm, nmul_one]
      | succ c =>
        exfalso
        apply hX1
        have hpd := proper_div t s (d + 1) c hq (by rw [hn, hc, nmul_comm])
        obtain ⟨m', hm'⟩ := hpd
        rw [hm']
        exact pw_qe (ring (J + 1)) x (d + 1) 0 hd m'
  have hx0 : x ≠ (ring (J + 1)).zero := fun e => by
    rw [e] at hd
    exact PowerSum.one_ne_zero' J (hd.symm.trans (HasseCM.pw_zero_succ (ring (J + 1)) d))
  have := ord_dvd (ring (J + 1)) x d hd hdmin (J + 1) (unit_pow J hpr x hx0)
  rw [hdq] at this
  exact this

/-- **Splitting in ℚ(ζ_{ℓ^e}) depends only on p mod ℓ^e.** -/
theorem cyclo_pow (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (t s : Nat)
    (hq : ∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) :
    (∃ y : Zp (J + 1), Frobenius.pw (ring (J + 1)) y ((t + 1 + 1) ^ (s + 1)) = (ring (J + 1)).one ∧
      Frobenius.pw (ring (J + 1)) y ((t + 1 + 1) ^ s) ≠ (ring (J + 1)).one) ↔ Dv ((t + 1 + 1) ^ (s + 1)) (J + 1) :=
  ⟨fun ⟨y, h1, h2⟩ => dvd_of_pow J hpr t s hq y h1 h2, split_pow J hpr t s⟩

end CycloPow

#print axioms CycloPow.split_pow
#print axioms CycloPow.dvd_of_pow
#print axioms CycloPow.cyclo_pow
