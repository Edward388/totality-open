/-
  lang/OrdMul — T43, cycle 32: orders in a commutative ring; coprime orders multiply; exact order ℓ^e in 𝔽_p.

    Ord x m           x^m = 1 and every r with x^r = 1 is a multiple of m (core ∣)
    ord_of_min        the least positive exponent (Order.ord_exists) is the order
    ord_mul_coprime   Ord a m, Ord b n, m n coprime ⇒ Ord (a b) (m n)      (LibGcd.gauss, coprime_mul_dvd)
    ord_prime_pow     ℓ^e | p − 1 ⇒ some y ∈ 𝔽_p has Ord y ℓ^e            (CycloPow.split_pow + the order argument)
  Next: splitting p − 1 into prime powers gives an element of order p − 1 (𝔽_p^× cyclic) and Artin reciprocity for
  ℚ(ζ_N), N arbitrary.

  Lean 4 core only, proofs by hand (lib/Gcd from lib_shared), no axioms.
-/
import W1.lang.CycloPow
import W1.lib.Gcd

namespace OrdMul

open FTAChain ZMod TwoPower Order PrimeOneModQ PrimePowerOne

variable {R : Type} (K : DetChain.CRing R)

def Ord (x : R) (m : Nat) : Prop := Frobenius.pw K x m = K.one ∧ ∀ r, Frobenius.pw K x r = K.one → m ∣ r

theorem dv_to_dvd {d f : Nat} (h : Dv d f) : d ∣ f :=
  match h with
  | ⟨q, e⟩ => ⟨q, by rw [e, nmul_comm]⟩

theorem ord_of_min (x : R) (d : Nat) (hd : Frobenius.pw K x (d + 1) = K.one)
    (hmin : ∀ r, 0 < r → r < d + 1 → Frobenius.pw K x r ≠ K.one) : Ord K x (d + 1) :=
  ⟨hd, fun r hr => dv_to_dvd (ord_dvd K x d hd hmin r hr)⟩

theorem pw_one_of_dvd (x : R) (m r : Nat) (hm : Frobenius.pw K x m = K.one) (h : m ∣ r) :
    Frobenius.pw K x r = K.one := by
  match h with
  | ⟨c, e⟩ => rw [e, ← pwpow, hm, pwone]

/-- **Coprime orders multiply.** -/
theorem ord_mul_coprime (a b : R) (m n : Nat) (ha : Ord K a m) (hb : Ord K b n)
    (hc : ∀ d, d ∣ m → d ∣ n → d = 1) : Ord K (K.mul a b) (m * n) := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [Frobenius.pw_mul, pw_one_of_dvd K a m (m * n) ha.1 ⟨n, rfl⟩,
      pw_one_of_dvd K b n (m * n) hb.1 ⟨m, nmul_comm m n⟩, K.one_mul]
  · -- (ab)^(r n) = 1 ⇒ a^(r n) = 1 ⇒ m | r n ⇒ m | r
    have hrn : Frobenius.pw K (K.mul a b) (r * n) = K.one := by
      rw [← pwpow, hr, pwone]
    rw [Frobenius.pw_mul, pw_one_of_dvd K b n (r * n) hb.1 ⟨r, nmul_comm r n⟩, K.mul_comm, K.one_mul] at hrn
    have hm : m ∣ r := LibGcd.gauss hc (ha.2 _ hrn)
    have hrm : Frobenius.pw K (K.mul a b) (r * m) = K.one := by
      rw [← pwpow, hr, pwone]
    rw [Frobenius.pw_mul, pw_one_of_dvd K a m (r * m) ha.1 ⟨r, nmul_comm r m⟩, K.one_mul] at hrm
    have hn : n ∣ r := LibGcd.gauss (fun d d1 d2 => hc d d2 d1) (hb.2 _ hrm)
    exact LibGcd.coprime_mul_dvd hc hm hn

variable (J : Nat)

/-- **An element of exact order ℓ^(s+1) in 𝔽_p** when ℓ^(s+1) | p − 1. -/
theorem ord_prime_pow (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (t s : Nat)
    (hq : ∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) (hd : Dv ((t + 1 + 1) ^ (s + 1)) (J + 1)) :
    ∃ y : Zp (J + 1), Ord (ring (J + 1)) y ((t + 1 + 1) ^ (s + 1)) := by
  match CycloPow.split_pow J hpr t s hd with
  | ⟨x, hxfull, hX1⟩ =>
    obtain ⟨n, hn⟩ := pow_succ_form (t + 1) (s + 1)
    rw [hn] at hxfull
    obtain ⟨d, hd1, hdmin⟩ := ord_exists (ring (J + 1)) x n hxfull
    obtain ⟨c, hc⟩ := ord_dvd (ring (J + 1)) x d hd1 hdmin (n + 1) hxfull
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
          exact pw_qe (ring (J + 1)) x (d + 1) 0 hd1 m'
    exact ⟨x, hdq ▸ ord_of_min (ring (J + 1)) x d hd1 hdmin⟩

end OrdMul

#print axioms OrdMul.dv_to_dvd
#print axioms OrdMul.ord_of_min
#print axioms OrdMul.pw_one_of_dvd
#print axioms OrdMul.ord_mul_coprime
#print axioms OrdMul.ord_prime_pow
