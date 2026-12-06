/-
  lang/Inf1mod24 — T43, cycle 208: infinitely many primes p ≡ 1 (mod 24).

  d = 2·B!, a = d², N = Φ₁₂(a) = a(a(a² − 1)) + 1. Every prime factor q of N is ≡ 1 (mod 12) (Inf1mod12.allowed1), and
  (a² + 1)·N = a⁶ + 1 = (d³)⁴ + 1, so y = d³ has y⁴ = −1 ≠ 1, y⁸ = 1 in 𝔽_q: 8 | q − 1 (CycloPow.dvd_of_pow). Hence q ≡ 1 (mod 24),
  and q ∤ d gives q > B. No descent is needed: every prime factor of Φ₂₄(d) = Φ₁₂(d²) is in the class.
    cube, key, ne_one, sq_one, pow8, even_of, dvX, inf_1mod24
  The trivial class mod 24: primes split completely in ℚ(ζ₂₄) ⊇ ℚ(i, √2, √−3).
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.Inf1mod12
import W1.lang.CycloPow
import W1.lang.StrongMult1

namespace Inf1mod24

open FTAChain ZMod InfSplit

theorem cube (M : Nat) : (M + 1 + 1) * ((M + 1) * M + 1) = (M + 1) * (M + 1) * (M + 1) + 1 := by lib_nat

/-- (a² + 1)·Φ₁₂(a) = a⁶ + 1 = (d³)⁴ + 1 for a = d², a² = M + 1. -/
theorem key (d M : Nat) (ha : (d * d) * (d * d) = M + 1) :
    ((d * d) * (d * d) + 1) * ((d * d) * ((d * d) * M) + 1) = (d * d * d) ^ 4 + 1 := by
  have e1 : ((d * d) * (d * d) + 1) * ((d * d) * ((d * d) * M) + 1)
      = ((d * d) * (d * d) + 1) * (((d * d) * (d * d)) * M + 1) := by lib_nat
  have e2 : (d * d * d) ^ 4 + 1 = ((d * d) * (d * d)) * ((d * d) * (d * d)) * ((d * d) * (d * d)) + 1 := by
    show 1 * (d * d * d) * (d * d * d) * (d * d * d) * (d * d * d) + 1 = _
    lib_nat
  rw [e1, e2, ha]
  exact cube M

/-- q | E + 1, q ≠ 2 ⟹ E ≢ 1 (mod q). -/
theorem ne_one (l E : Nat) (hodd : l + 1 + 1 ≠ 2) (h : Dv (l + 1 + 1) (E + 1)) :
    mk (l + 1) E ≠ (ring (l + 1)).one := fun e => by
  have h1 : md (l + 1) E = md (l + 1) 1 := congrArg Subtype.val e
  have h2 : md (l + 1) (E + 1) = md (l + 1) (1 + 1) := md_succ_congr (l + 1) _ _ h1
  rw [dv_md_zero (l + 1) _ h] at h2
  cases StrongMult1.two_prime (l + 1 + 1) (md_zero_dv (l + 1) _ h2.symm) with
  | inl h' => exact Nat.noConfusion (Nat.succ.inj h')
  | inr h' => exact hodd h'

/-- q | E + 1 ⟹ E² ≡ 1 (mod q). -/
theorem sq_one (l E : Nat) (h : Dv (l + 1 + 1) (E + 1)) : mk (l + 1) (E * E) = (ring (l + 1)).one :=
  match h with
  | ⟨k, hk⟩ => Subtype.ext (by
    show md (l + 1) (E * E) = md (l + 1) 1
    have e : E * E + k * (l + 1 + 1) = 1 + (k * E) * (l + 1 + 1) := by
      rw [show (k * E) * (l + 1 + 1) = E * (k * (l + 1 + 1)) by lib_nat, ← hk]; lib_nat
    calc md (l + 1) (E * E) = md (l + 1) (E * E + k * (l + 1 + 1)) := (md_add_mul (l + 1) _ k).symm
      _ = md (l + 1) (1 + (k * E) * (l + 1 + 1)) := congrArg (md (l + 1)) e
      _ = md (l + 1) 1 := md_add_mul (l + 1) 1 (k * E))

theorem pow8 (X : Nat) : X ^ 8 = X ^ 4 * X ^ 4 := by
  show 1 * X * X * X * X * X * X * X * X = (1 * X * X * X * X) * (1 * X * X * X * X)
  lib_nat

theorem even_of (s k : Nat) (h : s * 12 = k * 8) : ∃ c, s = 2 * c :=
  match EveryPrime.nat_even_odd s with
  | Or.inl hc => hc
  | Or.inr ⟨c, hc⟩ => by
    exfalso
    have e : 4 * (2 * (3 * c + 1) + 1) = 4 * (k * 2) := by
      have : (2 * c + 1) * 12 = k * 8 := hc ▸ h
      rw [show 4 * (2 * (3 * c + 1) + 1) = (2 * c + 1) * 12 by lib_nat, this]; lib_nat
    exact odd_not_dv2 (3 * c + 1) k (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 3) e)

theorem dvX (q r Y : Nat) : Dv q ((r * q) * Y) := ⟨r * Y, by lib_nat⟩

/-- **Infinitely many primes p ≡ 1 (mod 24).** -/
theorem inf_1mod24 (B : Nat) : ∃ c, (∀ e, Dv e (c * 24 + 1) → e = 1 ∨ e = c * 24 + 1) ∧ B < c * 24 + 1 := by
  match fac_pos B with
  | ⟨f, hf⟩ =>
  have hd : (2 * (f + 1)) * (2 * (f + 1)) = (4 * f * f + 8 * f + 2) + 1 + 1 := by lib_nat
  have hb : (2 * (f + 1)) * (2 * (f + 1)) = 2 * ((f + 1) * (2 * (f + 1))) := by lib_nat
  generalize hdd : 2 * (f + 1) = d at hd hb
  generalize 4 * f * f + 8 * f + 2 = C at hd
  have ha : (d * d) * (d * d) = ((C + 1) * (C + 1) + 2 * (C + 1)) + 1 := by rw [hd]; lib_nat
  have hM1 : 1 ≤ (C + 1) * (C + 1) + 2 * (C + 1) :=
    Nat.le_trans (Nat.mul_le_mul (Nat.le_add_left 1 C) (Nat.le_add_left 1 C)) (Nat.le_add_right _ _)
  generalize (C + 1) * (C + 1) + 2 * (C + 1) = M at ha hM1
  have hpos : 1 ≤ (d * d) * ((d * d) * M) := by
    rw [hd]
    exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.mul_le_mul (Nat.le_add_left 1 _) hM1)
  match Inf1mod12.two_le ((d * d) * ((d * d) * M) + 1) (Nat.succ_le_succ hpos) with
  | ⟨i, hi⟩ =>
  match lp_exists i with
  | ⟨l, hl, hmin⟩ =>
  have hl' : Dv (l + 1 + 1) ((d * d) * ((d * d) * M) + 1) := by rw [hi]; exact hl
  have hq := lp_prime _ l hl hmin
  match Inf1mod12.allowed1 (d * d) M ((f + 1) * d) l ha hb hq hl' with
  | ⟨s, hs⟩ =>
  have hE : Dv (l + 1 + 1) ((d * d * d) ^ 4 + 1) := by rw [← key d M ha]; exact dv_mul_left _ _ _ hl'
  have hodd : l + 1 + 1 ≠ 2 := fun e => odd_not_dv2 (s * 6) 1 (by rw [show 2 * (s * 6) + 1 = s * 12 + 1 by lib_nat, ← hs, e])
  have hxfull : Frobenius.pw (ring (l + 1)) (mk (l + 1) (d * d * d)) ((0 + 1 + 1) ^ (2 + 1)) = (ring (l + 1)).one := by
    show Frobenius.pw (ring (l + 1)) (mk (l + 1) (d * d * d)) 8 = _
    rw [PrimeOneModQ.mk_pow, pow8]; exact sq_one l _ hE
  have hX1 : Frobenius.pw (ring (l + 1)) (mk (l + 1) (d * d * d)) ((0 + 1 + 1) ^ 2) ≠ (ring (l + 1)).one := by
    show Frobenius.pw (ring (l + 1)) (mk (l + 1) (d * d * d)) 4 ≠ _
    rw [PrimeOneModQ.mk_pow]; exact ne_one l _ hodd hE
  match CycloPow.dvd_of_pow l hq 0 2 StrongMult1.two_prime _ hxfull hX1 with
  | ⟨k, hk⟩ =>
  match even_of s k ((Nat.succ.inj hs).symm.trans hk) with
  | ⟨c, hc⟩ =>
  have hq24 : l + 1 + 1 = c * 24 + 1 := by rw [hs, hc]; lib_nat
  refine ⟨c, by rw [← hq24]; exact hq, ?_⟩
  rw [← hq24]
  cases Nat.lt_or_ge B (l + 1 + 1) with
  | inl h => exact h
  | inr h =>
    exfalso
    match dv_fac B (l + 1 + 1) (Nat.le_add_left 1 _) h with
    | ⟨w, hw⟩ =>
      have hdq : d = (2 * w) * (l + 1 + 1) := by rw [← hdd, ← hf, hw]; lib_nat
      have h1 : Dv (l + 1 + 1) ((d * d) * ((d * d) * M)) := by
        rw [show (d * d) * ((d * d) * M) = d * (d * ((d * d) * M)) by lib_nat, hdq]
        exact dvX _ _ _
      exact dv_one_absurd l (dv_sub (l + 1) _ 1 h1 hl')

end Inf1mod24

#print axioms Inf1mod24.cube
#print axioms Inf1mod24.key
#print axioms Inf1mod24.ne_one
#print axioms Inf1mod24.sq_one
#print axioms Inf1mod24.pow8
#print axioms Inf1mod24.even_of
#print axioms Inf1mod24.dvX
#print axioms Inf1mod24.inf_1mod24
