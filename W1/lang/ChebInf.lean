/-
  lang/ChebInf — T43, cycle 406: **for every prime ℓ ≢ 1 (mod 8) there are infinitely many primes p ≡ −1 (mod ℓ).**

  ℓ = 2d + 3 (f = f_{d+1}, the minimal polynomial of 2cos(2π/ℓ)). n = ℓ·(B + 2)!, t = n − 2,
    d + 1 ≡ 2, 3 (mod 4): N₀ = f(n) = N⁺ (f(0) = −1, root n);
    d + 1 ≡ 1 (mod 4):    N₀ = −f(−n) = N⁻ (f(0) = 1, root −n).
  Then n | N₀ + 1 (ChebCong), so N₀ is odd, N₀ ≡ −1 (mod ℓ) and prime to every q ≤ B + 2; every prime factor q of N₀ has a root of f
  mod q, hence (ChebRoot.root) q ≡ ±1 (mod ℓ) or q = ℓ (impossible); a product of primes ≡ 1 is ≡ 1, so some factor is ≡ −1.
    geo_one_emb, modC, cofactorC, allowedC, hasC, infC     the descent for an abstract N₀
    inf_m1                                                  the theorem
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.ChebRoot
import W1.lang.ChebCong
import W1.lang.Fp2Sqrt
import W1.lang.Nine9c

namespace Cheb

open FTAChain ZMod InfSplit

theorem geo_one_emb {R : Type} (K : DetChain.CRing R) : ∀ k, geo K K.one k = emb K k
  | 0 => rfl
  | k + 1 => by
    show K.add (geo K K.one k) (Frobenius.pw K K.one k) = K.add (emb K k) K.one
    rw [geo_one_emb K k, TwoPower.pwone]

theorem modC (L' n : Nat) : ∃ a r, n = a * (L' + 1) + r ∧ r < L' + 1 :=
  match div_exists L' n with
  | ⟨a, r, k, hn, hr⟩ => ⟨a, r, hn, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [← hr]; exact Nat.succ_le_succ (Nat.le_add_right r k))⟩

theorem cofactorC (L' b N' a : Nat) (h : (b * (L' + 1) + 1) * N' = a * (L' + 1) + L') : ∃ c, N' = c * (L' + 1) + L' :=
  match modC L' N' with
  | ⟨c, r, hc, hr⟩ => by
    have e : (b * (L' + 1) + 1) * N' = (b * (L' + 1) * c + b * r + c) * (L' + 1) + r := by rw [hc]; lib_nat
    rw [e] at h
    exact ⟨c, by rw [hc, Nine.uniq_rem (L' + 1) _ _ r L' hr (Nat.lt_succ_self L') h]⟩

/-- prime factors of N₀ (given a root of f_{d+1} mod each odd prime factor): ≡ 1, ≡ −1 (mod ℓ), or ℓ. -/
theorem allowedC (d N0 l : Nat) (hl : ∀ e, Dv e (2 * d + 1 + 1 + 1) → e = 1 ∨ e = 2 * d + 1 + 1 + 1)
    (hodd : ∀ r, N0 ≠ r * 2)
    (hrt : ∀ m, (∀ e, Dv e (2 * m + 1 + 1 + 1) → e = 1 ∨ e = 2 * m + 1 + 1 + 1) → Dv (2 * m + 1 + 1 + 1) N0 →
      ∃ x : Zp (2 * m + 1 + 1), fd (ring (2 * m + 1 + 1)) x (d + 1) = (ring (2 * m + 1 + 1)).zero)
    (hq : ∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) (hdv : Dv (l + 1 + 1) N0) :
    (∃ a, l + 1 + 1 = a * (2 * d + 1 + 1 + 1) + 1) ∨ (∃ a, l + 1 + 1 = a * (2 * d + 1 + 1 + 1) + (2 * d + 1 + 1)) ∨
      l + 1 + 1 = 2 * d + 1 + 1 + 1 := by
  rcases EveryPrime.nat_even_odd l with ⟨j, hj⟩ | ⟨m, hm⟩
  · exfalso
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨j + 1, by rw [hj]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hdv
    obtain ⟨r, hr⟩ := hdv
    exact hodd r hr
  · subst hm
    obtain ⟨x, hx⟩ := hrt m hq hdv
    rcases root m hq (2 * d + 1) (d + 1) hl (by lib_nat) (Fp2Sqrt.two_ne m) x hx with ⟨a, ha⟩ | ⟨a, ha⟩ | h3
    · exact Or.inl ⟨a, by rw [← ha]⟩
    · match a, ha with
      | 0, ha => exact absurd (ha.trans (Nat.zero_mul _)) (fun h' => Nat.noConfusion h')
      | a + 1, ha => exact Or.inr (Or.inl ⟨a, Nat.succ.inj (by
          show 2 * m + 1 + 1 + 1 + 1 = a * (2 * d + 1 + 1 + 1) + (2 * d + 1 + 1) + 1
          rw [ha, Nat.succ_mul]; rfl)⟩)
    · rw [geo_one_emb] at h3
      have hd := dv_of_emb (2 * m + 1 + 1) _ h3
      cases hl _ hd with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact Or.inr (Or.inr e)

/-- **A prime factor ≡ −1 (mod ℓ).** -/
theorem hasC (d N0 : Nat) (hl : ∀ e, Dv e (2 * d + 1 + 1 + 1) → e = 1 ∨ e = 2 * d + 1 + 1 + 1)
    (hodd : ∀ r, N0 ≠ r * 2)
    (hrt : ∀ m, (∀ e, Dv e (2 * m + 1 + 1 + 1) → e = 1 ∨ e = 2 * m + 1 + 1 + 1) → Dv (2 * m + 1 + 1 + 1) N0 →
      ∃ x : Zp (2 * m + 1 + 1), fd (ring (2 * m + 1 + 1)) x (d + 1) = (ring (2 * m + 1 + 1)).zero)
    (hc0 : ∃ c, N0 = c * (2 * d + 1 + 1 + 1) + (2 * d + 1 + 1)) :
    ∀ G N, N ≤ G → Dv N N0 → (∃ a, N = a * (2 * d + 1 + 1 + 1) + (2 * d + 1 + 1)) →
    ∃ q, (∀ e, Dv e q → e = 1 ∨ e = q) ∧ (∃ b, q = b * (2 * d + 1 + 1 + 1) + (2 * d + 1 + 1)) ∧ Dv q N
  | 0, N, hN', _, ⟨a, ha⟩ => absurd (ha ▸ hN') (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hNG, hN0, ⟨a, ha⟩ => by
    match lp_exists (a * (2 * d + 1 + 1 + 1) + 2 * d) with
    | ⟨l, hl', hmin⟩ =>
    have hq := lp_prime _ l hl' hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl'
    have hlN0 := dv_trans _ _ _ hlN hN0
    rcases allowedC d N0 l hl hodd hrt hq hlN0 with ⟨b, hb⟩ | ⟨b, hb⟩ | hL
    · match hlN with
      | ⟨N', hN'⟩ =>
      match cofactorC (2 * d + 1 + 1) b N' a (by rw [← hb, ← ha, hN']; lib_nat) with
      | ⟨c, hc⟩ =>
      have hlt : N' ≤ G := by
        have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
        have h1' : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
        exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e]; exact hNG))
      have hN'0 : Dv N' N0 := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
      match hasC d N0 hl hodd hrt hc0 G N' hlt hN'0 ⟨c, hc⟩ with
      | ⟨q, hq', hqL, hqN⟩ => exact ⟨q, hq', hqL, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩
    · exact ⟨l + 1 + 1, hq, ⟨b, hb⟩, hlN⟩
    · exfalso
      obtain ⟨c, hc⟩ := hc0
      obtain ⟨r, hr⟩ := hlN0
      rw [hL] at hr
      exact absurd (Nine.uniq_rem (2 * d + 1 + 1 + 1) c r (2 * d + 1 + 1) 0 (Nat.lt_succ_self _) (Nat.zero_lt_succ _)
        (by rw [← hc, hr]; rfl)) (fun h' => Nat.noConfusion h')

/-- The Euclid step for an abstract N₀ with n | N₀ + 1. -/
theorem infC (d : Nat) (hl : ∀ e, Dv e (2 * d + 1 + 1 + 1) → e = 1 ∨ e = 2 * d + 1 + 1 + 1) (B N0 n : Nat)
    (hn2 : Dv 2 n) (hnB : ∀ q, 1 ≤ q → q ≤ B → Dv q n) (hln : Dv (2 * d + 1 + 1 + 1) n) (hcong : Dv n (N0 + 1))
    (hrt : ∀ m, (∀ e, Dv e (2 * m + 1 + 1 + 1) → e = 1 ∨ e = 2 * m + 1 + 1 + 1) → Dv (2 * m + 1 + 1 + 1) N0 →
      ∃ x : Zp (2 * m + 1 + 1), fd (ring (2 * m + 1 + 1)) x (d + 1) = (ring (2 * m + 1 + 1)).zero) :
    ∃ b, (∀ e, Dv e (b * (2 * d + 1 + 1 + 1) + (2 * d + 1 + 1)) → e = 1 ∨ e = b * (2 * d + 1 + 1 + 1) + (2 * d + 1 + 1)) ∧
      B < b * (2 * d + 1 + 1 + 1) + (2 * d + 1 + 1) := by
  have hodd : ∀ r, N0 ≠ r * 2 := fun r hr =>
    dv_one_absurd 0 (dv_sub 1 N0 1 ⟨r, hr⟩ (dv_trans _ _ _ hn2 hcong))
  obtain ⟨c, hc⟩ := dv_trans _ _ _ hln hcong
  have hc0 : ∃ c, N0 = c * (2 * d + 1 + 1 + 1) + (2 * d + 1 + 1) := by
    match c, hc with
    | 0, hc => exact absurd (hc.trans (Nat.zero_mul _)) (fun h' => Nat.noConfusion h')
    | c + 1, hc => exact ⟨c, Nat.succ.inj (by show N0 + 1 = c * (2 * d + 1 + 1 + 1) + (2 * d + 1 + 1) + 1; rw [hc, Nat.succ_mul]; rfl)⟩
  obtain ⟨q, hq, ⟨b, hb⟩, hqN⟩ := hasC d N0 hl hodd hrt hc0 N0 N0 (Nat.le_refl _) (dv_refl _) hc0
  refine ⟨b, by rw [← hb]; exact hq, ?_⟩
  rw [← hb]
  cases Nat.lt_or_ge B q with
  | inl h => exact h
  | inr h =>
    exfalso
    have hqn := hnB q (by rw [hb]; exact Nat.le_add_left 1 _) h
    have hq1 : q = (b * (2 * d + 1 + 1 + 1) + (2 * d + 1)) + 1 := hb
    have h1 := dv_trans _ _ _ hqn hcong
    rw [hq1] at hqN h1
    exact dv_one_absurd (b * (2 * d + 1 + 1 + 1) + 2 * d) (dv_sub _ N0 1 hqN h1)

theorem emb_dv (m N : Nat) (h : Dv (m + 1) N) : emb (ring m) N = (ring m).zero := by
  rw [emb_mk]
  exact Subtype.ext (by show md m N = md m 0; rw [dv_md_zero m N h]; rfl)

/-- **Dirichlet for p ≡ −1 (mod ℓ), every prime ℓ = 2d + 3 ≢ 1 (mod 8).** -/
theorem inf_m1 (d : Nat) (hl : ∀ e, Dv e (2 * d + 1 + 1 + 1) → e = 1 ∨ e = 2 * d + 1 + 1 + 1)
    (hd : ∃ i, d + 1 = 4 * i + 1 ∨ d + 1 = 4 * i + 2 ∨ d + 1 = 4 * i + 3) (B : Nat) :
    ∃ b, (∀ e, Dv e (b * (2 * d + 1 + 1 + 1) + (2 * d + 1 + 1)) → e = 1 ∨ e = b * (2 * d + 1 + 1 + 1) + (2 * d + 1 + 1)) ∧
      B < b * (2 * d + 1 + 1 + 1) + (2 * d + 1 + 1) := by
  obtain ⟨f, hf⟩ := fac_pos (B + 2)
  -- n = ℓ·(B+2)! = t + 2
  have ht : (2 * d + 1 + 1 + 1) * (f + 1) = (f * (2 * d + 1 + 1 + 1) + (2 * d + 1)) + 2 := by lib_nat
  generalize f * (2 * d + 1 + 1 + 1) + (2 * d + 1) = t at ht
  have hn2 : Dv 2 (t + 2) := by
    obtain ⟨r, hr⟩ := dv_fac (B + 2) 2 (Nat.le_add_left 1 1) (Nat.le_add_left 2 B)
    exact ⟨(2 * d + 1 + 1 + 1) * r, by rw [← ht, ← hf, hr]; lib_nat⟩
  have hnB : ∀ q, 1 ≤ q → q ≤ B → Dv q (t + 2) := fun q h1 h2 => by
    obtain ⟨r, hr⟩ := dv_fac (B + 2) q h1 (Nat.le_trans h2 (Nat.le_add_right B 2))
    exact ⟨(2 * d + 1 + 1 + 1) * r, by rw [← ht, ← hf, hr]; lib_nat⟩
  have hln : Dv (2 * d + 1 + 1 + 1) (t + 2) := ⟨f + 1, by rw [← ht]; lib_nat⟩
  obtain ⟨i, hi⟩ := hd
  rcases hi with h1 | h23
  · -- d + 1 = 4i + 1 = 2(2i) + 1: N₀ = N⁻
    have hfz : fd (ring (t + 1)) (ring (t + 1)).zero (2 * (2 * i) + 1) = (ring (t + 1)).one := by
      rw [show 2 * (2 * i) + 1 = 4 * i + 1 by lib_nat, fz_per, fz1]
    refine infC d hl B (Nneg t (2 * i)) (t + 2) hn2 hnB hln (neg_cong t (2 * i) hfz) (fun m _ hq => ?_)
    refine ⟨(ring (2 * m + 1 + 1)).neg (emb (ring (2 * m + 1 + 1)) (t + 2)), ?_⟩
    rw [h1, show 4 * i + 1 = 2 * (2 * i) + 1 by lib_nat, fd_neg, emb_dv _ _ hq]
    lib_ring
  · have hfz : fd (ring (t + 1)) (ring (t + 1)).zero (d + 1) = (ring (t + 1)).neg (ring (t + 1)).one := by
      rcases h23 with h2 | h3
      · rw [h2, fz_per, fz2]
      · rw [h3, fz_per, fz3]
    refine infC d hl B (Npos t (d + 1)) (t + 2) hn2 hnB hln (pos_cong t (d + 1) hfz) (fun m _ hq => ?_)
    exact ⟨emb (ring (2 * m + 1 + 1)) (t + 2), by rw [fd_pos, emb_dv _ _ hq]⟩

end Cheb

#print axioms Cheb.geo_one_emb
#print axioms Cheb.modC
#print axioms Cheb.cofactorC
#print axioms Cheb.allowedC
#print axioms Cheb.hasC
#print axioms Cheb.infC
#print axioms Cheb.emb_dv
#print axioms Cheb.inf_m1
