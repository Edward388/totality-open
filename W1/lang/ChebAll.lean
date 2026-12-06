/-
  lang/ChebAll — T43, cycle 408: **for every odd prime ℓ there are infinitely many primes p ≡ −1 (mod ℓ).**

  ℓ = 2m + 3. For m + 1 ≢ 0 (mod 4) this is ChebInf.inf_m1. For m + 1 ≡ 0 (mod 4) (ℓ ≡ 1 mod 8, f(0) = +1):
    x ∈ 𝔽_ℓ with f(x) = −1 (ChebM1), P = ∏_{k ≤ B+2, ℓ ∤ k} k, n = (x + ℓ)·P^(ℓ−1) = t + 2, N₀ = f(n) = N⁺ ∈ ℕ.
    In 𝔽_ℓ: n ≡ x (P^(ℓ−1) = 1), so N₀ ≡ −1. In ℤ/n: N₀ ≡ f(0) = 1, so N₀ = c·n + 1: N₀ is odd and prime to every q ≤ B + 2,
    q ≠ ℓ (q | P | n). Every prime factor has a root of f, so ChebInf.hasC gives a prime factor ≡ −1 (mod ℓ), and it exceeds B.
    pfac, pfac_pos, dv_pfac, pfac_ne, pow_pos', le_dest2, inf_m1_8, inf_all
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.ChebInf
import W1.lang.ChebM1
import W1.lang.PrimeOneModQ

namespace Cheb

open FTAChain ZMod YMChain ConicSum G4Gen G4Map InfSplit

def pfac (L' : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => if md L' (k + 1) = 0 then pfac L' k else (k + 1) * pfac L' k

theorem pfac_pos (L' : Nat) : ∀ k, 1 ≤ pfac L' k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    show 1 ≤ (if md L' (k + 1) = 0 then pfac L' k else (k + 1) * pfac L' k)
    by_cases h : md L' (k + 1) = 0
    · rw [ite_t _ _ h]; exact pfac_pos L' k
    · rw [ite_f _ _ h]; exact Nat.mul_le_mul (Nat.le_add_left 1 k) (pfac_pos L' k)

theorem dv_pfac (L' : Nat) : ∀ B q, 1 ≤ q → q ≤ B → md L' q ≠ 0 → Dv q (pfac L' B)
  | 0, _, h1, h2, _ => absurd (Nat.le_trans h1 h2) (Nat.not_succ_le_zero 0)
  | B + 1, q, h1, h2, hq => by
    show Dv q (if md L' (B + 1) = 0 then pfac L' B else (B + 1) * pfac L' B)
    cases Nat.lt_or_ge q (B + 1) with
    | inl h =>
      obtain ⟨r, hr⟩ := dv_pfac L' B q h1 (Nat.le_of_lt_succ h) hq
      by_cases hm : md L' (B + 1) = 0
      · rw [ite_t _ _ hm]; exact ⟨r, hr⟩
      · rw [ite_f _ _ hm]; exact ⟨(B + 1) * r, by rw [hr]; lib_nat⟩
    | inr h =>
      have e : q = B + 1 := Nat.le_antisymm h2 h
      subst e
      rw [ite_f _ _ hq]
      exact ⟨pfac L' B, Nat.mul_comm _ _⟩

variable (m : Nat)

theorem pfac_ne (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : ∀ B, mk (2 * m + 1 + 1) (pfac (2 * m + 1 + 1) B) ≠ (ring (2 * m + 1 + 1)).zero
  | 0 => one_ne m
  | B + 1 => by
    show mk (2 * m + 1 + 1) (if md (2 * m + 1 + 1) (B + 1) = 0 then pfac (2 * m + 1 + 1) B else (B + 1) * pfac (2 * m + 1 + 1) B) ≠ _
    by_cases hm : md (2 * m + 1 + 1) (B + 1) = 0
    · rw [ite_t _ _ hm]; exact pfac_ne hpr B
    · rw [ite_f _ _ hm, ← TwoPower.mk_mul]
      intro e
      rcases mul_eq_zero m hpr _ _ e with e1 | e2
      · rw [show (ring (2 * m + 1 + 1)).zero = mk (2 * m + 1 + 1) 0 from rfl] at e1
        unfold mk at e1
        exact hm (Subtype.mk.inj e1)
      · exact pfac_ne hpr B e2

theorem pow_pos' (P : Nat) (hP : 1 ≤ P) : ∀ e, 1 ≤ P ^ e
  | 0 => Nat.le_refl 1
  | e + 1 => Nat.mul_le_mul (pow_pos' P hP e) hP

theorem le_dest2 (a b : Nat) (h : a ≤ b) : ∃ c, c + a = b := by
  induction h with
  | refl => exact ⟨0, Nat.zero_add a⟩
  | step _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1, by rw [← hc]; lib_nat⟩

/-- **p ≡ −1 (mod ℓ) for ℓ = 2m + 3 prime with m + 1 ≡ 0 (mod 4)** (ℓ ≡ 1 mod 8). -/
theorem inf_m1_8 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hd : ∃ i, m + 1 = 4 * i) (B : Nat) :
    ∃ b, (∀ e, Dv e (b * (2 * m + 1 + 1 + 1) + (2 * m + 1 + 1)) → e = 1 ∨ e = b * (2 * m + 1 + 1 + 1) + (2 * m + 1 + 1)) ∧
      B < b * (2 * m + 1 + 1 + 1) + (2 * m + 1 + 1) := by
  obtain ⟨x, hx⟩ := exists_m1 m hpr
  have hP := pfac_pos (2 * m + 1 + 1) (B + 2)
  generalize hPdef : pfac (2 * m + 1 + 1) (B + 2) = P at hP
  have hPne : mk (2 * m + 1 + 1) P ≠ (ring (2 * m + 1 + 1)).zero := by rw [← hPdef]; exact pfac_ne m hpr (B + 2)
  have hge : 2 ≤ (x.val + (2 * m + 1 + 1 + 1)) * P ^ (2 * m + 1 + 1) :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left 2 (2 * m + 1)) (Nat.le_add_left _ x.val))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul (Nat.le_refl _) (pow_pos' P hP _)))
  obtain ⟨t, ht⟩ := le_dest2 _ _ hge
  -- n = t + 2 ≡ x (mod ℓ)
  have hemb : emb (ring (2 * m + 1 + 1)) (t + 2) = x := by
    rw [emb_mk, show t + 2 = (x.val + (2 * m + 1 + 1 + 1)) * P ^ (2 * m + 1 + 1) from ht, ← TwoPower.mk_mul,
      ← PrimeOneModQ.mk_add, ← PrimeOneModQ.mk_pow, mk_val,
      show mk (2 * m + 1 + 1) (2 * m + 1 + 1 + 1) = (ring (2 * m + 1 + 1)).zero from Subtype.ext (by show md (2 * m + 1 + 1) (2 * m + 1 + 1 + 1) = md (2 * m + 1 + 1) 0; rw [md_self]; rfl)]
    have hF : Frobenius.pw (ring (2 * m + 1 + 1)) (mk (2 * m + 1 + 1) P) (2 * m + 1 + 1) = (ring (2 * m + 1 + 1)).one := inv_exists (2 * m + 1) hpr _ hPne
    rw [hF]; lib_ring
  -- N₀ ≡ −1 (mod ℓ)
  have hcong : Dv (2 * m + 1 + 1 + 1) (Npos t (m + 1) + 1) := by
    apply dv_of_emb
    show (ring (2 * m + 1 + 1)).add (emb (ring (2 * m + 1 + 1)) (Npos t (m + 1))) (ring (2 * m + 1 + 1)).one = _
    rw [← fd_pos, hemb, hx]; lib_ring
  have hc0 : ∃ c, Npos t (m + 1) = c * (2 * m + 1 + 1 + 1) + (2 * m + 1 + 1) := by
    obtain ⟨c, hc⟩ := hcong
    match c, hc with
    | 0, hc => exact absurd (hc.trans (Nat.zero_mul _)) (fun h' => Nat.noConfusion h')
    | c + 1, hc => exact ⟨c, Nat.succ.inj (by show Npos t (m + 1) + 1 = c * (2 * m + 1 + 1 + 1) + (2 * m + 1 + 1) + 1; rw [hc, Nat.succ_mul]; rfl)⟩
  -- N₀ ≡ f(0) = 1 (mod n)
  have hN1 : ∃ c, Npos t (m + 1) = 1 + c * (t + 1 + 1) := by
    have h := fd_pos (ring (t + 1)) t (m + 1)
    obtain ⟨i, hi⟩ := hd
    rw [emb_self, hi, show 4 * i = 4 * i + 0 from rfl, fz_per, emb_mk] at h
    have h' : mk (t + 1) 1 = mk (t + 1) (Npos t (4 * i + 0)) := h
    unfold mk at h'
    have h1 := Subtype.mk.inj h'
    rw [md_small (t + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ t))] at h1
    obtain ⟨c, hc⟩ := md_spec (t + 1) (Npos t (4 * i + 0))
    rw [← h1] at hc
    exact ⟨c, by rw [hi]; exact hc⟩
  obtain ⟨c1, hc1⟩ := hN1
  have hPn : Dv P (t + 2) := ⟨(x.val + (2 * m + 1 + 1 + 1)) * P ^ (2 * m + 1), by
    rw [ht]; show (x.val + (2 * m + 1 + 1 + 1)) * (P ^ (2 * m + 1) * P) = _
    generalize P ^ (2 * m + 1) = Y; lib_nat⟩
  -- small primes q ≠ ℓ divide n, hence not N₀
  have hsmall : ∀ q, 1 ≤ q → q ≤ B + 2 → md (2 * m + 1 + 1) q ≠ 0 → Dv q (Npos t (m + 1)) → Dv q 1 := by
    intro q h1 h2 hq hqN
    obtain ⟨s, hs⟩ := dv_trans _ _ _ (hPdef ▸ dv_pfac (2 * m + 1 + 1) (B + 2) q h1 h2 hq) hPn
    obtain ⟨r, hr⟩ := hqN
    match q, h1 with
    | q' + 1, _ =>
      exact dv_sub q' (c1 * s * (q' + 1)) 1 ⟨c1 * s, by lib_nat⟩ ⟨r, by rw [← hr, hc1, show t + 1 + 1 = t + 2 from rfl, hs]; lib_nat⟩
  have hodd : ∀ r, Npos t (m + 1) ≠ r * 2 := fun r hr => by
    have h2 : md (2 * m + 1 + 1) 2 ≠ 0 := by
      rw [md_small _ 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))]; exact fun h' => Nat.noConfusion h'
    exact dv_one_absurd 0 (hsmall 2 (Nat.le_add_left 1 1) (Nat.le_add_left 2 B) h2 ⟨r, hr⟩)
  have hrt : ∀ m', (∀ e, Dv e (2 * m' + 1 + 1 + 1) → e = 1 ∨ e = 2 * m' + 1 + 1 + 1) → Dv (2 * m' + 1 + 1 + 1) (Npos t (m + 1)) →
      ∃ x' : Zp (2 * m' + 1 + 1), fd (ring (2 * m' + 1 + 1)) x' (m + 1) = (ring (2 * m' + 1 + 1)).zero :=
    fun m' _ hq => ⟨emb (ring (2 * m' + 1 + 1)) (t + 2), by rw [fd_pos, emb_dv _ _ hq]⟩
  obtain ⟨q, hq, ⟨b, hb⟩, hqN⟩ := hasC m (Npos t (m + 1)) hpr hodd hrt hc0 _ _ (Nat.le_refl _) (dv_refl _) hc0
  refine ⟨b, by rw [← hb]; exact hq, ?_⟩
  rw [← hb]
  cases Nat.lt_or_ge B q with
  | inl h => exact h
  | inr h =>
    exfalso
    have hq1 : q = (b * (2 * m + 1 + 1 + 1) + (2 * m + 1)) + 1 := hb
    have hmq : md (2 * m + 1 + 1) q ≠ 0 := fun hm => by
      have hlq := md_zero_dv (2 * m + 1 + 1) q hm
      cases hq _ hlq with
      | inl e => exact Nat.noConfusion (Nat.succ.inj e)
      | inr e =>
        rw [← e] at hqN
        exact dv_one_absurd (2 * m + 1) (dv_sub (2 * m + 1 + 1) _ 1 hqN hcong)
    have h1 := hsmall q (by rw [hq1]; exact Nat.le_add_left 1 _) (Nat.le_trans h (Nat.le_add_right B 2)) hmq hqN
    rw [hq1] at h1
    exact dv_one_absurd (b * (2 * m + 1 + 1 + 1) + 2 * m) h1

/-- **Dirichlet for p ≡ −1 (mod ℓ), every odd prime ℓ = 2m + 3.** -/
theorem inf_all (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (B : Nat) :
    ∃ b, (∀ e, Dv e (b * (2 * m + 1 + 1 + 1) + (2 * m + 1 + 1)) → e = 1 ∨ e = b * (2 * m + 1 + 1 + 1) + (2 * m + 1 + 1)) ∧
      B < b * (2 * m + 1 + 1 + 1) + (2 * m + 1 + 1) := by
  obtain ⟨i, r, hir, hr⟩ := Order.divmod 3 (m + 1)
  match r, hr, hir with
  | 0, _, hir => exact inf_m1_8 m hpr ⟨i, by rw [hir]; lib_nat⟩ B
  | 1, _, hir => exact inf_m1 m hpr ⟨i, Or.inl (by rw [hir]; lib_nat)⟩ B
  | 2, _, hir => exact inf_m1 m hpr ⟨i, Or.inr (Or.inl (by rw [hir]; lib_nat))⟩ B
  | 3, _, hir => exact inf_m1 m hpr ⟨i, Or.inr (Or.inr (by rw [hir]; lib_nat))⟩ B
  | r + 4, hr, _ => exact absurd hr (fun h => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 r) h))

end Cheb

#print axioms Cheb.pfac_pos
#print axioms Cheb.dv_pfac
#print axioms Cheb.pfac_ne
#print axioms Cheb.pow_pos'
#print axioms Cheb.le_dest2
#print axioms Cheb.inf_m1_8
#print axioms Cheb.inf_all
