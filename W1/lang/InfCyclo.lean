/-
  lang/InfCyclo — T43, cycle 124: for every prime ℓ, infinitely many primes p ≡ 1 (mod ℓ).

  For a bound B, M = ℓ·B! and N = 1 + M + … + M^(ℓ−1): a prime factor p of N has M of order ℓ in 𝔽_p (M^ℓ ≡ 1, M ≢ 1 since
  p ∤ ℓ), so ℓ | p − 1 (as PrimeOneModQ, base M instead of ℓ), and p > B since p ∤ M.
    inf_one_mod_q    ℓ prime, B ⇒ ∃ prime p > B with ℓ | p − 1
  Dirichlet for the class 1 mod ℓ: infinitely many primes split completely in ℚ(ζ_ℓ), so the Chebotarev section of the
  reciprocity shell exists for the trivial class of every prime cyclotomic field.

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.PrimeOneModQ
import W1.lang.InfSplit

namespace InfCyclo

open FTAChain ZMod TwoPower Order PrimeOneModQ InfSplit

theorem inf_one_mod_q (t : Nat) (hq : ∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) (B : Nat) :
    ∃ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) ∧ Dv (t + 1 + 1) (l + 1) ∧ B < l + 1 + 1 := by
  match InfSplit.fac_pos B with
  | ⟨f, hf⟩ =>
  have hMq : (t + 1 + 1) * fac B = (t * f + 2 * f + t + 1) + 1 := by rw [hf]; lib_nat
  generalize hMdef : (t + 1 + 1) * fac B = M at hMq
  -- N = gs q q = 1 + q · M, M = gs q (t+1) = M' + 1
  obtain ⟨r, hr⟩ := pow_succ_form (t * f + 2 * f + t + 1) t
  have hM : gs M (t + 1) = (gs M t + r) + 1 := by
    show gs M t + M ^ t = _
    rw [hMq, hr]
    rfl
  have hN : gs M (t + 1 + 1) = 1 + M * ((gs M t + r) + 1) := by
    rw [geomN, hM]
  -- N = i + 2 with i = q (M' ) + t + 1
  have hNi : gs M (t + 1 + 1) = (M * (gs M t + r) + (t * f + 2 * f + t + 1)) + 1 + 1 := by
    rw [hN]
    generalize gs M t + r = G
    rw [hMq]; lib_nat
  obtain ⟨l, hl, hmin⟩ := lp_exists (M * (gs M t + r) + (t * f + 2 * f + t + 1))
  rw [← hNi] at hl hmin
  have hpr := lp_prime _ l hl hmin
  have hbig : B < l + 1 + 1 := by
    cases Nat.lt_or_ge B (l + 1 + 1) with
    | inl h => exact h
    | inr h =>
      exfalso
      match InfSplit.dv_fac B (l + 1 + 1) (Nat.le_add_left 1 _) h with
      | ⟨r', hr'⟩ =>
        have hdN : Dv (l + 1 + 1) (1 + M * ((gs M t + r) + 1)) := by rw [← hN]; exact hl
        have hdqM : Dv (l + 1 + 1) (M * ((gs M t + r) + 1)) := by
          generalize (gs M t + r) + 1 = Y; exact ⟨(t + 1 + 1) * r' * Y, by rw [← hMdef, hr']; lib_nat⟩
        rw [Nat.add_comm 1 (M * ((gs M t + r) + 1))] at hdN
        exact dv_one_absurd l (dv_sub (l + 1) _ 1 hdqM hdN)
  refine ⟨l, hpr, ?_, hbig⟩
  -- in ℤ/p, x = residue of q
  let K := ZMod.ring (l + 1)
  let x := mk (l + 1) M
  have hS : YMChain.sumK K (Frobenius.pw K x) (LinkIntegralZN.rng (t + 1 + 1)) = K.zero := by
    rw [mk_geom]; exact Subtype.ext (dv_md_zero (l + 1) _ hl)
  have hxq : Frobenius.pw K x (t + 1 + 1) = K.one := by
    have g := geom_ring K x (t + 1 + 1)
    rw [hS, DetChain.mul_zero] at g
    have := congrArg (fun z => K.add z K.one) g.symm
    have h' : K.add (K.add (Frobenius.pw K x (t + 1 + 1)) (K.neg K.one)) K.one = K.add K.zero K.one := this
    rw [K.add_assoc, DetChain.add_neg' K K.one, DetChain.add_zero', K.zero_add] at h'
    exact h'
  -- p ≠ q: p | N = 1 + q M and p | q would give p | 1
  have hx1 : x ≠ K.one := fun e => by
    have hS1 : YMChain.sumK K (Frobenius.pw K K.one) (LinkIntegralZN.rng (t + 1 + 1)) = K.zero := by
      rw [← e]; exact hS
    -- Σ_{i<q} 1 = mk q
    have hq1 : YMChain.sumK K (Frobenius.pw K K.one) (LinkIntegralZN.rng (t + 1 + 1)) = mk (l + 1) (t + 1 + 1) := by
      have := mk_geom (l + 1) 1 (t + 1 + 1)
      have one_eq : mk (l + 1) 1 = K.one := rfl
      rw [one_eq] at this
      rw [this]
      exact congrArg (mk (l + 1)) (gs_one (t + 1 + 1))
    rw [hq1] at hS1
    have hdq : Dv (l + 1 + 1) (t + 1 + 1) := md_zero_dv (l + 1) _ (congrArg Subtype.val hS1)
    cases hq (l + 1 + 1) hdq with
    | inl h1 => exact Nat.noConfusion (Nat.succ.inj h1)
    | inr hpq =>
      -- p = q divides N − 1 = q M, and N
      have hdN : Dv (l + 1 + 1) (1 + M * ((gs M t + r) + 1)) := by rw [← hN]; exact hl
      have hdqM : Dv (l + 1 + 1) (M * ((gs M t + r) + 1)) := by
        rw [hpq]; generalize (gs M t + r) + 1 = Y; exact ⟨fac B * Y, by rw [← hMdef]; lib_nat⟩
      rw [Nat.add_comm 1 (M * ((gs M t + r) + 1))] at hdN
      exact dv_one_absurd l (dv_sub (l + 1) _ 1 hdqM hdN)
  -- order of x is q
  obtain ⟨d, hd, hdmin⟩ := ord_exists K x (t + 1) hxq
  have hdq : Dv (d + 1) (t + 1 + 1) := ord_dvd K x d hd hdmin (t + 1 + 1) hxq
  have hd' : d + 1 = t + 1 + 1 := by
    cases hq (d + 1) hdq with
    | inr h => exact h
    | inl h =>
      have h0 : d = 0 := Nat.succ.inj h
      rw [h0] at hd
      exact absurd (by have := hd; show x = K.one; rw [← K.one_mul x]; exact this) hx1
  -- x ≠ 0, so x^(p−1) = 1, and the order divides p − 1
  have hx0 : x ≠ K.zero := fun e => by
    rw [e] at hxq
    have h0 : Frobenius.pw K K.zero (t + 1 + 1) = K.zero := DetChain.mul_zero K _
    rw [h0] at hxq
    have := congrArg Subtype.val hxq
    rw [one_val l] at this
    exact Nat.noConfusion this
  have hp1 := ZMod.unit_pow l hpr x hx0
  have := ord_dvd K x d hd hdmin (l + 1) hp1
  rw [hd'] at this
  exact this

end InfCyclo

#print axioms InfCyclo.inf_one_mod_q
