/-
  lang/InfCycloPow — T43, cycle 127: for every prime power ℓ^e, infinitely many primes p ≡ 1 (mod ℓ^e).

    base_order     for M ≥ 1 with ℓ | M and every d ≤ B dividing M: some prime p > B has M of order ℓ in 𝔽_p
                   (a prime factor of 1 + M + … + M^(ℓ−1), as InfCyclo)
    inf_pow        ℓ prime, s, B ⇒ ∃ prime p > B with ℓ^(s+1) | p − 1      (M = (ℓ·B!)^(ℓ^s), y = ℓ·B!: y^(ℓ^s) = M ≠ 1, y^(ℓ^(s+1)) = 1,
                                                                            CycloPow.dvd_of_pow)
  Dirichlet for the trivial class of every prime-power cyclotomic field ℚ(ζ_{ℓ^e}).

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.InfCyclo
import W1.lang.CycloPow

namespace InfCycloPow

open FTAChain ZMod TwoPower Order PrimeOneModQ InfSplit

theorem base_order (t : Nat) (hq : ∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) (B M m : Nat) (hMq : M = m + 1)
    (hdvl : Dv (t + 1 + 1) M) (hdvB : ∀ d, 1 ≤ d → d ≤ B → Dv d M) :
    ∃ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) ∧ B < l + 1 + 1 ∧
      Frobenius.pw (ZMod.ring (l + 1)) (mk (l + 1) M) (t + 1 + 1) = (ZMod.ring (l + 1)).one ∧
      mk (l + 1) M ≠ (ZMod.ring (l + 1)).one := by
  -- N = gs q q = 1 + q · M, M = gs q (t+1) = M' + 1
  obtain ⟨r, hr⟩ := pow_succ_form m t
  have hM : gs M (t + 1) = (gs M t + r) + 1 := by
    show gs M t + M ^ t = _
    rw [hMq, hr]
    rfl
  have hN : gs M (t + 1 + 1) = 1 + M * ((gs M t + r) + 1) := by
    rw [geomN, hM]
  -- N = i + 2 with i = q (M' ) + t + 1
  have hNi : gs M (t + 1 + 1) = (M * (gs M t + r) + m) + 1 + 1 := by
    rw [hN]
    generalize gs M t + r = G
    rw [hMq]; lib_nat
  obtain ⟨l, hl, hmin⟩ := lp_exists (M * (gs M t + r) + m)
  rw [← hNi] at hl hmin
  have hpr := lp_prime _ l hl hmin
  have hbig : B < l + 1 + 1 := by
    cases Nat.lt_or_ge B (l + 1 + 1) with
    | inl h => exact h
    | inr h =>
      exfalso
      match hdvB (l + 1 + 1) (Nat.le_add_left 1 _) h with
      | ⟨r', hr'⟩ =>
        have hdN : Dv (l + 1 + 1) (1 + M * ((gs M t + r) + 1)) := by rw [← hN]; exact hl
        have hdqM : Dv (l + 1 + 1) (M * ((gs M t + r) + 1)) := by
          generalize (gs M t + r) + 1 = Y; exact ⟨r' * Y, by rw [hr']; lib_nat⟩
        rw [Nat.add_comm 1 (M * ((gs M t + r) + 1))] at hdN
        exact dv_one_absurd l (dv_sub (l + 1) _ 1 hdqM hdN)
  refine ⟨l, hpr, hbig, ?_⟩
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
        rw [hpq]; match hdvl with
          | ⟨c, hc⟩ => generalize (gs M t + r) + 1 = Y; exact ⟨c * Y, by rw [hc]; lib_nat⟩
      rw [Nat.add_comm 1 (M * ((gs M t + r) + 1))] at hdN
      exact dv_one_absurd l (dv_sub (l + 1) _ 1 hdqM hdN)
  exact ⟨hxq, hx1⟩

/-- **Infinitely many primes p ≡ 1 (mod ℓ^(s+1)).** -/
theorem inf_pow (t : Nat) (hq : ∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) (s B : Nat) :
    ∃ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) ∧ Dv ((t + 1 + 1) ^ (s + 1)) (l + 1) ∧ B < l + 1 + 1 := by
  match fac_pos B with
  | ⟨f, hf⟩ =>
  have hA : (t + 1 + 1) * fac B = (t * f + 2 * f + t + 1) + 1 := by rw [hf]; lib_nat
  generalize hAdef : (t + 1 + 1) * fac B = A at hA
  match pow_succ_form (t + 1) s with
  | ⟨e, he⟩ =>
  match pow_succ_form (t * f + 2 * f + t + 1) (e + 1) with
  | ⟨m, hm⟩ =>
  have hM : A ^ ((t + 1 + 1) ^ s) = m + 1 := by rw [he, hA]; exact hm
  have hdvA : ∀ d, Dv d A → Dv d (A ^ ((t + 1 + 1) ^ s)) := fun d ⟨c, hc⟩ => by
    rw [he]
    exact ⟨c * A ^ e, by show A ^ e * A = _; rw [hc]; lib_nat⟩
  match base_order t hq B (A ^ ((t + 1 + 1) ^ s)) m hM
      (hdvA _ ⟨fac B, by rw [← hAdef]; lib_nat⟩)
      (fun d h1 h2 => hdvA d (match dv_fac B d h1 h2 with | ⟨c, hc⟩ => ⟨(t + 1 + 1) * c, by rw [← hAdef, hc]; lib_nat⟩)) with
  | ⟨l, hpr, hbig, hxq, hx1⟩ =>
    refine ⟨l, hpr, ?_, hbig⟩
    have hy : Frobenius.pw (ZMod.ring (l + 1)) (mk (l + 1) A) ((t + 1 + 1) ^ s) = mk (l + 1) (A ^ ((t + 1 + 1) ^ s)) := mk_pow _ _ _
    apply CycloPow.dvd_of_pow l hpr t s hq (mk (l + 1) A)
    · show Frobenius.pw (ZMod.ring (l + 1)) (mk (l + 1) A) ((t + 1 + 1) ^ s * (t + 1 + 1)) = _
      rw [← TwoPower.pwpow, hy]; exact hxq
    · rw [hy]; exact hx1

end InfCycloPow

#print axioms InfCycloPow.base_order
#print axioms InfCycloPow.inf_pow
