/-
  lang/EveryPrime — T43, cycle 106: a(𝔽_{p²}) = a_p² − 2p for y² = x³ − x at every odd prime p.

  One construction 𝔽_{p²} = 𝔽_p[√n] (any non-residue n, Fq2Inst.ffq) for every p = 2k + 3:
    nat_even_odd       k = 2j or k = 2j + 1
    every_prime        −Σ_{𝔽_{p²}} χ(z³ − z) = (Σ_{𝔽_p} χ(x³ − x))² − 2p
  (p ≡ 3 mod 4: InertFq; p ≡ 1 mod 4: HasseDavenport). With α + β = a_p, αβ = p this is a(𝔽_{p²}) = α² + β²: the second
  coefficient of the local zeta function of the CM curve at every odd prime is the one of its Hecke L-factor.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.InertFq

namespace EveryPrime

open FTAChain ZMod YMChain FiniteRecChain

theorem nat_even_odd : ∀ k : Nat, (∃ j, k = 2 * j) ∨ (∃ j, k = 2 * j + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | k + 1 => by
    cases nat_even_odd k with
    | inl h => match h with | ⟨j, hj⟩ => exact Or.inr ⟨j, by rw [hj]⟩
    | inr h => match h with | ⟨j, hj⟩ => exact Or.inl ⟨j + 1, by rw [hj]; lib_nat⟩

/-- **a(𝔽_{p²}) = a_p² − 2p for y² = x³ − x at every odd prime.** -/
theorem every_prime (k : Nat) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = (2 * k + 1 + 1 + 1)) (n : Zp (2 * k + 1 + 1))
    (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) :
    -sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq k hpr n hn) (FinSign.f (Fq2Inst.ffq k hpr n hn) x)) (Fq2Inst.ffq k hpr n hn).els = (-sumK LibInt.intR (fun x => QChar.chi k (CMInert.cub (ring (2 * k + 1 + 1)) x)) (ConicSum.L k)) * (-sumK LibInt.intR (fun x => QChar.chi k (CMInert.cub (ring (2 * k + 1 + 1)) x)) (ConicSum.L k)) + -2 * Int.ofNat (2 * k + 1 + 1 + 1) := by
  cases nat_even_odd k with
  | inl h =>
    match h with
    | ⟨j, hj⟩ => subst hj; exact InertFq.inert_fq j hpr n hn
  | inr h =>
    match h with
    | ⟨j, hj⟩ => subst hj; exact HasseDavenport.hasse_davenport_split j hpr n hn

end EveryPrime

#print axioms EveryPrime.nat_even_odd
#print axioms EveryPrime.every_prime
