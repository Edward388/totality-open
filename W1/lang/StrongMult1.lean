/-
  lang/StrongMult1 — T43, cycle 131: strong multiplicity one for GL1 over ℚ with moduli 3, 4, 8.

  A Dirichlet character is read off from its Frobenius values at primes beyond any bound: if two functions on residues agree
  at r whenever b·N + r is a prime > B, they agree on every unit class mod N.
    two_prime, three_prime
    sm1_mod4, sm1_mod3, sm1_mod8
  (InfSplit, InfInert, InfInert3, InfCyclo, InfCycloPow, Inf7mod8, Inf5mod8, Inf3mod8). On the automorphic side: two Hecke
  characters of ℚ(i), ℚ(√−3) or ℚ(ζ₈) with the same eigenvalues at almost all primes coincide.

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.Inf3mod8
import W1.lang.InfCycloPow

namespace StrongMult1

open FTAChain

variable {R : Type}

theorem two_prime : ∀ d, Dv d (0 + 1 + 1) → d = 1 ∨ d = 0 + 1 + 1 := fun d hd =>
  match dv_le d 1 hd with
  | ⟨k, hk⟩ => by
    cases d with
    | zero => match hd with | ⟨q, hq⟩ => exact absurd hq (fun e => Nat.noConfusion e)
    | succ d =>
      cases d with
      | zero => exact Or.inl rfl
      | succ d =>
        cases d with
        | zero => exact Or.inr rfl
        | succ d => exact absurd hk (fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj ((show d + k + 1 + 1 + 1 = d + 1 + 1 + 1 + k by lib_nat).trans e))))

theorem three_prime : ∀ d, Dv d (1 + 1 + 1) → d = 1 ∨ d = 1 + 1 + 1 := fun d hd =>
  match dv_le d 2 hd with
  | ⟨k, hk⟩ => by
    cases d with
    | zero => match hd with | ⟨q, hq⟩ => exact absurd hq (fun e => Nat.noConfusion e)
    | succ d =>
      cases d with
      | zero => exact Or.inl rfl
      | succ d =>
        cases d with
        | zero => exfalso; match hd with | ⟨q, hq⟩ => exact InfSplit.odd_not_dv2 1 q hq
        | succ d =>
          cases d with
          | zero => exact Or.inr rfl
          | succ d => exact absurd hk (fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj ((show d + k + 1 + 1 + 1 + 1 = d + 1 + 1 + 1 + 1 + k by lib_nat).trans e)))))

/-- **mod 4.** -/
theorem sm1_mod4 (χ χ' : Nat → R) (B : Nat)
    (h : ∀ b r, (∀ d, Dv d (b * 4 + r) → d = 1 ∨ d = b * 4 + r) → B < b * 4 + r → χ r = χ' r) :
    χ 1 = χ' 1 ∧ χ 3 = χ' 3 := by
  constructor
  · match InfSplit.inf_split B with
    | ⟨k, hp, hB⟩ =>
      have e : 2 * (2 * k + 1) + 1 + 1 + 1 = (k + 1) * 4 + 1 := by lib_nat
      exact h (k + 1) 1 (by rw [← e]; exact hp) (by rw [← e]; exact hB)
  · match InfInert.inf_inert B with
    | ⟨k, hp, hB⟩ =>
      have e : 2 * (2 * k) + 1 + 1 + 1 = k * 4 + 3 := by lib_nat
      exact h k 3 (by rw [← e]; exact hp) (by rw [← e]; exact hB)

/-- **mod 3.** -/
theorem sm1_mod3 (χ χ' : Nat → R) (B : Nat)
    (h : ∀ b r, (∀ d, Dv d (b * 3 + r) → d = 1 ∨ d = b * 3 + r) → B < b * 3 + r → χ r = χ' r) :
    χ 1 = χ' 1 ∧ χ 2 = χ' 2 := by
  constructor
  · match InfCyclo.inf_one_mod_q 1 three_prime B with
    | ⟨l, hp, ⟨c, hc⟩, hB⟩ =>
      have e : l + 1 + 1 = c * 3 + 1 := by rw [show l + 1 + 1 = (l + 1) + 1 from rfl, hc]
      exact h c 1 (by rw [← e]; exact hp) (by rw [← e]; exact hB)
  · match InfInert3.inf_inert3 B with
    | ⟨k, hp, hB⟩ =>
      have e : 3 * k + 2 = k * 3 + 2 := by lib_nat
      exact h k 2 (by rw [← e]; exact hp) (by rw [← e]; exact hB)

/-- **mod 8.** -/
theorem sm1_mod8 (χ χ' : Nat → R) (B : Nat)
    (h : ∀ b r, (∀ d, Dv d (b * 8 + r) → d = 1 ∨ d = b * 8 + r) → B < b * 8 + r → χ r = χ' r) :
    χ 1 = χ' 1 ∧ χ 3 = χ' 3 ∧ χ 5 = χ' 5 ∧ χ 7 = χ' 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · match InfCycloPow.inf_pow 0 two_prime 2 B with
    | ⟨l, hp, ⟨c, hc⟩, hB⟩ =>
      have hc' : l + 1 = c * 8 := hc
      have e : l + 1 + 1 = c * 8 + 1 := by rw [hc']
      exact h c 1 (by rw [← e]; exact hp) (by rw [← e]; exact hB)
  · match Inf3mod8.inf_3mod8 B with
    | ⟨b, hp, hB⟩ => exact h b 3 hp hB
  · match Inf5mod8.inf_5mod8 B with
    | ⟨b, hp, hB⟩ => exact h b 5 hp hB
  · match Inf7mod8.inf_7mod8 B with
    | ⟨b, hp, hB⟩ => exact h b 7 hp hB

end StrongMult1

#print axioms StrongMult1.two_prime
#print axioms StrongMult1.three_prime
#print axioms StrongMult1.sm1_mod4
#print axioms StrongMult1.sm1_mod3
#print axioms StrongMult1.sm1_mod8
