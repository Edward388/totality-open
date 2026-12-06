/-
  lang/CycloSplit — T43, cycle 29 (GL1 for the cyclotomic field ℚ(ζ_q)): p splits completely in ℚ(ζ_q) ⇔ p ≡ 1 (mod q).

  p = J + 2 and q = Q + 2 primes. "p splits completely in ℚ(ζ_q)" ⇔ 𝔽_p contains a primitive q-th root of unity
  (Φ_q has a root mod p) ⇔ ∃ y ≠ 1 with y^q = 1. Then
    split_of_dvd   q | p − 1  ⇒  ∃ y ≠ 1, y^q = 1          (y = g^((p−1)/q), g a non-root of x^((p−1)/q) − 1, PowerSum)
    dvd_of_split   y ≠ 1, y^q = 1  ⇒  q | p − 1            (the order of y is q, and divides p − 1: Order, Fermat)
    cyclo_split    the equivalence
  So the Frobenius of p in Gal(ℚ(ζ_q)/ℚ) = (ℤ/q)^× is trivial exactly when p ≡ 1 (mod q): the splitting of p depends
  only on p mod q — GL1 reciprocity (Artin) for the cyclotomic field, the abelian case that contains every quadratic
  one (QuadArtin, GaussSplit).

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.PowerSum
import W1.lang.Order
import W1.lang.HasseCM

namespace CycloSplit

open FTAChain ZMod

variable (J : Nat)

theorem pw_one_eq (x : Zp (J + 1)) : Frobenius.pw (ring (J + 1)) x 1 = x := (ring (J + 1)).one_mul x

theorem f_le (f Q : Nat) (h : J + 1 = f * (Q + 2)) (hf : 1 ≤ f) : f ≤ J := by
  have a : f * (Q + 2) = f * Q + f + f := rfl
  have b : f + 1 ≤ f * Q + f + f := Nat.add_le_add (Nat.le_add_left f (f * Q)) hf
  rw [← a, ← h] at b
  exact Nat.le_of_succ_le_succ b

/-- **q | p − 1 ⇒ a primitive q-th root of unity in 𝔽_p.** -/
theorem split_of_dvd (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (Q : Nat)
    (hd : Dv (Q + 2) (J + 1)) : ∃ y : Zp (J + 1), y ≠ (ring (J + 1)).one ∧ Frobenius.pw (ring (J + 1)) y (Q + 2) = (ring (J + 1)).one := by
  match hd with
  | ⟨0, h⟩ => exact absurd (h.trans (Nat.zero_mul _)) (fun e => Nat.noConfusion e)
  | ⟨f' + 1, h⟩ =>
    match PowerSum.exists_nonroot J hpr f' (f_le J (f' + 1) Q h (Nat.succ_le_succ (Nat.zero_le _))) with
    | ⟨g, hg0, hg⟩ =>
      refine ⟨Frobenius.pw (ring (J + 1)) g (f' + 1), hg, ?_⟩
      rw [TwoPower.pwpow, ← h]
      exact unit_pow J hpr g hg0

/-- **A primitive q-th root of unity in 𝔽_p ⇒ q | p − 1.** -/
theorem dvd_of_split (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (Q : Nat)
    (hq : ∀ d, Dv d (Q + 2) → d = 1 ∨ d = Q + 2) (y : Zp (J + 1)) (hy1 : y ≠ (ring (J + 1)).one)
    (hy : Frobenius.pw (ring (J + 1)) y (Q + 2) = (ring (J + 1)).one) : Dv (Q + 2) (J + 1) := by
  have hy0 : y ≠ (ring (J + 1)).zero := fun e => by
    rw [e] at hy
    exact PowerSum.one_ne_zero' J (hy.symm.trans (HasseCM.pw_zero_succ (ring (J + 1)) (Q + 1)))
  match Order.ord_exists (ring (J + 1)) y (Q + 1) hy with
  | ⟨d, hd1, hmin⟩ =>
    have hdq : Dv (d + 1) (Q + 2) := Order.ord_dvd (ring (J + 1)) y d hd1 hmin (Q + 2) hy
    cases hq (d + 1) hdq with
    | inl e =>
      exfalso
      apply hy1
      have : d = 0 := Nat.succ.inj e
      rw [this, pw_one_eq] at hd1
      exact hd1
    | inr e =>
      have := Order.ord_dvd (ring (J + 1)) y d hd1 hmin (J + 1) (unit_pow J hpr y hy0)
      rw [e] at this
      exact this

/-- **Splitting in ℚ(ζ_q) depends only on p mod q.** -/
theorem cyclo_split (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (Q : Nat)
    (hq : ∀ d, Dv d (Q + 2) → d = 1 ∨ d = Q + 2) :
    (∃ y : Zp (J + 1), y ≠ (ring (J + 1)).one ∧ Frobenius.pw (ring (J + 1)) y (Q + 2) = (ring (J + 1)).one) ↔ Dv (Q + 2) (J + 1) :=
  ⟨fun ⟨y, h1, h2⟩ => dvd_of_split J hpr Q hq y h1 h2, split_of_dvd J hpr Q⟩

end CycloSplit

#print axioms CycloSplit.pw_one_eq
#print axioms CycloSplit.f_le
#print axioms CycloSplit.split_of_dvd
#print axioms CycloSplit.dvd_of_split
#print axioms CycloSplit.cyclo_split
