/-
  lang/G4Gen — T43, cycle 362: the generic points of 11a: y² + y = x³ − x² (G4, part 7).

    mul_eq_zero   a·b = 0 ⟹ a = 0 ∨ b = 0 in 𝔽_p
    x01, x01_2, x01_3   x^k(x − 1) = 0 ⟹ x = 0 ∨ x = 1 (k = 1, 2, 3)
    gen_y, gen_y1, gen_s, gen_w
                  for (x, y) ∈ E with x ≠ 0, 1: y ≠ 0, y + 1 ≠ 0, x² + y ≠ 0, x² − y − 1 ≠ 0
  So every point with x ∉ {0, 1} satisfies all the side conditions of G4Trans … G4Step4.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.G4Step4

namespace G4Gen

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum PencilClosed G4Trans

variable (m : Nat)

theorem mul_eq_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (h : (ring (2 * m + 1 + 1)).mul a b = (ring (2 * m + 1 + 1)).zero) : a = (ring (2 * m + 1 + 1)).zero ∨ b = (ring (2 * m + 1 + 1)).zero := by
  by_cases ha : a = (ring (2 * m + 1 + 1)).zero
  · exact Or.inl ha
  · refine Or.inr ?_
    have e := iv_mul_self m hpr a ha
    generalize iv m a = c at e
    calc b = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul c a) b := by rw [e]; lib_ring
      _ = (ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul a b) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [h]; lib_ring

theorem x01 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) (h : (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero) :
    x = (ring (2 * m + 1 + 1)).zero ∨ x = (ring (2 * m + 1 + 1)).one := by
  rcases mul_eq_zero m hpr _ _ h with e | e
  · exact Or.inl e
  · exact Or.inr (by calc x = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [e]; lib_ring)

theorem x01_2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) (h : (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) = (ring (2 * m + 1 + 1)).zero) :
    x = (ring (2 * m + 1 + 1)).zero ∨ x = (ring (2 * m + 1 + 1)).one := by
  rcases mul_eq_zero m hpr _ _ h with e | e
  · exact Or.inl e
  · exact x01 m hpr x e

theorem x01_3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) (h : (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)))) = (ring (2 * m + 1 + 1)).zero) :
    x = (ring (2 * m + 1 + 1)).zero ∨ x = (ring (2 * m + 1 + 1)).one := by
  rcases mul_eq_zero m hpr _ _ h with e | e
  · exact Or.inl e
  · exact x01_2 m hpr x e

theorem gen_y (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y : Zp (2 * m + 1 + 1)) (hc : cE m x y) (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (h1 : x ≠ (ring (2 * m + 1 + 1)).one) : y ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  unfold cE at hc; rw [e] at hc
  rcases x01_2 m hpr x (by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x))) (ring (2 * m + 1 + 1)).zero := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [← hc]; lib_ring) with e' | e'
  · exact h0 e'
  · exact h1 e'

theorem gen_y1 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y : Zp (2 * m + 1 + 1)) (hc : cE m x y) (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (h1 : x ≠ (ring (2 * m + 1 + 1)).one) : (ring (2 * m + 1 + 1)).add y (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  unfold cE at hc
  have hy : y = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one := by
    calc y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add y (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by lib_ring
      _ = _ := by rw [e]; lib_ring
  rw [hy] at hc
  rcases x01_2 m hpr x (by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x)))
          ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [← hc]; lib_ring) with e' | e'
  · exact h0 e'
  · exact h1 e'

theorem gen_s (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y : Zp (2 * m + 1 + 1)) (hc : cE m x y) (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (h1 : x ≠ (ring (2 * m + 1 + 1)).one) : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) y ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  unfold cE at hc
  have hy : y = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x) := by
    calc y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x)) := by lib_ring
      _ = _ := by rw [e]; lib_ring
  rw [hy] at hc
  rcases x01_3 m hpr x (by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x)))
          ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x)))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring) with e' | e'
  · exact h0 e'
  · exact h1 e'

theorem gen_w (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y : Zp (2 * m + 1 + 1)) (hc : cE m x y) (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (h1 : x ≠ (ring (2 * m + 1 + 1)).one) :
    (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg y)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  unfold cE at hc
  have hy : y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
    calc y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg y)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) := by lib_ring
      _ = _ := by rw [e]; lib_ring
  rw [hy] at hc
  rcases x01_3 m hpr x (by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)))
          ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x)))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring) with e' | e'
  · exact h0 e'
  · exact h1 e'

end G4Gen

#print axioms G4Gen.mul_eq_zero
#print axioms G4Gen.x01
#print axioms G4Gen.x01_2
#print axioms G4Gen.x01_3
#print axioms G4Gen.gen_y
#print axioms G4Gen.gen_y1
#print axioms G4Gen.gen_s
#print axioms G4Gen.gen_w
