/-
  lang/G4Map — T43, cycle 363: the translation τ = (· + T) on {O} ∪ 𝔽_p² for 11a: y² + y = x³ − x², and τ⁵ = id (G4, part 8).

    tau          O ↦ (0, 0); (0, 0) ↦ (1, −1); (0, y ≠ 0) ↦ O on E; (x ≠ 0, y) ↦ (−y/x², y²/x³ − 1) on E; identity off E
    tau_tors     O → (0, 0) → (1, −1) → (1, 0) → (0, −1) → O
    tau_gen5     τ⁵ P = P for P ∈ E with x ∉ {0, 1} (the chain G4Trans → G4Step → G4Step3 → G4Step4)
    tau5         τ⁵ = id on all of {O} ∪ 𝔽_p²
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.G4Gen

namespace G4Map

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum PencilClosed G4Trans G4Step G4Step3 G4Step4 G4Gen
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

abbrev Pt := Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))

def tau : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) → Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))
  | none => some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero)
  | some p => if (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul p.2 p.2) p.2 = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul p.1 ((ring (2 * m + 1 + 1)).mul p.1 p.1)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul p.1 p.1)) then
      (if p.1 = (ring (2 * m + 1 + 1)).zero then (if p.2 = (ring (2 * m + 1 + 1)).zero then some ((ring (2 * m + 1 + 1)).one, (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) else none) else some (tx m p.1 p.2, ty m p.1 p.2))
    else some p

theorem tau_some (x y : Zp (2 * m + 1 + 1)) : tau m (some (x, y)) =
    if (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x)) then
      (if x = (ring (2 * m + 1 + 1)).zero then (if y = (ring (2 * m + 1 + 1)).zero then some ((ring (2 * m + 1 + 1)).one, (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) else none) else some (tx m x y, ty m x y))
    else some (x, y) := rfl

theorem tau_gen (x y : Zp (2 * m + 1 + 1)) (hc : cE m x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : tau m (some (x, y)) = some (tx m x y, ty m x y) := by
  unfold cE at hc
  rw [tau_some, ite_pos' _ _ hc, ite_neg' _ _ hx]

theorem tau_off (x y : Zp (2 * m + 1 + 1)) (hc : ¬ cE m x y) : tau m (some (x, y)) = some (x, y) := by
  unfold cE at hc
  rw [tau_some, ite_neg' _ _ hc]

theorem on_tx (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y : Zp (2 * m + 1 + 1)) (hc : cE m x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : cE m (tx m x y) (ty m x y) :=
  tau_on m hpr x y hc hx

theorem mul_ne (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).mul a b ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  rcases mul_eq_zero m hpr a b e with h | h
  · exact ha h
  · exact hb h

theorem neg_ne (a : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).neg a ≠ (ring (2 * m + 1 + 1)).zero := fun e => ha (by
  calc a = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg a) := by lib_ring
    _ = (ring (2 * m + 1 + 1)).zero := by rw [e]; lib_ring)

theorem one_ne : (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero := PowerSum.one_ne_zero' (2 * m + 1)

theorem iv_one (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : iv m (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).one := iv_eq m hpr _ _ (by lib_ring)

theorem tau_O : tau m none = some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero) := rfl

theorem tau_T : tau m (some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero)) = some ((ring (2 * m + 1 + 1)).one, (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
  rw [tau_some, ite_pos' _ _ (show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero)) by lib_ring), ite_pos' _ _ rfl, ite_pos' _ _ rfl]

theorem tau_2T (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : tau m (some ((ring (2 * m + 1 + 1)).one, (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = some ((ring (2 * m + 1 + 1)).one, (ring (2 * m + 1 + 1)).zero) := by
  rw [tau_gen m _ _ (by unfold cE; lib_ring) (one_ne m)]
  unfold tx ty; rw [iv_one m hpr]
  exact congrArg some (Prod.ext (by show (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).one; lib_ring)
    (by show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero; lib_ring))

theorem tau_3T (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : tau m (some ((ring (2 * m + 1 + 1)).one, (ring (2 * m + 1 + 1)).zero)) = some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
  rw [tau_gen m _ _ (by unfold cE; lib_ring) (one_ne m)]
  unfold tx ty; rw [iv_one m hpr]
  exact congrArg some (Prod.ext (by show (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero; lib_ring)
    (by show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one; lib_ring))

theorem tau_4T : tau m (some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = none := by
  rw [tau_some, ite_pos' _ _ (show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero)) by lib_ring), ite_pos' _ _ rfl, ite_neg' _ _ (neg_ne m _ (one_ne m))]

theorem tau_tors (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : tau m (tau m (tau m (tau m (tau m none)))) = none := by
  rw [tau_O, tau_T, tau_2T m hpr, tau_3T m hpr, tau_4T]

theorem tau_gen5 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y : Zp (2 * m + 1 + 1)) (hc : cE m x y) (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (h1 : x ≠ (ring (2 * m + 1 + 1)).one) :
    tau m (tau m (tau m (tau m (tau m (some (x, y)))))) = some (x, y) := by
  have hy := gen_y m hpr x y hc h0 h1
  have hy1 := gen_y1 m hpr x y hc h0 h1
  have hs := gen_s m hpr x y hc h0 h1
  have hw := gen_w m hpr x y hc h0 h1
  have ix := iv_nz m hpr x h0
  have iy := iv_nz m hpr y hy
  have iy1 := iv_nz m hpr _ hy1
  -- step 1
  have c1 := on_tx m hpr x y hc h0
  have n1 : tx m x y ≠ (ring (2 * m + 1 + 1)).zero := neg_ne m _ (mul_ne m hpr _ _ hy (mul_ne m hpr _ _ ix ix))
  -- step 2
  have t2 := tau2 m hpr x y hc h0 hy
  have c2 := on_tx m hpr _ _ c1 n1
  rw [t2.1, t2.2] at c2
  have n2 := mul_ne m hpr _ _ h0 (mul_ne m hpr _ _ hs (mul_ne m hpr _ _ iy iy))
  -- step 3
  have t3 := tau3 m hpr x y hc h0 hy hy1 hs
  have c3 := on_tx m hpr _ _ c2 n2
  rw [t3.1, t3.2] at c3
  have n3 := mul_ne m hpr _ _ h0 (mul_ne m hpr _ _ hw (mul_ne m hpr _ _ iy1 iy1))
  -- step 4
  have t4 := tau4 m hpr x y hc h0 hy1 hw
  have c4 := on_tx m hpr _ _ c3 n3
  rw [t4.1, t4.2] at c4
  have n4 := mul_ne m hpr _ _ hy1 (mul_ne m hpr _ _ ix ix)
  have t5 := tau5 m hpr x y hc h0 hy1
  rw [tau_gen m x y hc h0, tau_gen m _ _ c1 n1, t2.1, t2.2, tau_gen m _ _ c2 n2, t3.1, t3.2, tau_gen m _ _ c3 n3, t4.1, t4.2,
    tau_gen m _ _ c4 n4, t5.1, t5.2]

theorem y_tors (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (y : Zp (2 * m + 1 + 1)) (h : (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add y (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero) :
    y = (ring (2 * m + 1 + 1)).zero ∨ y = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one := by
  rcases mul_eq_zero m hpr _ _ h with e | e
  · exact Or.inl e
  · exact Or.inr (by calc y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add y (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by lib_ring
      _ = _ := by rw [e]; lib_ring)

/-- **τ⁵ = id** on {O} ∪ 𝔽_p². -/
theorem tau5 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) :
    tau m (tau m (tau m (tau m (tau m P)))) = P := by
  cases P with
  | none => exact tau_tors m hpr
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x))
    · by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
      · have hy : (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add y (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero := by
          unfold cE at hc; rw [h0] at hc
          calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) y := by lib_ring
            _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring
        rw [h0]
        rcases y_tors m hpr y hy with e | e <;> rw [e]
        · rw [tau_T, tau_2T m hpr, tau_3T m hpr, tau_4T, tau_O]
        · rw [tau_4T, tau_O, tau_T, tau_2T m hpr, tau_3T m hpr]
      · by_cases h1 : x = (ring (2 * m + 1 + 1)).one
        · have hy : (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add y (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero := by
            unfold cE at hc; rw [h1] at hc
            calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) y := by lib_ring
              _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring
          rw [h1]
          rcases y_tors m hpr y hy with e | e <;> rw [e]
          · rw [tau_3T m hpr, tau_4T, tau_O, tau_T, tau_2T m hpr]
          · rw [tau_2T m hpr, tau_3T m hpr, tau_4T, tau_O, tau_T]
        · exact tau_gen5 m hpr x y hc h0 h1
    · rw [tau_off m x y hc, tau_off m x y hc, tau_off m x y hc, tau_off m x y hc, tau_off m x y hc]

end G4Map

#print axioms G4Map.tau_some
#print axioms G4Map.tau_gen
#print axioms G4Map.tau_off
#print axioms G4Map.on_tx
#print axioms G4Map.mul_ne
#print axioms G4Map.neg_ne
#print axioms G4Map.one_ne
#print axioms G4Map.iv_one
#print axioms G4Map.tau_O
#print axioms G4Map.tau_T
#print axioms G4Map.tau_2T
#print axioms G4Map.tau_3T
#print axioms G4Map.tau_4T
#print axioms G4Map.tau_tors
#print axioms G4Map.tau_gen5
#print axioms G4Map.y_tors
#print axioms G4Map.tau5
