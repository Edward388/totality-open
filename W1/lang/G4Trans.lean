/-
  lang/G4Trans — T43, cycle 358: the translation by the 5-torsion point T = (0, 0) on 11a: E: y² + y = x³ − x² (G4, part 3).

  For P = (x, y) ∈ E with x ≠ 0 the chord through P and T gives
      P + T = (−y/x², y²/x³ − 1),        P − T = ((y + 1)/x², −(y + 1)²/x³),
      P + 2T = (x(x² + y)/y², −(x² + y)²/y³ − 1),   P − 2T = (x(x² − y − 1)/(y + 1)², −(x² − y − 1)²/(y + 1)³),
  and on the torsion O → T → (1, −1) → (1, 0) → (0, −1) → O.
    cE             the curve equation as a predicate
    tau_on         P ∈ E, x ≠ 0 ⟹ P + T ∈ E
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.Pairs

namespace G4Trans

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum PencilClosed

variable (m : Nat)

def cE (x y : Zp (2 * m + 1 + 1)) : Prop := (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x))

/-- **P + T stays on E**: (−y/x², y²/x³ − 1) satisfies the curve equation. -/
theorem tau_on (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y : Zp (2 * m + 1 + 1)) (hc : cE m x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) :
    cE m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x)))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul (iv m x) ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x)))) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) := by
  have e : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x hx
  unfold cE at hc ⊢
  generalize hi : iv m x = i at e ⊢
  calc (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i i))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i i))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i i))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul i i))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul i i))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul i i))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul i i))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul i i)))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i i)) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i i)))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) (y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) (x)))))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i i))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul i x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i i) ((ring (2 * m + 1 + 1)).mul i i))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul i x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) := by lib_ring
    _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul i i))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul i i))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul i i))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul i i))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul i i))))) := by rw [hc, e]; lib_ring

end G4Trans

#print axioms G4Trans.tau_on
