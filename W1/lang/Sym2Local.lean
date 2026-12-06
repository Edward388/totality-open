/-
  lang/Sym2Local — T43, cycle 7 (functoriality, local, unramified): Sym² : GL2 → GL3.

  The L-homomorphism Sym² sends Satake data (α, β) of GL2 to (α², αβ, β²) of GL3. Its Satake polynomial
      Π (1 − λ X) over λ ∈ {α², αβ, β²}  =  1 − (t² − d) X + d (t² − d) X² − d³ X³,   t = α + β, d = αβ,
  depends only on (t, d) = (a(p), p^(k−1)χ(p)) — the GL2 eigen-system at p (GL2Local). With
  GLnLocal.conv_unique the GL3 eigen-system of the lift at p is therefore determined by that of π:
    cf3_k            cf [a, b, c] = 1, −(a + b + c), ab + ac + bc, −abc, 0, 0, …
    sym2_poly        cf [α², αβ, β²] = 1, −(t² − d), d(t² − d), −d³, 0, …
    sym2_lift        the lifted Hecke eigen-system h_k(α², αβ, β²) is the unique solution of
                     conv (c_lift(t, d)) h = δ  — local Sym² functoriality at unramified p
  Checked first on 200 random integer pairs (α, β).

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.GLnLocal

namespace Sym2Local

open GLnLocal

variable {R : Type} (K : DetChain.CRing R)

def neg' (x : R) : R := K.neg x

theorem neg_zero' : K.neg K.zero = K.zero := (DetChain.neg_unique K _ _ (K.zero_add K.zero)).symm

theorem neg_add_distrib (x y : R) : K.neg (K.add x y) = K.add (K.neg x) (K.neg y) := by
  apply (DetChain.neg_unique K _ _ _).symm
  rw [DetChain.add_mid4, DetChain.add_neg', DetChain.add_neg', K.zero_add]

theorem neg_mul_neg (x y : R) : K.mul (K.neg x) (K.neg y) = K.mul x y := by
  rw [DetChain.neg_mul_left, K.mul_comm x, DetChain.neg_mul_left, DetChain.neg_neg', K.mul_comm]

theorem mul_neg' (x y : R) : K.mul x (K.neg y) = K.neg (K.mul x y) := by
  rw [K.mul_comm, DetChain.neg_mul_left, K.mul_comm]

/-- `cf [a, b, c]` in closed form. -/
theorem cf3_0 (a b c : R) : cf K [a, b, c] 0 = K.one := rfl

theorem cf3_1 (a b c : R) : cf K [a, b, c] 1 = K.neg (K.add (K.add a b) c) := by
  show K.add (K.add (K.add K.zero (K.neg (K.mul c K.one))) (K.neg (K.mul b K.one))) (K.neg (K.mul a K.one)) = _
  rw [K.mul_comm c, K.mul_comm b, K.mul_comm a, K.one_mul, K.one_mul, K.one_mul, K.zero_add,
    neg_add_distrib, neg_add_distrib, K.add_comm (K.neg c) (K.neg b), K.add_assoc, K.add_comm]
  rw [K.add_comm (K.neg c) (K.neg a)]
  rw [K.add_assoc, K.add_comm (K.neg c) (K.neg b), ← K.add_assoc]

theorem cf3_2 (a b c : R) : cf K [a, b, c] 2 = K.add (K.add (K.mul a b) (K.mul a c)) (K.mul b c) := by
  show K.add (K.add (K.add K.zero (K.neg (K.mul c K.zero)))
      (K.neg (K.mul b (K.add K.zero (K.neg (K.mul c K.one))))))
      (K.neg (K.mul a (K.add (K.add K.zero (K.neg (K.mul c K.one))) (K.neg (K.mul b K.one))))) = _
  rw [DetChain.mul_zero, neg_zero', K.zero_add, K.zero_add, K.mul_comm c K.one, K.mul_comm b K.one,
    K.one_mul, K.one_mul, K.zero_add, mul_neg', DetChain.neg_neg', K.distrib, mul_neg', mul_neg',
    neg_add_distrib, DetChain.neg_neg', DetChain.neg_neg']
  rw [K.add_comm (K.mul a c) (K.mul a b), K.add_comm (K.mul b c), K.add_assoc]

theorem cf3_3 (a b c : R) : cf K [a, b, c] 3 = K.neg (K.mul (K.mul a b) c) := by
  show K.add (K.add (K.add K.zero (K.neg (K.mul c K.zero)))
      (K.neg (K.mul b (K.add K.zero (K.neg (K.mul c K.zero))))))
      (K.neg (K.mul a (K.add (K.add K.zero (K.neg (K.mul c K.zero)))
        (K.neg (K.mul b (K.add K.zero (K.neg (K.mul c K.one)))))))) = _
  rw [DetChain.mul_zero, neg_zero', K.zero_add, DetChain.mul_zero, neg_zero', K.zero_add, K.zero_add,
    K.mul_comm c K.one, K.one_mul, K.zero_add, mul_neg', DetChain.neg_neg', K.zero_add, K.mul_assoc]
  rw [mul_neg' K b c, mul_neg' K a]

theorem cf3_high (a b c : R) (k : Nat) : cf K [a, b, c] (k + 4) = K.zero := by
  show K.add (K.add (K.add K.zero (K.neg (K.mul c K.zero)))
      (K.neg (K.mul b (K.add K.zero (K.neg (K.mul c K.zero))))))
      (K.neg (K.mul a (K.add (K.add K.zero (K.neg (K.mul c K.zero)))
        (K.neg (K.mul b (K.add K.zero (K.neg (K.mul c K.zero)))))))) = K.zero
  rw [DetChain.mul_zero, neg_zero', K.zero_add, DetChain.mul_zero, neg_zero', K.zero_add,
    DetChain.mul_zero, neg_zero', K.zero_add]

/-- `t·t − d = α² + αβ + β²` for `t = α + β`, `d = αβ`. -/
theorem tt_sub (α β : R) :
    K.add (K.mul (K.add α β) (K.add α β)) (K.neg (K.mul α β))
      = K.add (K.add (K.mul α α) (K.mul α β)) (K.mul β β) := by
  rw [DetChain.right_distrib, K.distrib, K.distrib, K.mul_comm β α, K.add_assoc,
    K.add_assoc (K.mul α β) (K.mul β β) (K.neg (K.mul α β)), K.add_comm (K.mul β β) (K.neg (K.mul α β)),
    ← K.add_assoc (K.mul α β) (K.neg (K.mul α β)), K.add_neg, K.zero_add]

/-- The Sym² Satake polynomial in terms of `(t, d)`. -/
def cLift (t d : R) : Nat → R
  | 0 => K.one
  | 1 => K.neg (K.add (K.mul t t) (K.neg d))
  | 2 => K.mul d (K.add (K.mul t t) (K.neg d))
  | 3 => K.neg (K.mul (K.mul d d) d)
  | _ + 4 => K.zero

/-- **The lift's Satake polynomial depends only on (t, d).** -/
theorem sym2_poly (α β : R) : ∀ k,
    cf K [K.mul α α, K.mul α β, K.mul β β] k = cLift K (K.add α β) (K.mul α β) k
  | 0 => rfl
  | 1 => by
    rw [cf3_1]
    show _ = K.neg (K.add (K.mul (K.add α β) (K.add α β)) (K.neg (K.mul α β)))
    rw [tt_sub]
  | 2 => by
    rw [cf3_2]
    show _ = K.mul (K.mul α β) (K.add (K.mul (K.add α β) (K.add α β)) (K.neg (K.mul α β)))
    rw [tt_sub, K.distrib, K.distrib]
    -- α²·αβ + α²·β² + αβ·β²  =  αβ·α² + αβ·αβ + αβ·β²
    have e1 : K.mul (K.mul α α) (K.mul α β) = K.mul (K.mul α β) (K.mul α α) := K.mul_comm _ _
    have e2 : K.mul (K.mul α α) (K.mul β β) = K.mul (K.mul α β) (K.mul α β) := by
      rw [K.mul_assoc, ← K.mul_assoc α β β, K.mul_comm (K.mul α β) β, ← K.mul_assoc, ← K.mul_assoc,
        K.mul_assoc (K.mul α β)]
    rw [e1, e2]
  | 3 => by
    rw [cf3_3]
    show _ = K.neg (K.mul (K.mul (K.mul α β) (K.mul α β)) (K.mul α β))
    have e : K.mul (K.mul (K.mul α α) (K.mul α β)) (K.mul β β)
        = K.mul (K.mul (K.mul α β) (K.mul α β)) (K.mul α β) := by
      rw [K.mul_assoc (K.mul α α) (K.mul α β), K.mul_comm (K.mul α β) (K.mul β β), ← K.mul_assoc (K.mul α α)]
      have e2 : K.mul (K.mul α α) (K.mul β β) = K.mul (K.mul α β) (K.mul α β) := by
        rw [K.mul_assoc, ← K.mul_assoc α β β, K.mul_comm (K.mul α β) β, ← K.mul_assoc, ← K.mul_assoc,
          K.mul_assoc (K.mul α β)]
      rw [e2]
    rw [e]
  | k + 4 => cf3_high K _ _ _ k

/-- **Local Sym² functoriality.** The lifted GL3 eigen-system at `p`, `h_k(α², αβ, β²)`, is the unique
    solution of `conv (cLift t d) h = δ`; so it is a function of the GL2 data `(t, d)` at `p`. -/
theorem sym2_lift (α β : R) (g : Nat → R)
    (hg : ∀ k, conv K (cLift K (K.add α β) (K.mul α β)) g k = delta K k) :
    ∀ k, hk K [K.mul α α, K.mul α β, K.mul β β] k = g k := fun k =>
  conv_unique K (cLift K (K.add α β) (K.mul α β)) _ g rfl
    (fun j => (conv_ext_left K _ _ _ (fun i => (sym2_poly K α β i).symm) j).trans
      (conv_cf_hk K [K.mul α α, K.mul α β, K.mul β β] j)) hg k k (Nat.le_refl k)

end Sym2Local

#print axioms Sym2Local.neg_zero'
#print axioms Sym2Local.neg_add_distrib
#print axioms Sym2Local.neg_mul_neg
#print axioms Sym2Local.mul_neg'
#print axioms Sym2Local.cf3_0
#print axioms Sym2Local.cf3_1
#print axioms Sym2Local.cf3_2
#print axioms Sym2Local.cf3_3
#print axioms Sym2Local.cf3_high
#print axioms Sym2Local.tt_sub
#print axioms Sym2Local.sym2_poly
#print axioms Sym2Local.sym2_lift
