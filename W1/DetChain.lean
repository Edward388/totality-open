/-
  DetChain.lean
  det ≠ 0 gives an injective map, and regular sequences give exact Koszul
  complexes (T21, the algebraic part).

  Lean 4 core only (with FTAChain for nothing beyond the conventions).
  A commutative ring is passed by its operations and laws (`CRing`); a ring
  without zero divisors adds `noZD`. Proofs are hand-written rewriting;
  no omega / simp / ring / decide / norm_num / linarith.

  Proved here:
    add_cancel_left, mul_zero, zero_mul', neg_unique, neg_mul_left, neg_neg',
    add_neg', right_distrib          ring lemmas from the laws
    inj1, inj1'                      1×1: det = a ≠ 0 ⇒ x ↦ a x has trivial kernel, is injective
    adj2_left, adj2_right            2×2: adj(d) · d = det · 1, written out
    inj2                             2×2: det ≠ 0 ⇒ d(x,y) = 0 forces x = y = 0
    koszul1_exact                    length 1: x regular ⇒ H_1 = 0
    koszul2_complex                  length 2: d1 ∘ d2 = 0
    koszul2_H2, koszul2_H1           length 2: (x, y) regular ⇒ H_2 = 0 and H_1 = 0
-/
import W1.FTAChain

namespace DetChain

/-- A commutative ring, given by its operations and laws. -/
structure CRing (R : Type) where
  add : R → R → R
  mul : R → R → R
  neg : R → R
  zero : R
  one : R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section Ring
variable {R : Type} (K : CRing R)

theorem add_zero' (a : R) : K.add a K.zero = a := (K.add_comm a K.zero).trans (K.zero_add a)

theorem add_cancel_left (a b c : R) (h : K.add a b = K.add a c) : b = c := by
  have e : K.add (K.neg a) (K.add a b) = K.add (K.neg a) (K.add a c) := by rw [h]
  rw [← K.add_assoc, ← K.add_assoc, K.add_comm (K.neg a) a, K.add_neg, K.zero_add, K.zero_add] at e
  exact e

theorem right_distrib (a b c : R) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.distrib, K.mul_comm c a, K.mul_comm c b]

theorem mul_zero (a : R) : K.mul a K.zero = K.zero := by
  apply add_cancel_left K (K.mul a K.zero)
  rw [← K.distrib, K.zero_add, add_zero']

theorem zero_mul' (a : R) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero]

/-- If `u + v = 0` then `u = -v`. -/
theorem neg_unique (u v : R) (h : K.add u v = K.zero) : u = K.neg v := by
  apply add_cancel_left K v
  rw [K.add_comm v u, h, K.add_neg]

theorem neg_mul_left (a b : R) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  apply neg_unique
  rw [← right_distrib, K.add_comm, K.add_neg, zero_mul']

theorem neg_neg' (a : R) : K.neg (K.neg a) = a :=
  (neg_unique K a (K.neg a) (K.add_neg a)).symm

theorem add_neg' (a : R) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

/-- `(u + v) + (w + z) = (u + w) + (v + z)`. -/
theorem add_mid4 (u v w z : R) : K.add (K.add u v) (K.add w z) = K.add (K.add u w) (K.add v z) := by
  rw [K.add_assoc, ← K.add_assoc v w z, K.add_comm v w, K.add_assoc w v z, ← K.add_assoc]

end Ring

/-- No zero divisors. -/
def NoZD {R : Type} (K : CRing R) : Prop := ∀ a b, K.mul a b = K.zero → a = K.zero ∨ b = K.zero

/-! ## 1 × 1 -/

/-- **1×1.** If `a ≠ 0`, then `a x = 0` forces `x = 0`. -/
theorem inj1 {R : Type} (K : CRing R) (hK : NoZD K) (a x : R) (ha : a ≠ K.zero)
    (h : K.mul a x = K.zero) : x = K.zero := by
  cases hK a x h with
  | inl h' => exact absurd h' ha
  | inr h' => exact h'

/-- **1×1, injective.** If `a ≠ 0` and `a x = a x'`, then `x = x'`. -/
theorem inj1' {R : Type} (K : CRing R) (hK : NoZD K) (a x x' : R) (ha : a ≠ K.zero)
    (h : K.mul a x = K.mul a x') : x = x' := by
  have e : K.mul a (K.add x (K.neg x')) = K.zero := by
    rw [K.distrib, h, ← K.distrib, K.add_neg, mul_zero]
  have e2 := inj1 K hK a _ ha e
  have e3 := neg_unique K x (K.neg x') e2
  rw [e3, neg_neg']

/-! ## 2 × 2 -/

/-- `det [[a, b], [c, e]] = a e - b c`. -/
def det2 {R : Type} (K : CRing R) (a b c e : R) : R := K.add (K.mul a e) (K.neg (K.mul b c))

/-- First row of `adj(d) · d`: `e (a x + b y) - b (c x + e y) = det · x`. -/
theorem adj2_left {R : Type} (K : CRing R) (a b c e x y : R) :
    K.add (K.mul e (K.add (K.mul a x) (K.mul b y))) (K.mul (K.neg b) (K.add (K.mul c x) (K.mul e y)))
      = K.mul (det2 K a b c e) x := by
  show _ = K.mul (K.add (K.mul a e) (K.neg (K.mul b c))) x
  rw [K.distrib, K.distrib, neg_mul_left, neg_mul_left, ← K.mul_assoc e a x, ← K.mul_assoc e b y,
    ← K.mul_assoc b c x, ← K.mul_assoc b e y, add_mid4, K.mul_comm e b, K.add_neg, add_zero',
    right_distrib, neg_mul_left, K.mul_comm e a]

/-- Second row of `adj(d) · d`: `-c (a x + b y) + a (c x + e y) = det · y`. -/
theorem adj2_right {R : Type} (K : CRing R) (a b c e x y : R) :
    K.add (K.mul (K.neg c) (K.add (K.mul a x) (K.mul b y))) (K.mul a (K.add (K.mul c x) (K.mul e y)))
      = K.mul (det2 K a b c e) y := by
  show _ = K.mul (K.add (K.mul a e) (K.neg (K.mul b c))) y
  rw [K.distrib, K.distrib, neg_mul_left, neg_mul_left, ← K.mul_assoc c a x, ← K.mul_assoc c b y,
    ← K.mul_assoc a c x, ← K.mul_assoc a e y, add_mid4, K.mul_comm c a, add_neg', K.zero_add,
    right_distrib, neg_mul_left, K.mul_comm c b]
  exact K.add_comm _ _

/-- **2×2.** Over a commutative ring without zero divisors, if `det d ≠ 0`
    then `d (x, y) = 0` forces `x = y = 0`: the map is injective. -/
theorem inj2 {R : Type} (K : CRing R) (hK : NoZD K) (a b c e x y : R)
    (hdet : det2 K a b c e ≠ K.zero)
    (h1 : K.add (K.mul a x) (K.mul b y) = K.zero) (h2 : K.add (K.mul c x) (K.mul e y) = K.zero) :
    x = K.zero ∧ y = K.zero := by
  have ex := adj2_left K a b c e x y
  have ey := adj2_right K a b c e x y
  rw [h1, h2, mul_zero, mul_zero, K.zero_add] at ex
  rw [h1, h2, mul_zero, mul_zero, K.zero_add] at ey
  exact ⟨inj1 K hK _ x hdet ex.symm, inj1 K hK _ y hdet ey.symm⟩

/-! ## Koszul complexes -/

/-- `x` is a non-zero-divisor. -/
def Regular1 {R : Type} (K : CRing R) (x : R) : Prop := ∀ r, K.mul r x = K.zero → r = K.zero

/-- **Length 1.** `0 → R --x--> R → 0`: if `x` is regular, `H_1 = ker(x) = 0`. -/
theorem koszul1_exact {R : Type} (K : CRing R) (x : R) (hx : Regular1 K x) (r : R)
    (h : K.mul r x = K.zero) : r = K.zero := hx r h

/-- `(x, y)` is a regular sequence: `x` regular, and `y` regular on `R/(x)`. -/
def Regular2 {R : Type} (K : CRing R) (x y : R) : Prop :=
  Regular1 K x ∧ ∀ b c, K.mul b y = K.mul c x → ∃ r, b = K.mul r x

/-- `d1 (a, b) = a x + b y`. -/
def d1 {R : Type} (K : CRing R) (x y : R) (p : R × R) : R := K.add (K.mul p.1 x) (K.mul p.2 y)

/-- `d2 r = (-(r y), r x)`. -/
def d2 {R : Type} (K : CRing R) (x y : R) (r : R) : R × R := (K.neg (K.mul r y), K.mul r x)

/-- **It is a complex**: `d1 ∘ d2 = 0`. -/
theorem koszul2_complex {R : Type} (K : CRing R) (x y r : R) : d1 K x y (d2 K x y r) = K.zero := by
  show K.add (K.mul (K.neg (K.mul r y)) x) (K.mul (K.mul r x) y) = K.zero
  rw [neg_mul_left, K.mul_assoc, K.mul_comm y x, ← K.mul_assoc, add_neg']

/-- **Length 2, H_2 = 0**: `d2 r = 0` forces `r = 0`. -/
theorem koszul2_H2 {R : Type} (K : CRing R) (x y : R) (hreg : Regular2 K x y) (r : R)
    (h : d2 K x y r = (K.zero, K.zero)) : r = K.zero :=
  hreg.1 r (congrArg Prod.snd h)

/-- **Length 2, H_1 = 0**: every `(a, b)` with `a x + b y = 0` is `d2 r` for some `r`. -/
theorem koszul2_H1 {R : Type} (K : CRing R) (x y : R) (hreg : Regular2 K x y) (a b : R)
    (h : d1 K x y (a, b) = K.zero) : ∃ r, (a, b) = d2 K x y r := by
  have h' : K.add (K.mul a x) (K.mul b y) = K.zero := h
  have hb : K.mul b y = K.mul (K.neg a) x := by
    rw [neg_mul_left]
    exact neg_unique K _ _ ((K.add_comm _ _).trans h')
  obtain ⟨r, hr⟩ := hreg.2 b (K.neg a) hb
  refine ⟨r, ?_⟩
  -- a x + (r x) y = 0, so (a + r y) x = 0, so a = -(r y)
  have e1 : K.mul (K.add a (K.mul r y)) x = K.zero := by
    rw [right_distrib, K.mul_assoc, K.mul_comm y x, ← K.mul_assoc, ← hr]
    exact h'
  have e2 := hreg.1 _ e1
  have e3 : a = K.neg (K.mul r y) := neg_unique K _ _ e2
  show (a, b) = (K.neg (K.mul r y), K.mul r x)
  rw [e3, hr]

end DetChain

#print axioms DetChain.add_zero'
#print axioms DetChain.add_cancel_left
#print axioms DetChain.right_distrib
#print axioms DetChain.mul_zero
#print axioms DetChain.zero_mul'
#print axioms DetChain.neg_unique
#print axioms DetChain.neg_mul_left
#print axioms DetChain.neg_neg'
#print axioms DetChain.add_neg'
#print axioms DetChain.add_mid4
#print axioms DetChain.inj1
#print axioms DetChain.inj1'
#print axioms DetChain.adj2_left
#print axioms DetChain.adj2_right
#print axioms DetChain.inj2
#print axioms DetChain.koszul1_exact
#print axioms DetChain.koszul2_complex
#print axioms DetChain.koszul2_H2
#print axioms DetChain.koszul2_H1
