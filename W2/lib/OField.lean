/-
  lib/OField.lean — T46 shared library, cycle 22: ordered-field tools (division + order).

  The steps NS_LOG postponed several times as "needs division and a field ordering". On a positive cone P : LibCS.Pos K
    OF K P        inv, x ≠ 0 ⇒ x·x⁻¹ = 1, total order (nn x ∨ nn (−x)), antisymmetry (nn x ∧ nn (−x) ⇒ x = 0)
  is added, giving:
    nn_one, nn_castN                         1 ≥ 0, n·1 ≥ 0              (from the cone alone)
    bernoulli                                1 + x ≥ 0 ⇒ (1 + x)^n ≥ 1 + n·x   (from the cone alone)
    le_total                                 x ≤ y ∨ y ≤ x
    nn_inv                                   x ≥ 0, x ≠ 0 ⇒ x⁻¹ ≥ 0
    young                                    ε > 0 (ε ≥ 0, ε ≠ 0) ⇒ 2ab ≤ ε a² + b²/ε
    discriminant                             a > 0, ∀ t, a t² + 2 b t + c ≥ 0 ⇒ b² ≤ a c
  The order is LibGron.le (le x y = nn (y − x)). Ring computations by lib_ring.

  Lean 4 core, hand proofs, no axioms.
-/
import W2.lib.Gronwall

namespace LibOF
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (P : Pos K)

structure OF where
  inv : R → R
  mul_inv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one
  total : ∀ x, P.nn x ∨ P.nn (K.neg x)
  antisymm : ∀ x, P.nn x → P.nn (K.neg x) → x = K.zero

/-! ## From the cone alone -/

theorem nn_one : P.nn K.one := by
  have := P.nn_sq K.one
  rw [show K.mul K.one K.one = K.one by lib_ring] at this; exact this

theorem nn_castN : ∀ n, P.nn (castN K n)
  | 0 => P.nn_zero
  | n + 1 => P.nn_add _ _ (nn_one K P) (nn_castN n)

/-- **Bernoulli.** 1 + x ≥ 0 ⇒ (1 + x)^n ≥ 1 + n x. -/
theorem bernoulli (x : R) (hx : P.nn (K.add K.one x)) : ∀ n,
    le K P (K.add K.one (K.mul (castN K n) x)) (pw K (K.add K.one x) n)
  | 0 => by
    unfold le
    rw [show sub K (pw K (K.add K.one x) 0) (K.add K.one (K.mul (castN K 0) x)) = K.zero by
      show sub K K.one (K.add K.one (K.mul K.zero x)) = K.zero; lib_ring]
    exact P.nn_zero
  | n + 1 => by
    have ih := bernoulli x hx n
    unfold le at ih ⊢
    -- (1+x)^(n+1) − 1 − (n+1)x = (1+x)·[(1+x)^n − 1 − n x] + n x²
    have e : sub K (pw K (K.add K.one x) (n + 1)) (K.add K.one (K.mul (castN K (n + 1)) x))
        = K.add (K.mul (K.add K.one x) (sub K (pw K (K.add K.one x) n) (K.add K.one (K.mul (castN K n) x))))
            (K.mul (castN K n) (K.mul x x)) := by
      show sub K (K.mul (pw K (K.add K.one x) n) (K.add K.one x)) (K.add K.one (K.mul (K.add K.one (castN K n)) x)) = _
      lib_ring
    rw [e]
    exact P.nn_add _ _ (P.nn_mul _ _ hx ih) (P.nn_mul _ _ (nn_castN K P n) (P.nn_sq x))

/-! ## Ordered fields -/

variable (F : OF K P)
include F

theorem le_total (x y : R) : le K P x y ∨ le K P y x := by
  unfold le
  cases F.total (sub K y x) with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (by rw [show sub K x y = K.neg (sub K y x) by lib_ring]; exact h)

theorem nn_inv (x : R) (hx : P.nn x) (h0 : x ≠ K.zero) : P.nn (F.inv x) := by
  have e : F.inv x = K.mul x (K.mul (F.inv x) (F.inv x)) := by
    calc F.inv x = K.mul (K.mul x (F.inv x)) (F.inv x) := by rw [F.mul_inv x h0]; lib_ring
      _ = _ := by lib_ring
  rw [e]; exact P.nn_mul _ _ hx (P.nn_sq _)

/-- **Young's inequality with ε.** ε ≥ 0, ε ≠ 0 ⇒ ε a² + b²/ε − 2ab ≥ 0. -/
theorem young (ε a b : R) (hε : P.nn ε) (h0 : ε ≠ K.zero) :
    le K P (K.mul (castZ K 2) (K.mul a b)) (K.add (K.mul ε (K.mul a a)) (K.mul (K.mul b b) (F.inv ε))) := by
  unfold le
  have hi := F.mul_inv ε h0
  have e : sub K (K.add (K.mul ε (K.mul a a)) (K.mul (K.mul b b) (F.inv ε))) (K.mul (castZ K 2) (K.mul a b))
      = K.mul (K.mul (sub K (K.mul ε a) b) (sub K (K.mul ε a) b)) (F.inv ε) := by
    have e2 : K.mul (K.mul (sub K (K.mul ε a) b) (sub K (K.mul ε a) b)) (F.inv ε)
        = K.add (K.mul (K.mul ε (K.mul a a)) (K.mul ε (F.inv ε)))
            (sub K (K.mul (K.mul b b) (F.inv ε)) (K.mul (K.mul (castZ K 2) (K.mul a b)) (K.mul ε (F.inv ε)))) := by
      lib_ring
    rw [e2, hi]; lib_ring
  rw [e]; exact P.nn_mul _ _ (P.nn_sq _) (nn_inv K P F ε hε h0)

/-- **Discriminant.** a ≥ 0, a ≠ 0, a t² + 2 b t + c ≥ 0 for all t ⇒ a c − b² ≥ 0. -/
theorem discriminant (a b c : R) (ha : P.nn a) (h0 : a ≠ K.zero)
    (h : ∀ t, P.nn (K.add (K.add (K.mul a (K.mul t t)) (K.mul (castZ K 2) (K.mul b t))) c)) :
    P.nn (sub K (K.mul a c) (K.mul b b)) := by
  have hi := F.mul_inv a h0
  let t := K.neg (K.mul b (F.inv a))
  have ht := h t
  -- a t² + 2bt + c = c − b²/a  (a a⁻¹ = 1)
  have e1 : K.add (K.add (K.mul a (K.mul t t)) (K.mul (castZ K 2) (K.mul b t))) c
      = sub K c (K.mul (K.mul b b) (F.inv a)) := by
    have e2 : K.add (K.add (K.mul a (K.mul t t)) (K.mul (castZ K 2) (K.mul b t))) c
        = K.add c (sub K (K.mul (K.mul (K.mul b b) (F.inv a)) (K.mul a (F.inv a)))
            (K.mul (castZ K 2) (K.mul (K.mul b b) (F.inv a)))) := by
      show K.add (K.add (K.mul a (K.mul (K.neg (K.mul b (F.inv a))) (K.neg (K.mul b (F.inv a)))))
          (K.mul (castZ K 2) (K.mul b (K.neg (K.mul b (F.inv a)))))) c = _
      lib_ring
    rw [e2, hi]; lib_ring
  rw [e1] at ht
  have e3 : sub K (K.mul a c) (K.mul b b) = K.mul a (sub K c (K.mul (K.mul b b) (F.inv a))) := by
    have e4 : K.mul a (sub K c (K.mul (K.mul b b) (F.inv a))) = sub K (K.mul a c) (K.mul (K.mul b b) (K.mul a (F.inv a))) := by
      lib_ring
    rw [e4, hi]; lib_ring
  rw [e3]; exact P.nn_mul _ _ ha ht

end LibOF

#print axioms LibOF.bernoulli
#print axioms LibOF.le_total
#print axioms LibOF.nn_inv
#print axioms LibOF.young
#print axioms LibOF.discriminant
