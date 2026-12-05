/-
  lib/OField.lean — T46 공용 라이브러리, 주기 22: 순서체 도구 (나눗셈 + 순서).

  NS_LOG 가 여러 번 "needs division and a field ordering" 으로 미룬 단계들. 양수 원뿔 P : LibCS.Pos K 위에
    OF K P        inv, x ≠ 0 ⇒ x·x⁻¹ = 1, 전순서 (nn x ∨ nn (−x)), 반대칭 (nn x ∧ nn (−x) ⇒ x = 0)
  를 얹어:
    nn_one, nn_castN                         1 ≥ 0, n·1 ≥ 0              (원뿔만으로)
    bernoulli                                1 + x ≥ 0 ⇒ (1 + x)^n ≥ 1 + n·x   (원뿔만으로)
    le_total                                 x ≤ y ∨ y ≤ x
    nn_inv                                   x ≥ 0, x ≠ 0 ⇒ x⁻¹ ≥ 0
    young                                    ε > 0 (ε ≥ 0, ε ≠ 0) ⇒ 2ab ≤ ε a² + b²/ε
    discriminant                             a > 0, ∀ t, a t² + 2 b t + c ≥ 0 ⇒ b² ≤ a c
  순서는 LibGron.le (le x y = nn (y − x)). 환 계산은 lib_ring.

  Lean 4 코어, 손증명, 공리 없음.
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

/-! ## 원뿔만으로 -/

theorem nn_one : P.nn K.one := by
  have := P.nn_sq K.one
  rw [show K.mul K.one K.one = K.one by lib_ring] at this; exact this

theorem nn_castN : ∀ n, P.nn (castN K n)
  | 0 => P.nn_zero
  | n + 1 => P.nn_add _ _ (nn_one K P) (nn_castN n)

/-- **베르누이.** 1 + x ≥ 0 ⇒ (1 + x)^n ≥ 1 + n x. -/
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

/-! ## 순서체 -/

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

/-- **영과 함께 쓰는 영의 부등식.** ε ≥ 0, ε ≠ 0 ⇒ ε a² + b²/ε − 2ab ≥ 0. -/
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

/-- **판별식.** a ≥ 0, a ≠ 0, 모든 t 에서 a t² + 2 b t + c ≥ 0 ⇒ a c − b² ≥ 0. -/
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
