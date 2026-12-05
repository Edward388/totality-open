/-
  lib/IntOrder.lean — T46 공용 라이브러리, 주기 62: 정수의 순서를 양수 원뿔로 (공리 없이).

    intPos : LibCS.Pos intR          nn x := ∃ n, x = ofNat n
    int_total, int_antisymm          x ≥ 0 ∨ −x ≥ 0;  x ≥ 0, −x ≥ 0 ⇒ x = 0
    le_iff_core                      코어 a ≤ b  ↔  LibGron.le intR intPos a b
  그래서 코어 정수 부등식에 lib 의 원뿔 정리 (코시–슈바르츠, 체비쇼프, 그뢴월, 베르누이 …) 를 그대로 쓸 수 있다.
  (코어 Int.le 보조정리 대부분은 propext 라, 여기서는 Int.NonNeg 의 정의만 쓴다.)

  Lean 4 코어, 손증명, 공리 없음.
-/
import W3.lib.OField
import W3.lib.IntRing

namespace LibIntOrder
open DetChain LibRing LibInt LibCS LibGron

theorem nn_ofNat_mul (a b : Nat) : Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := rfl

/-- x·x ≥ 0. -/
theorem sq_nonneg' : ∀ x : Int, ∃ n, intR.mul x x = Int.ofNat n
  | .ofNat a => ⟨a * a, rfl⟩
  | .negSucc a => ⟨(a + 1) * (a + 1), rfl⟩

def intPos : Pos intR where
  nn x := ∃ n, x = Int.ofNat n
  nn_sq x := let ⟨n, h⟩ := sq_nonneg' x; ⟨n, h⟩
  nn_add a b := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by rw [hm, hn]; rfl⟩
  nn_mul a b := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m * n, by rw [hm, hn]; rfl⟩
  nn_zero := ⟨0, rfl⟩

theorem int_total (x : Int) : intPos.nn x ∨ intPos.nn (intR.neg x) := by
  cases x with
  | ofNat n => exact Or.inl ⟨n, rfl⟩
  | negSucc n => exact Or.inr ⟨n + 1, rfl⟩

theorem int_antisymm (x : Int) (h1 : intPos.nn x) (h2 : intPos.nn (intR.neg x)) : x = 0 := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  rw [hm] at hn
  cases m with
  | zero => rw [hm]; rfl
  | succ m =>
    have : Int.negSucc m = Int.ofNat n := hn
    exact Int.noConfusion this

theorem nonneg_ofNat {x : Int} (h : Int.NonNeg x) : ∃ n, x = Int.ofNat n := by
  cases h with
  | mk n => exact ⟨n, rfl⟩

/-- **코어 ≤ 와 같다.** -/
theorem le_iff_core (a b : Int) : a ≤ b ↔ le intR intPos a b := by
  constructor
  · intro h
    have h' : Int.NonNeg (b - a) := h
    exact nonneg_ofNat h'
  · intro ⟨n, hn⟩
    show Int.NonNeg (b - a)
    have e : b - a = Int.ofNat n := hn
    rw [e]; exact Int.NonNeg.mk n

/-- 시험: 코어 부등식에 원뿔 정리를 쓴다 — 2ab ≤ a² + b². (rw [le_iff_core] 는 propext 를 끌어오니 .2 로 쓴다.) -/
theorem amgm_int (a b : Int) : 2 * (a * b) ≤ a * a + b * b :=
  (le_iff_core _ _).2 (amgm2 intR intPos a b)

end LibIntOrder

#print axioms LibIntOrder.int_total
#print axioms LibIntOrder.int_antisymm
#print axioms LibIntOrder.le_iff_core
#print axioms LibIntOrder.amgm_int
