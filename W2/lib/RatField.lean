/-
  lib/RatField.lean — T46 공용 라이브러리, 주기 75: ℚ 는 순서체 (공리 없음).

    rat_noZD             영인자 없음
    invQ, mul_invQ       x ≠ 0 ⇒ x · x⁻¹ = 1
    ratPos               양수 원뿔 (분자 ≥ 0): 덧셈·곱셈·제곱·0 에 닫힘
    rat_total, rat_antisymm
    ratOF : LibOF.OF ratR ratPos       — 순서체 도구 (영 부등식, 판별식, 옌센 …) 를 ℚ 에서 바로
  (agent3 의 실수 요청: ℚ 까지 끝. 다음은 코시 실수를 ≈ 위에서.)

  Lean 4 코어, 손증명, 공리 없음.
-/
import W2.lib.Rat
import W2.lib.IntOrder
import W2.lib.OField

namespace LibRat
open LibInt LibIntOrder

theorem num_normQ_ofNat (k d : Nat) (hd : 0 < d) : ∃ n, (normQ (Int.ofNat k) d hd).num = Int.ofNat n :=
  ⟨_, rfl⟩

theorem zero_eq (x : Q) (h : x.num = 0) : x = zeroQ := by
  rw [self_norm x]
  apply (normQ_eq_iff _ _ _ _ _ _).2
  rw [h]; lib_int

theorem num_eq_zero_of (x : Q) (h : x = zeroQ) : x.num = 0 := by rw [h]; rfl

/-- **영인자 없음.** -/
theorem rat_noZD : DetChain.NoZD ratR := by
  intro x y h
  have h' : mulQ x y = zeroQ := h
  rw [self_norm x, self_norm y, mul_nn] at h'
  have e := (normQ_eq_iff _ _ _ _ _ _).1 h'
  have z : x.num * y.num = 0 := by
    have : x.num * y.num * Int.ofNat 1 = 0 * Int.ofNat (x.den * y.den) := e
    calc x.num * y.num = x.num * y.num * Int.ofNat 1 := by lib_int
      _ = 0 * Int.ofNat (x.den * y.den) := this
      _ = 0 := by lib_int
  cases int_noZD _ _ z with
  | inl h1 => exact Or.inl (zero_eq x h1)
  | inr h1 => exact Or.inr (zero_eq y h1)

/-- 역원. -/
def invQ (x : Q) : Q :=
  match x with
  | ⟨.ofNat 0, _, _, _⟩ => zeroQ
  | ⟨.ofNat (a + 1), d, _, _⟩ => normQ (Int.ofNat d) (a + 1) (Nat.succ_le_succ (Nat.zero_le a))
  | ⟨.negSucc a, d, _, _⟩ => normQ (-Int.ofNat d) (a + 1) (Nat.succ_le_succ (Nat.zero_le a))

/-- **x ≠ 0 ⇒ x x⁻¹ = 1.** -/
theorem mul_invQ (x : Q) (hx : x ≠ zeroQ) : mulQ x (invQ x) = oneQ := by
  match x, hx with
  | ⟨.ofNat 0, d, dp, r⟩, hx => exact absurd (zero_eq _ rfl) hx
  | ⟨.ofNat (a + 1), d, dp, r⟩, _ =>
    show mulQ ⟨.ofNat (a + 1), d, dp, r⟩ (normQ (Int.ofNat d) (a + 1) (Nat.succ_le_succ (Nat.zero_le a))) = normQ 1 1 _
    rw [self_norm ⟨.ofNat (a + 1), d, dp, r⟩, mul_nn]
    apply (normQ_eq_iff _ _ _ _ _ _).2
    show Int.ofNat (a + 1) * Int.ofNat d * Int.ofNat 1 = 1 * (Int.ofNat d * Int.ofNat (a + 1))
    lib_int
  | ⟨.negSucc a, d, dp, r⟩, _ =>
    show mulQ ⟨.negSucc a, d, dp, r⟩ (normQ (-Int.ofNat d) (a + 1) (Nat.succ_le_succ (Nat.zero_le a))) = normQ 1 1 _
    rw [self_norm ⟨.negSucc a, d, dp, r⟩, mul_nn]
    apply (normQ_eq_iff _ _ _ _ _ _).2
    show Int.negSucc a * -Int.ofNat d * Int.ofNat 1 = 1 * (Int.ofNat d * Int.ofNat (a + 1))
    rw [show Int.negSucc a = -(Int.ofNat a + 1) from rfl]
    show -(Int.ofNat a + 1) * -Int.ofNat d * Int.ofNat 1 = 1 * (Int.ofNat d * (Int.ofNat a + 1))
    lib_int

/-! ## 순서 -/

def NN (x : Q) : Prop := ∃ n, x.num = Int.ofNat n

theorem nn_normQ {n : Int} {d : Nat} (hd : 0 < d) (h : ∃ k, n = Int.ofNat k) : NN (normQ n d hd) := by
  obtain ⟨k, rfl⟩ := h
  exact num_normQ_ofNat k d hd

def ratPos : LibCS.Pos ratR where
  nn := NN
  nn_sq x := by
    show NN (mulQ x x)
    rw [self_norm x, mul_nn]
    obtain ⟨n, hn⟩ := sq_nonneg' x.num
    exact nn_normQ _ ⟨n, hn⟩
  nn_add x y hx hy := by
    show NN (addQ x y)
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    rw [self_norm x, self_norm y, add_nn]
    exact nn_normQ _ ⟨a * y.den + b * x.den, by rw [ha, hb]; rfl⟩
  nn_mul x y hx hy := by
    show NN (mulQ x y)
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    rw [self_norm x, self_norm y, mul_nn]
    exact nn_normQ _ ⟨a * b, by rw [ha, hb]; rfl⟩
  nn_zero := ⟨_, rfl⟩

theorem rat_total (x : Q) : ratPos.nn x ∨ ratPos.nn (ratR.neg x) := by
  show NN x ∨ NN (negQ x)
  cases h : x.num with
  | ofNat n => exact Or.inl ⟨n, h⟩
  | negSucc n =>
    right
    rw [self_norm x, neg_n]
    exact nn_normQ _ ⟨n + 1, by rw [h]; rfl⟩

theorem rat_antisymm (x : Q) (h1 : ratPos.nn x) (h2 : ratPos.nn (ratR.neg x)) : x = ratR.zero := by
  obtain ⟨n, hn⟩ := h1
  show x = zeroQ
  cases n with
  | zero => exact zero_eq x hn
  | succ k =>
    exfalso
    obtain ⟨m, hm⟩ := h2
    -- (−x.num)·den' = num'·x.den, 왼쪽은 음수, 오른쪽은 음이 아님
    have c := normQ_cross (-x.num) x.den x.den_pos
    have hm' : (normQ (-x.num) x.den x.den_pos).num = Int.ofNat m := hm
    rw [hm', hn] at c
    have dp := (normQ (-Int.ofNat (k + 1)) x.den x.den_pos).den_pos
    revert c dp
    generalize (normQ (-Int.ofNat (k + 1)) x.den x.den_pos).den = d'
    intro c dp
    cases d' with
    | zero => exact Nat.lt_irrefl 0 dp
    | succ j =>
      have l : -Int.ofNat (k + 1) * Int.ofNat (j + 1) = Int.negSucc ((k + 1) * j + k) := rfl
      have r : Int.ofNat m * Int.ofNat x.den = Int.ofNat (m * x.den) := rfl
      rw [l, r] at c
      exact Int.noConfusion c

/-- **ℚ 는 순서체.** -/
def ratOF : LibOF.OF ratR ratPos where
  inv := invQ
  mul_inv := mul_invQ
  total := rat_total
  antisymm := rat_antisymm

/-- 시험: 순서체 도구를 ℚ 에. -/
theorem ex_one_nn : ratPos.nn ratR.one := LibOF.nn_one ratR ratPos

end LibRat

#print axioms LibRat.rat_noZD
#print axioms LibRat.mul_invQ
#print axioms LibRat.ratPos
#print axioms LibRat.ratOF
#print axioms LibRat.ex_one_nn
