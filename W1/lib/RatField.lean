/-
  lib/RatField.lean — T46 shared library, cycle 75: ℚ is an ordered field (no axioms).

    rat_noZD             no zero divisors
    invQ, mul_invQ       x ≠ 0 ⇒ x · x⁻¹ = 1
    ratPos               positive cone (numerator ≥ 0): closed under addition, multiplication, squares, 0
    rat_total, rat_antisymm
    ratOF : LibOF.OF ratR ratPos       — ordered-field tools (zero inequalities, discriminant, Jensen …) directly on ℚ
  (agent3's request for reals: done up to ℚ. Next: Cauchy reals modulo ≈.)

  Lean 4 core only, proofs by hand, no axioms.

  (totality copy: rat_noZD and the inverse cases split Int.ofNat of products, successors and 1 first, for the
  older lib_int of this repository.)
-/
import W1.lib.Rat
import W1.lib.IntOrder
import W1.lib.OField

namespace LibRat
open LibInt LibIntOrder

theorem num_normQ_ofNat (k d : Nat) (hd : 0 < d) : ∃ n, (normQ (Int.ofNat k) d hd).num = Int.ofNat n :=
  ⟨_, rfl⟩

theorem zero_eq (x : Q) (h : x.num = 0) : x = zeroQ := by
  rw [self_norm x]
  apply (normQ_eq_iff _ _ _ _ _ _).2
  rw [h]; lib_int

theorem num_eq_zero_of (x : Q) (h : x = zeroQ) : x.num = 0 := by rw [h]; rfl

/-- (totality copy, for the older lib_int here) Int.ofNat (a + 1) = Int.ofNat a + 1, definitionally. -/
theorem ofNat_succ_split (a : Nat) : Int.ofNat (a + 1) = Int.ofNat a + 1 := rfl

/-- **No zero divisors.** -/
theorem rat_noZD : DetChain.NoZD ratR := by
  intro x y h
  have h' : mulQ x y = zeroQ := h
  rw [self_norm x, self_norm y, mul_nn] at h'
  have e := (normQ_eq_iff _ _ _ _ _ _).1 h'
  have z : x.num * y.num = 0 := by
    have : x.num * y.num * Int.ofNat 1 = 0 * Int.ofNat (x.den * y.den) := e
    calc x.num * y.num = x.num * y.num * Int.ofNat 1 := by (repeat rw [ofNat_mul_split]) <;> (repeat rw [ofNat_one_eq]) <;> (repeat rw [ofNat_succ_split]) <;> lib_int
      _ = 0 * Int.ofNat (x.den * y.den) := this
      _ = 0 := by lib_int
  cases int_noZD _ _ z with
  | inl h1 => exact Or.inl (zero_eq x h1)
  | inr h1 => exact Or.inr (zero_eq y h1)

/-- Inverse. -/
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
    (repeat rw [ofNat_mul_split]) <;> (repeat rw [ofNat_one_eq]) <;> (repeat rw [ofNat_succ_split]) <;> lib_int
  | ⟨.negSucc a, d, dp, r⟩, _ =>
    show mulQ ⟨.negSucc a, d, dp, r⟩ (normQ (-Int.ofNat d) (a + 1) (Nat.succ_le_succ (Nat.zero_le a))) = normQ 1 1 _
    rw [self_norm ⟨.negSucc a, d, dp, r⟩, mul_nn]
    apply (normQ_eq_iff _ _ _ _ _ _).2
    show Int.negSucc a * -Int.ofNat d * Int.ofNat 1 = 1 * (Int.ofNat d * Int.ofNat (a + 1))
    rw [show Int.negSucc a = -(Int.ofNat a + 1) from rfl]
    show -(Int.ofNat a + 1) * -Int.ofNat d * Int.ofNat 1 = 1 * (Int.ofNat d * (Int.ofNat a + 1))
    (repeat rw [ofNat_mul_split]) <;> (repeat rw [ofNat_one_eq]) <;> (repeat rw [ofNat_succ_split]) <;> lib_int

/-! ## Order -/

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
    -- (−x.num)·den' = num'·x.den, the left side is negative, the right side is nonnegative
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

/-- **ℚ is an ordered field.** -/
def ratOF : LibOF.OF ratR ratPos where
  inv := invQ
  mul_inv := mul_invQ
  total := rat_total
  antisymm := rat_antisymm

/-- Test: ordered-field tools on ℚ. -/
theorem ex_one_nn : ratPos.nn ratR.one := LibOF.nn_one ratR ratPos

end LibRat

#print axioms LibRat.ofNat_succ_split
#print axioms LibRat.rat_noZD
#print axioms LibRat.mul_invQ
#print axioms LibRat.ratPos
#print axioms LibRat.ratOF
#print axioms LibRat.ex_one_nn
