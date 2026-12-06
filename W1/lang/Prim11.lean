/-
  lang/Prim11 — T48/T50, cycle 649: **the primary class of 121b's Hecke character** in ℤ[θ], θ = (1 + √−11)/2:
  ρ(a + bθ) = a + 6b is the reduction mod √−11 (θ ≡ 6); H11 = {ρ ≡ 1, 3, 4, 5, 9 (mod 11)} (the squares).
  (Numerically π ∈ H11 of norm p gives 2a + b = a_p(121b) for split p < 120.)
    prim11_mul, prim11_cj, unit_pm11, normalize11, unit_one11
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.Cop11
import W1.lang.Sq2Prim8
import W1.lang.W36Mul

namespace Prim11

open FTAChain DetChain LibInt Euc11

def rho (z : Int × Int) : Int := z.1 + 6 * z.2

def Prim11 (z : Int × Int) : Prop := ∃ e : Int, rho z = 11 * e + 1 ∨ rho z = 11 * e + 3 ∨ rho z = 11 * e + 4 ∨ rho z = 11 * e + 5 ∨ rho z = 11 * e + 9

theorem rho_mul (x y : Int × Int) : rho ((Ring11.ring11 LibInt.intR).mul x y) = rho x * rho y + -(33 * (x.2 * y.2)) := by
  show x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2 + x.2 * y.2) + 6 * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2) = (x.1 + 6 * x.2) * (y.1 + 6 * y.2) + -(33 * (x.2 * y.2))
  lib_int

theorem rho_neg (z : Int × Int) : rho (-z.1, -z.2) = -rho z := by
  show -z.1 + 6 * -z.2 = -(z.1 + 6 * z.2); lib_int

theorem prim11_mul_0 (u v e f w : Int) (hx : u = 11 * e + 1) (hy : v = 11 * f + 1 ∨ v = 11 * f + 3 ∨ v = 11 * f + 4 ∨ v = 11 * f + 5 ∨ v = 11 * f + 9) :
    ∃ E : Int, u * v + -(33 * w) = 11 * E + 1 ∨ u * v + -(33 * w) = 11 * E + 3 ∨ u * v + -(33 * w) = 11 * E + 4 ∨ u * v + -(33 * w) = 11 * E + 5 ∨ u * v + -(33 * w) = 11 * E + 9 := by
  rcases hy with hy | hy | hy | hy | hy <;> rw [hx, hy]
  · exact ⟨e + (11) * e * f + f + (-3) * w, (Or.inl (by lib_int))⟩
  · exact ⟨(3) * e + (11) * e * f + f + (-3) * w, (Or.inr (Or.inl (by lib_int)))⟩
  · exact ⟨(4) * e + (11) * e * f + f + (-3) * w, (Or.inr (Or.inr (Or.inl (by lib_int))))⟩
  · exact ⟨(5) * e + (11) * e * f + f + (-3) * w, (Or.inr (Or.inr (Or.inr (Or.inl (by lib_int)))))⟩
  · exact ⟨(9) * e + (11) * e * f + f + (-3) * w, (Or.inr (Or.inr (Or.inr (Or.inr (by lib_int)))))⟩

theorem prim11_mul_1 (u v e f w : Int) (hx : u = 11 * e + 3) (hy : v = 11 * f + 1 ∨ v = 11 * f + 3 ∨ v = 11 * f + 4 ∨ v = 11 * f + 5 ∨ v = 11 * f + 9) :
    ∃ E : Int, u * v + -(33 * w) = 11 * E + 1 ∨ u * v + -(33 * w) = 11 * E + 3 ∨ u * v + -(33 * w) = 11 * E + 4 ∨ u * v + -(33 * w) = 11 * E + 5 ∨ u * v + -(33 * w) = 11 * E + 9 := by
  rcases hy with hy | hy | hy | hy | hy <;> rw [hx, hy]
  · exact ⟨e + (11) * e * f + (3) * f + (-3) * w, (Or.inr (Or.inl (by lib_int)))⟩
  · exact ⟨(3) * e + (11) * e * f + (3) * f + (-3) * w, (Or.inr (Or.inr (Or.inr (Or.inr (by lib_int)))))⟩
  · exact ⟨(1) + (4) * e + (11) * e * f + (3) * f + (-3) * w, (Or.inl (by lib_int))⟩
  · exact ⟨(1) + (5) * e + (11) * e * f + (3) * f + (-3) * w, (Or.inr (Or.inr (Or.inl (by lib_int))))⟩
  · exact ⟨(2) + (9) * e + (11) * e * f + (3) * f + (-3) * w, (Or.inr (Or.inr (Or.inr (Or.inl (by lib_int)))))⟩

theorem prim11_mul_2 (u v e f w : Int) (hx : u = 11 * e + 4) (hy : v = 11 * f + 1 ∨ v = 11 * f + 3 ∨ v = 11 * f + 4 ∨ v = 11 * f + 5 ∨ v = 11 * f + 9) :
    ∃ E : Int, u * v + -(33 * w) = 11 * E + 1 ∨ u * v + -(33 * w) = 11 * E + 3 ∨ u * v + -(33 * w) = 11 * E + 4 ∨ u * v + -(33 * w) = 11 * E + 5 ∨ u * v + -(33 * w) = 11 * E + 9 := by
  rcases hy with hy | hy | hy | hy | hy <;> rw [hx, hy]
  · exact ⟨e + (11) * e * f + (4) * f + (-3) * w, (Or.inr (Or.inr (Or.inl (by lib_int))))⟩
  · exact ⟨(1) + (3) * e + (11) * e * f + (4) * f + (-3) * w, (Or.inl (by lib_int))⟩
  · exact ⟨(1) + (4) * e + (11) * e * f + (4) * f + (-3) * w, (Or.inr (Or.inr (Or.inr (Or.inl (by lib_int)))))⟩
  · exact ⟨(1) + (5) * e + (11) * e * f + (4) * f + (-3) * w, (Or.inr (Or.inr (Or.inr (Or.inr (by lib_int)))))⟩
  · exact ⟨(3) + (9) * e + (11) * e * f + (4) * f + (-3) * w, (Or.inr (Or.inl (by lib_int)))⟩

theorem prim11_mul_3 (u v e f w : Int) (hx : u = 11 * e + 5) (hy : v = 11 * f + 1 ∨ v = 11 * f + 3 ∨ v = 11 * f + 4 ∨ v = 11 * f + 5 ∨ v = 11 * f + 9) :
    ∃ E : Int, u * v + -(33 * w) = 11 * E + 1 ∨ u * v + -(33 * w) = 11 * E + 3 ∨ u * v + -(33 * w) = 11 * E + 4 ∨ u * v + -(33 * w) = 11 * E + 5 ∨ u * v + -(33 * w) = 11 * E + 9 := by
  rcases hy with hy | hy | hy | hy | hy <;> rw [hx, hy]
  · exact ⟨e + (11) * e * f + (5) * f + (-3) * w, (Or.inr (Or.inr (Or.inr (Or.inl (by lib_int)))))⟩
  · exact ⟨(1) + (3) * e + (11) * e * f + (5) * f + (-3) * w, (Or.inr (Or.inr (Or.inl (by lib_int))))⟩
  · exact ⟨(1) + (4) * e + (11) * e * f + (5) * f + (-3) * w, (Or.inr (Or.inr (Or.inr (Or.inr (by lib_int)))))⟩
  · exact ⟨(2) + (5) * e + (11) * e * f + (5) * f + (-3) * w, (Or.inr (Or.inl (by lib_int)))⟩
  · exact ⟨(4) + (9) * e + (11) * e * f + (5) * f + (-3) * w, (Or.inl (by lib_int))⟩

theorem prim11_mul_4 (u v e f w : Int) (hx : u = 11 * e + 9) (hy : v = 11 * f + 1 ∨ v = 11 * f + 3 ∨ v = 11 * f + 4 ∨ v = 11 * f + 5 ∨ v = 11 * f + 9) :
    ∃ E : Int, u * v + -(33 * w) = 11 * E + 1 ∨ u * v + -(33 * w) = 11 * E + 3 ∨ u * v + -(33 * w) = 11 * E + 4 ∨ u * v + -(33 * w) = 11 * E + 5 ∨ u * v + -(33 * w) = 11 * E + 9 := by
  rcases hy with hy | hy | hy | hy | hy <;> rw [hx, hy]
  · exact ⟨e + (11) * e * f + (9) * f + (-3) * w, (Or.inr (Or.inr (Or.inr (Or.inr (by lib_int)))))⟩
  · exact ⟨(2) + (3) * e + (11) * e * f + (9) * f + (-3) * w, (Or.inr (Or.inr (Or.inr (Or.inl (by lib_int)))))⟩
  · exact ⟨(3) + (4) * e + (11) * e * f + (9) * f + (-3) * w, (Or.inr (Or.inl (by lib_int)))⟩
  · exact ⟨(4) + (5) * e + (11) * e * f + (9) * f + (-3) * w, (Or.inl (by lib_int))⟩
  · exact ⟨(7) + (9) * e + (11) * e * f + (9) * f + (-3) * w, (Or.inr (Or.inr (Or.inl (by lib_int))))⟩

theorem prim11_mul (x y : Int × Int) (hx : Prim11 x) (hy : Prim11 y) : Prim11 ((Ring11.ring11 LibInt.intR).mul x y) := by
  obtain ⟨e, hx⟩ := hx
  obtain ⟨f, hy⟩ := hy
  rw [Prim11, rho_mul]
  generalize x.2 * y.2 = w
  rcases hx with hx | hx | hx | hx | hx
  · exact prim11_mul_0 _ _ e f w hx hy
  · exact prim11_mul_1 _ _ e f w hx hy
  · exact prim11_mul_2 _ _ e f w hx hy
  · exact prim11_mul_3 _ _ e f w hx hy
  · exact prim11_mul_4 _ _ e f w hx hy

theorem prim11_cj (z : Int × Int) (hz : Prim11 z) : Prim11 (cj z) := by
  obtain ⟨e, h⟩ := hz
  have hr : rho (cj z) = rho z + -(11 * z.2) := by show z.1 + z.2 + 6 * -z.2 = z.1 + 6 * z.2 + -(11 * z.2); lib_int
  refine ⟨e + -z.2, ?_⟩
  rw [hr]
  rcases h with h | h | h | h | h
  · exact (Or.inl (by rw [h]; lib_int))
  · exact (Or.inr (Or.inl (by rw [h]; lib_int)))
  · exact (Or.inr (Or.inr (Or.inl (by rw [h]; lib_int))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; lib_int)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; lib_int)))))

theorem unit_pm11 (u : Int × Int) (h : en u = 1) : u = (Ring11.ring11 LibInt.intR).one ∨ u = (-1, 0) := by
  have h4 := four_nrm u
  have hn : nrm u = 1 := Int.ofNat.inj (by rw [nrm_cast, h]; rfl)
  rw [hn] at h4
  have hB : Int.natAbs u.2 * Int.natAbs u.2 = 0 := by
    cases hb : Int.natAbs u.2 * Int.natAbs u.2 with
    | zero => rfl
    | succ t => rw [hb, show Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) + 11 * (t + 1) = (Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) + 11 * t + 7) + 4 by lib_nat] at h4
                exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h4))))
  have b0 : u.2 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ hB with | inl e => exact e | inr e => exact e)
  rw [hB] at h4
  have hT : Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) = 2 * 2 := h4.symm
  have hT2 : Int.natAbs (2 * u.1 + u.2) = 2 := by
    match hx : Int.natAbs (2 * u.1 + u.2) with
    | 0 => rw [hx] at hT; exact Nat.noConfusion hT
    | 1 => rw [hx] at hT; exact Nat.noConfusion (Nat.succ.inj hT)
    | 2 => rfl
    | t + 3 => rw [hx, show (t + 3) * (t + 3) = (t * t + 6 * t + 5) + 4 by lib_nat] at hT; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hT))))
  rw [b0] at hT2
  obtain ⟨a, b⟩ := u
  show (a, b) = (1, 0) ∨ (a, b) = (-1, 0)
  have b0' : b = 0 := b0
  rcases EisEuclid.sgn (2 * a + 0) with s | s <;> rw [hT2] at s
  · exact Or.inl (Prod.ext (W36Mul.two_cancel_int a 1 (by rw [show 2 * a = 2 * a + 0 by lib_int, s]; rfl)) b0')
  · exact Or.inr (Prod.ext (W36Mul.two_cancel_int a (-1) (by rw [show 2 * a = 2 * a + 0 by lib_int, s]; rfl)) b0')

theorem neg_mul11 (z : Int × Int) : (Ring11.ring11 LibInt.intR).mul (-1, 0) z = (-z.1, -z.2) :=
  Prod.ext (by show -1 * z.1 + -(0 * z.2 + 0 * z.2 + 0 * z.2) = -z.1; lib_int) (by show -1 * z.2 + 0 * z.1 + 0 * z.2 = -z.2; lib_int)

/-- 11 ∤ N(α) ⇒ ±α ∈ H11. -/
theorem normalize11 (α : Int × Int) (h11 : ∀ k, en α ≠ 11 * k) : ∃ u, en u = 1 ∧ Prim11 ((Ring11.ring11 LibInt.intR).mul u α) := by
  obtain ⟨q, r, hq, hr⟩ := GaussEuclid.rnd (rho α) 10
  have hq' : rho α = 11 * q + r := by rw [hq]; show q * 11 + r = 11 * q + r; lib_int
  have plus : ∀ e, (rho α = 11 * e + 1 ∨ rho α = 11 * e + 3 ∨ rho α = 11 * e + 4 ∨ rho α = 11 * e + 5 ∨ rho α = 11 * e + 9) → ∃ u, en u = 1 ∧ Prim11 ((Ring11.ring11 LibInt.intR).mul u α) :=
    fun e he => ⟨(Ring11.ring11 LibInt.intR).one, rfl, by rw [(Ring11.ring11 LibInt.intR).one_mul]; exact ⟨e, he⟩⟩
  have minus : ∀ e, (-rho α = 11 * e + 1 ∨ -rho α = 11 * e + 3 ∨ -rho α = 11 * e + 4 ∨ -rho α = 11 * e + 5 ∨ -rho α = 11 * e + 9) → ∃ u, en u = 1 ∧ Prim11 ((Ring11.ring11 LibInt.intR).mul u α) :=
    fun e he => ⟨(-1, 0), rfl, by rw [neg_mul11]; exact ⟨e, by rw [rho_neg]; exact he⟩⟩
  cases r with
  | ofNat t =>
    match t, hr with
    | 0, _ =>
      exfalso
      obtain ⟨a, b⟩ := α
      have ha : a = 11 * q + -(6 * b) := by
        have : a + 6 * b = 11 * q + Int.ofNat 0 := hq'
        calc a = (a + 6 * b) + -(6 * b) := by lib_int
          _ = _ := by rw [this]; show 11 * q + 0 + -(6 * b) = _; lib_int
      exact h11 (11 * q * q + -(11 * q * b) + 3 * b * b) (by show a * a + a * b + 3 * (b * b) = _; rw [ha]; lib_int)
    | 1, _ => exact plus q (Or.inl (hq'))
    | 2, _ => exact minus (-q + -1) (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hq']; show -(11 * q + 2) = _; lib_int)))))
    | 3, _ => exact plus q (Or.inr (Or.inl (hq')))
    | 4, _ => exact plus q (Or.inr (Or.inr (Or.inl (hq'))))
    | 5, _ => exact plus q (Or.inr (Or.inr (Or.inr (Or.inl (hq')))))
    | t + 6, hr' =>
      exfalso
      have : 2 * (t + 6) ≤ 11 := hr'
      rw [show 2 * (t + 6) = 2 * t + 1 + 11 by lib_nat] at this
      exact Nat.not_succ_le_self 11 (Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (2 * t)) 12) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) this))
  | negSucc t =>
    match t, hr with
    | 0, _ => exact minus (-q) (Or.inl (by rw [hq']; show -(11 * q + -1) = _; lib_int))
    | 1, _ => exact plus (q + -1) (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hq']; show 11 * q + -2 = _; lib_int)))))
    | 2, _ => exact minus (-q) (Or.inr (Or.inl (by rw [hq']; show -(11 * q + -3) = _; lib_int)))
    | 3, _ => exact minus (-q) (Or.inr (Or.inr (Or.inl (by rw [hq']; show -(11 * q + -4) = _; lib_int))))
    | 4, _ => exact minus (-q) (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hq']; show -(11 * q + -5) = _; lib_int)))))
    | t + 5, hr' =>
      exfalso
      have : 2 * (t + 6) ≤ 11 := hr'
      rw [show 2 * (t + 6) = 2 * t + 1 + 11 by lib_nat] at this
      exact Nat.not_succ_le_self 11 (Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (2 * t)) 12) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) this))

/-- **A unit taking an H11-element to an H11-element is 1.** -/
theorem unit_one11 (u α : Int × Int) (hu : en u = 1) (pα : Prim11 α) (pu : Prim11 ((Ring11.ring11 LibInt.intR).mul u α)) : u = (Ring11.ring11 LibInt.intR).one := by
  rcases unit_pm11 u hu with e0 | e0
  · exact e0
  exfalso
  rw [e0, neg_mul11] at pu
  obtain ⟨e, h1⟩ := pα
  obtain ⟨f, h2⟩ := pu
  rw [rho_neg] at h2
  generalize rho α = x at h1 h2
  rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 8 1 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 1) + (11 * f + 1) + 9 := by lib_int
        _ = x + -x + 9 := by rw [← h1, ← h2]
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 6 3 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 1) + (11 * f + 3) + 7 := by lib_int
        _ = x + -x + 7 := by rw [← h1, ← h2]
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 5 4 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 1) + (11 * f + 4) + 6 := by lib_int
        _ = x + -x + 6 := by rw [← h1, ← h2]
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 4 5 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 1) + (11 * f + 5) + 5 := by lib_int
        _ = x + -x + 5 := by rw [← h1, ← h2]
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 0 9 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 1) + (11 * f + 9) + 1 := by lib_int
        _ = x + -x + 1 := by rw [← h1, ← h2]
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 6 3 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 3) + (11 * f + 1) + 7 := by lib_int
        _ = x + -x + 7 := by rw [← h1, ← h2]
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 4 5 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 3) + (11 * f + 3) + 5 := by lib_int
        _ = x + -x + 5 := by rw [← h1, ← h2]
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 3 6 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 3) + (11 * f + 4) + 4 := by lib_int
        _ = x + -x + 4 := by rw [← h1, ← h2]
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 2 7 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 3) + (11 * f + 5) + 3 := by lib_int
        _ = x + -x + 3 := by rw [← h1, ← h2]
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-2)) 9 0 (by calc (11 : Int) * (e + f + -(-2)) = (11 * e + 3) + (11 * f + 9) + 10 := by lib_int
        _ = x + -x + 10 := by rw [← h1, ← h2]
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 5 4 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 4) + (11 * f + 1) + 6 := by lib_int
        _ = x + -x + 6 := by rw [← h1, ← h2]
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 3 6 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 4) + (11 * f + 3) + 4 := by lib_int
        _ = x + -x + 4 := by rw [← h1, ← h2]
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 2 7 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 4) + (11 * f + 4) + 3 := by lib_int
        _ = x + -x + 3 := by rw [← h1, ← h2]
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 1 8 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 4) + (11 * f + 5) + 2 := by lib_int
        _ = x + -x + 2 := by rw [← h1, ← h2]
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-2)) 8 1 (by calc (11 : Int) * (e + f + -(-2)) = (11 * e + 4) + (11 * f + 9) + 9 := by lib_int
        _ = x + -x + 9 := by rw [← h1, ← h2]
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 4 5 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 5) + (11 * f + 1) + 5 := by lib_int
        _ = x + -x + 5 := by rw [← h1, ← h2]
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 2 7 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 5) + (11 * f + 3) + 3 := by lib_int
        _ = x + -x + 3 := by rw [← h1, ← h2]
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 1 8 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 5) + (11 * f + 4) + 2 := by lib_int
        _ = x + -x + 2 := by rw [← h1, ← h2]
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 0 9 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 5) + (11 * f + 5) + 1 := by lib_int
        _ = x + -x + 1 := by rw [← h1, ← h2]
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-2)) 7 2 (by calc (11 : Int) * (e + f + -(-2)) = (11 * e + 5) + (11 * f + 9) + 8 := by lib_int
        _ = x + -x + 8 := by rw [← h1, ← h2]
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-1)) 0 9 (by calc (11 : Int) * (e + f + -(-1)) = (11 * e + 9) + (11 * f + 1) + 1 := by lib_int
        _ = x + -x + 1 := by rw [← h1, ← h2]
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-2)) 9 0 (by calc (11 : Int) * (e + f + -(-2)) = (11 * e + 9) + (11 * f + 3) + 10 := by lib_int
        _ = x + -x + 10 := by rw [← h1, ← h2]
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-2)) 8 1 (by calc (11 : Int) * (e + f + -(-2)) = (11 * e + 9) + (11 * f + 4) + 9 := by lib_int
        _ = x + -x + 9 := by rw [← h1, ← h2]
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-2)) 7 2 (by calc (11 : Int) * (e + f + -(-2)) = (11 * e + 9) + (11 * f + 5) + 8 := by lib_int
        _ = x + -x + 8 := by rw [← h1, ← h2]
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (e + f + -(-2)) 3 6 (by calc (11 : Int) * (e + f + -(-2)) = (11 * e + 9) + (11 * f + 9) + 4 := by lib_int
        _ = x + -x + 4 := by rw [← h1, ← h2]
        _ = 4 := by lib_int) rfl

end Prim11

#print axioms Prim11.rho_mul
#print axioms Prim11.rho_neg
#print axioms Prim11.prim11_mul_0
#print axioms Prim11.prim11_mul_1
#print axioms Prim11.prim11_mul_2
#print axioms Prim11.prim11_mul_3
#print axioms Prim11.prim11_mul_4
#print axioms Prim11.prim11_mul
#print axioms Prim11.prim11_cj
#print axioms Prim11.unit_pm11
#print axioms Prim11.neg_mul11
#print axioms Prim11.normalize11
#print axioms Prim11.unit_one11
