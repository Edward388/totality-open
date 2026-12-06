/-
  lang/All27wI — T47, cycle 827 (27a weight-one factor, the inner step): **for each (j, k) the signed term of the double sum
  equals the (a, y)-count minus the (b, e)-count it hits**:
    HE s a y = [(3a + 1)² + 27y² = 2s + 1],   HO s b e = [4x² + 2xy + 7y² = 2s + 1], x = 3b − 5e, y = 2e + 1
    SE, SO    Σ_(a, y ∈ zl N) rE(3a + 1, y, j, k)·HE,   Σ_(b, e ∈ zl N) rO(3b − 5e, 2e + 1, j, k)·HO
    inner     SE − SO = sg j · (sg k · δ(18G(k) + 6G(j), 2s))     (N ≥ 8(2s + 1) + 1)
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import W1.lang.Inner27w
import W1.lang.Sign27w
import W1.lang.Dbl27w
import W1.lang.AbsTri
import W1.lib.RingTac
import W1.lib.IntRing

namespace All27w

open DetChain YMChain FiniteRecChain HeckeMult

def HE (s : Nat) (a y : Int) : Int :=
  if (3 * a + 1) * (3 * a + 1) + 27 * (y * y) = Int.ofNat (2 * s + 1) then Z.one else Z.zero

def HO (s : Nat) (b e : Int) : Int :=
  if 4 * ((3 * b - 5 * e) * (3 * b - 5 * e)) + 2 * ((3 * b - 5 * e) * (2 * e + 1)) + 7 * ((2 * e + 1) * (2 * e + 1)) = Int.ofNat (2 * s + 1)
  then Z.one else Z.zero

def SE (s N : Nat) (j k : Int) : Int :=
  sumK Z (fun a => sumK Z (fun y => Z.mul (rE (3 * a + 1) y j k) (HE s a y)) (zl N)) (zl N)

def SO (s N : Nat) (j k : Int) : Int :=
  sumK Z (fun b => sumK Z (fun e => Z.mul (rO (3 * b - 5 * e) (2 * e + 1) j k) (HO s b e)) (zl N)) (zl N)

theorem two_ne_one (c : Int) (h : 2 * c = 1) : False := by
  cases c with
  | ofNat m =>
    have h' : 2 * m = 1 := Int.ofNat.inj (show Int.ofNat (2 * m) = Int.ofNat 1 from h)
    cases m with
    | zero => exact Nat.noConfusion h'
    | succ m =>
      have h2 : 2 * m + 1 + 1 = 0 + 1 := h'
      exact Nat.noConfusion (Nat.succ.inj h2)
  | negSucc m => exact Int.noConfusion (show Int.negSucc (2 * m + 1) = Int.ofNat 1 from h)

theorem three_zero (c : Int) (h : 3 * c = 0) : c = 0 := by
  cases c with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m =>
      have h' : 3 * (m + 1) = 0 := Int.ofNat.inj (show Int.ofNat (3 * (m + 1)) = Int.ofNat 0 from h)
      have h2 : 3 * m + 2 + 1 = 0 := h'
      exact Nat.noConfusion h2
  | negSucc m => exact Int.noConfusion (show Int.negSucc (3 * m + 2) = Int.ofNat 0 from h)

theorem cancel3 (a b c : Int) (h : 3 * a + c = 3 * b + c) : a = b := by
  have h0 : a - b = 0 := three_zero _ (by
    calc 3 * (a - b) = (3 * a + c) - (3 * b + c) := by lib_int
      _ = (3 * b + c) - (3 * b + c) := by rw [h]
      _ = 0 := by lib_int)
  calc a = (a - b) + b := by lib_int
    _ = b := by rw [h0]; lib_int

/-- a double sum of δ(a, a0)·δ(y, y0)·F picks F(a0, y0) when (a0, y0) is in the box. -/
theorem pt_sum (N : Nat) (F : Int → Int → Int) (a0 y0 : Int) (ha : Int.natAbs a0 ≤ N) (hy : Int.natAbs y0 ≤ N) :
    sumK Z (fun a => sumK Z (fun y => Z.mul (Z.mul (delta Z a a0) (delta Z y y0)) (F a y)) (zl N)) (zl N) = F a0 y0 := by
  have hin : ∀ a, sumK Z (fun y => Z.mul (Z.mul (delta Z a a0) (delta Z y y0)) (F a y)) (zl N) = Z.mul (delta Z a a0) (F a y0) := fun a => by
    rw [sumK_ext Z _ (fun y => Z.mul (delta Z y y0) (Z.mul (delta Z a a0) (F a y))) (fun y => by lib_ring),
      delta_sum, count_zl Z y0 N hy]
    lib_ring
  rw [sumK_ext Z _ _ hin, delta_sum, count_zl Z a0 N ha]
  lib_ring

theorem zero_sum (N : Nat) (F : Int → Int → Int) (h : ∀ a y, F a y = Z.zero) :
    sumK Z (fun a => sumK Z (fun y => F a y) (zl N)) (zl N) = Z.zero := by
  rw [sumK_ext Z _ (fun _ => Z.zero) (fun a => by rw [sumK_ext Z _ (fun _ => Z.zero) (fun y => h a y)]; exact HeckePrime.zsumR Z _)]
  exact HeckePrime.zsumR Z _

/-- the exponent condition, Int side to Nat side. -/
theorem cond_nat (s m : Nat) (h : 1 + Int.ofNat m = Int.ofNat (2 * s + 1)) : m = 2 * s := by
  have h1 : 1 + m = 2 * s + 1 := Int.ofNat.inj (show Int.ofNat (1 + m) = Int.ofNat (2 * s + 1) from h)
  exact Nat.succ.inj ((Nat.add_comm m 1).trans h1)

theorem exp_of (j k : Int) (s : Nat) (hC : 18 * QBinom.Gj Hecke36.g36 k + 6 * QBinom.Gj Hecke36.g36 j = 2 * s) :
    1 + 9 * (j * j) + 3 * j + 27 * (k * k) + 9 * k = Int.ofNat (2 * s + 1) := by
  rw [← Trunc.exp27 j k, Nat.add_comm (6 * QBinom.Gj Hecke36.g36 j), hC]
  show Int.ofNat (1 + 2 * s) = Int.ofNat (2 * s + 1)
  rw [Nat.add_comm]

theorem exp_to (j k : Int) (s : Nat) (h : 1 + 9 * (j * j) + 3 * j + 27 * (k * k) + 9 * k = Int.ofNat (2 * s + 1)) :
    18 * QBinom.Gj Hecke36.g36 k + 6 * QBinom.Gj Hecke36.g36 j = 2 * s := by
  rw [← Trunc.exp27 j k] at h
  exact (Nat.add_comm _ _).trans (cond_nat s _ h)

theorem bound_of (j k : Int) (s : Nat) (h : 1 + 9 * (j * j) + 3 * j + 27 * (k * k) + 9 * k = Int.ofNat (2 * s + 1)) :
    Int.natAbs j ≤ 2 * s + 1 ∧ Int.natAbs k ≤ 2 * s + 1 :=
  Bij27wB.box_bound j k (2 * s + 1) (by rw [← h]; lib_int)

/-- **the inner identity, even case** (k = j + 2q). -/
theorem inner_even (s N : Nat) (hN : 8 * (2 * s + 1) + 1 ≤ N) (j q : Int) :
    Z.add (SE s N j (j + 2 * q)) (Z.neg (SO s N j (j + 2 * q))) =
      Z.mul (sg j) (Z.mul (sg (j + 2 * q)) (delta Z (18 * QBinom.Gj Hecke36.g36 (j + 2 * q) + 6 * QBinom.Gj Hecke36.g36 j) (2 * s))) := by
  have hO : SO s N j (j + 2 * q) = Z.zero := zero_sum N _ (fun b e => by
    unfold rO
    by_cases hr : RO (3 * b - 5 * e) (2 * e + 1) j (j + 2 * q)
    · exact absurd hr (fun hh => two_ne_one (q - e) (by
        calc 2 * (q - e) = (j + 2 * q - j) - 2 * e := by lib_int
          _ = (2 * e + 1) - 2 * e := by rw [hh.2]
          _ = 1 := by lib_int))
    · rw [ite_neg' _ _ hr]; lib_ring)
  rw [hO, show sg (j + 2 * q) = sg j from sg_even j q]
  have hsg : Z.mul (sg j) (sg j) = Z.one := sg_sq j
  have h0 : RE (3 * (2 * j + 3 * q) + 1) q j (j + 2 * q) := by
    rw [show 3 * (2 * j + 3 * q) + 1 = 1 + 6 * j + 9 * q by lib_int]
    exact RE_of_even j q
  have hpt : ∀ a y, rE (3 * a + 1) y j (j + 2 * q) = Z.mul (delta Z a (2 * j + 3 * q)) (delta Z y q) := fun a y => by
    unfold rE
    by_cases hr : RE (3 * a + 1) y j (j + 2 * q)
    · obtain ⟨hx, hy⟩ := RE_xy_uniq _ _ _ _ _ _ hr h0
      have ha : a = 2 * j + 3 * q := cancel3 a _ 1 hx
      rw [ite_pos' _ _ hr]; unfold delta; rw [ite_pos' _ _ ha, ite_pos' _ _ hy]; rfl
    · rw [ite_neg' _ _ hr]
      by_cases ha : a = 2 * j + 3 * q
      · by_cases hy : y = q
        · exact absurd (show RE (3 * a + 1) y j (j + 2 * q) by rw [ha, hy]; exact h0) hr
        · unfold delta; rw [ite_neg' _ _ hy]; show (0 : Int) = _ * 0; lib_int
      · unfold delta; rw [ite_neg' _ _ ha]; show (0 : Int) = 0 * _; lib_int
  have hval : (3 * (2 * j + 3 * q) + 1) * (3 * (2 * j + 3 * q) + 1) + 27 * (q * q) =
      1 + 9 * (j * j) + 3 * j + 27 * ((j + 2 * q) * (j + 2 * q)) + 9 * (j + 2 * q) := by
    rw [show 3 * (2 * j + 3 * q) + 1 = 1 + 6 * j + 9 * q by lib_int, Bij27w.even_rep j q]
  unfold SE
  have hpt' : ∀ a y, Z.mul (rE (3 * a + 1) y j (j + 2 * q)) (HE s a y) =
      Z.mul (Z.mul (delta Z a (2 * j + 3 * q)) (delta Z y q)) (HE s a y) := fun a y => by rw [hpt a y]
  rw [sumK_ext Z _ _ (fun a => sumK_ext Z _ _ (fun y => hpt' a y) _)]
  by_cases hC : 18 * QBinom.Gj Hecke36.g36 (j + 2 * q) + 6 * QBinom.Gj Hecke36.g36 j = 2 * s
  · have he := exp_of j (j + 2 * q) s hC
    obtain ⟨bj, bk⟩ := bound_of j (j + 2 * q) s he
    obtain ⟨ba, hb2⟩ := AbsTri.box_even j (j + 2 * q) q (2 * s + 1) bj bk rfl
    rw [pt_sum N (HE s) _ _ (Nat.le_trans ba (Nat.le_trans (Nat.le_succ _) hN)) (Nat.le_trans hb2 (Nat.le_trans (Nat.le_succ _) hN))]
    unfold HE; rw [ite_pos' _ _ (hval.trans he)]
    unfold delta; rw [ite_pos' _ _ hC]
    calc Z.add Z.one (Z.neg Z.zero) = Z.mul (Z.mul (sg j) (sg j)) Z.one := by rw [hsg]; lib_ring
      _ = _ := by lib_ring
  · have hz : ∀ a y, Z.mul (Z.mul (delta Z a (2 * j + 3 * q)) (delta Z y q)) (HE s a y) = Z.zero := fun a y => by
      by_cases ha : a = 2 * j + 3 * q
      · by_cases hy : y = q
        · rw [ha, hy]; unfold HE
          rw [ite_neg' _ _ (fun hh => hC (exp_to j (j + 2 * q) s (hval.symm.trans hh)))]; lib_ring
        · unfold delta; rw [ite_neg' _ _ hy]; lib_ring
      · unfold delta; rw [ite_neg' _ _ ha]; lib_ring
    rw [zero_sum N _ hz]
    unfold delta; rw [ite_neg' _ _ hC]; lib_ring

/-- **the inner identity, odd case** (k = j + 2q + 1). -/
theorem inner_odd (s N : Nat) (hN : 8 * (2 * s + 1) + 1 ≤ N) (j q : Int) :
    Z.add (SE s N j (j + 2 * q + 1)) (Z.neg (SO s N j (j + 2 * q + 1))) =
      Z.mul (sg j) (Z.mul (sg (j + 2 * q + 1)) (delta Z (18 * QBinom.Gj Hecke36.g36 (j + 2 * q + 1) + 6 * QBinom.Gj Hecke36.g36 j) (2 * s))) := by
  have hE : SE s N j (j + 2 * q + 1) = Z.zero := zero_sum N _ (fun a y => by
    unfold rE
    by_cases hr : RE (3 * a + 1) y j (j + 2 * q + 1)
    · exact absurd hr (fun hh => two_ne_one (y - q) (by
        calc 2 * (y - q) = 2 * y - 2 * q := by lib_int
          _ = (j + 2 * q + 1 - j) - 2 * q := by rw [hh.2]
          _ = 1 := by lib_int))
    · rw [ite_neg' _ _ hr]; lib_ring)
  rw [hE, show sg (j + 2 * q + 1) = Z.neg (sg j) by rw [sg_succ, sg_even]]
  have hsg : Z.mul (sg j) (sg j) = Z.one := sg_sq j
  have h0 : RO (3 * (-1 - j) - 5 * q) (2 * q + 1) j (j + 2 * q + 1) := by
    rw [show 3 * (-1 - j) - 5 * q = -3 - 3 * j - 5 * q by lib_int]
    exact RO_of_odd j q
  have hpt : ∀ b e, rO (3 * b - 5 * e) (2 * e + 1) j (j + 2 * q + 1) = Z.mul (delta Z b (-1 - j)) (delta Z e q) := fun b e => by
    unfold rO
    by_cases hr : RO (3 * b - 5 * e) (2 * e + 1) j (j + 2 * q + 1)
    · obtain ⟨hx, hy⟩ := RO_xy_uniq _ _ _ _ _ _ hr h0
      have he0 : e - q = 0 := two_cancel _ (by
        calc 2 * (e - q) = (2 * e + 1) - (2 * q + 1) := by lib_int
          _ = (2 * q + 1) - (2 * q + 1) := by rw [hy]
          _ = 0 := by lib_int)
      have he : e = q := by
        calc e = (e - q) + q := by lib_int
          _ = q := by rw [he0]; lib_int
      have hb : b = -1 - j := cancel3 b _ (-(5 * q)) (by
        calc 3 * b + -(5 * q) = 3 * b - 5 * e := by rw [he]; lib_int
          _ = 3 * (-1 - j) - 5 * q := hx
          _ = 3 * (-1 - j) + -(5 * q) := by lib_int)
      rw [ite_pos' _ _ hr]; unfold delta; rw [ite_pos' _ _ hb, ite_pos' _ _ he]; rfl
    · rw [ite_neg' _ _ hr]
      by_cases hb : b = -1 - j
      · by_cases he : e = q
        · exact absurd (show RO (3 * b - 5 * e) (2 * e + 1) j (j + 2 * q + 1) by rw [hb, he]; exact h0) hr
        · unfold delta; rw [ite_neg' _ _ he]; show (0 : Int) = _ * 0; lib_int
      · unfold delta; rw [ite_neg' _ _ hb]; show (0 : Int) = 0 * _; lib_int
  have hval : 4 * ((3 * (-1 - j) - 5 * q) * (3 * (-1 - j) - 5 * q)) + 2 * ((3 * (-1 - j) - 5 * q) * (2 * q + 1)) +
      7 * ((2 * q + 1) * (2 * q + 1)) =
      1 + 9 * (j * j) + 3 * j + 27 * ((j + 2 * q + 1) * (j + 2 * q + 1)) + 9 * (j + 2 * q + 1) := by
    rw [show 3 * (-1 - j) - 5 * q = -3 - 3 * j - 5 * q by lib_int, Bij27w.odd_rep j q]
  have hpt' : ∀ b e, Z.mul (rO (3 * b - 5 * e) (2 * e + 1) j (j + 2 * q + 1)) (HO s b e) =
      Z.mul (Z.mul (delta Z b (-1 - j)) (delta Z e q)) (HO s b e) := fun b e => by rw [hpt b e]
  unfold SO
  rw [sumK_ext Z _ _ (fun b => sumK_ext Z _ _ (fun e => hpt' b e) _)]
  by_cases hC : 18 * QBinom.Gj Hecke36.g36 (j + 2 * q + 1) + 6 * QBinom.Gj Hecke36.g36 j = 2 * s
  · have hx := exp_of j (j + 2 * q + 1) s hC
    obtain ⟨bj, bk⟩ := bound_of j (j + 2 * q + 1) s hx
    obtain ⟨hb1, hb2⟩ := AbsTri.box_odd j (j + 2 * q + 1) q (2 * s + 1) bj bk rfl
    rw [pt_sum N (HO s) _ _ (Nat.le_trans hb1 hN) (Nat.le_trans hb2 hN)]
    unfold HO; rw [ite_pos' _ _ (hval.trans hx)]
    unfold delta; rw [ite_pos' _ _ hC]
    calc Z.add Z.zero (Z.neg Z.one) = Z.mul (Z.mul (sg j) (sg j)) (Z.neg Z.one) := by rw [hsg]; lib_ring
      _ = _ := by lib_ring
  · have hz : ∀ b e, Z.mul (Z.mul (delta Z b (-1 - j)) (delta Z e q)) (HO s b e) = Z.zero := fun b e => by
      by_cases hb : b = -1 - j
      · by_cases he : e = q
        · rw [hb, he]; unfold HO
          rw [ite_neg' _ _ (fun hh => hC (exp_to j (j + 2 * q + 1) s (hval.symm.trans hh)))]; lib_ring
        · unfold delta; rw [ite_neg' _ _ he]; lib_ring
      · unfold delta; rw [ite_neg' _ _ hb]; lib_ring
    rw [zero_sum N _ hz]
    unfold delta; rw [ite_neg' _ _ hC]; lib_ring

end All27w

#print axioms All27w.two_ne_one
#print axioms All27w.three_zero
#print axioms All27w.cancel3
#print axioms All27w.pt_sum
#print axioms All27w.zero_sum
#print axioms All27w.cond_nat
#print axioms All27w.exp_of
#print axioms All27w.exp_to
#print axioms All27w.bound_of
#print axioms All27w.inner_even
#print axioms All27w.inner_odd
