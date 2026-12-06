/-
  lang/All27wF — T47, cycle 827: **27a, the weight-one factor at every odd exponent**:
    [q^(2s+1)] η(6z)η(18z) = #{(a, y) : (3a + 1)² + 27y² = 2s + 1} − #{(b, e) : 4x² + 2xy + 7y² = 2s + 1, x = 3b − 5e, y = 2e + 1}
  (counts over the box zl(8(2s + 1) + 1)²; i.e. x² + 27y² with x ≡ 1 (3), minus 4x² + 2xy + 7y² with y odd, x + y ≡ 1 (3)).
    inner_jk     parity split of k − j (ColCert10.ediv) into All27wI.inner_even / inner_odd
    colE, colO   for each (a, y) resp. (b, e) the (j, k)-count is 1 or the indicator is 0 (count_even, count_odd)
    swap4, sumK_neg
    eta27w_odd   the theorem
  Lean 4 core only, proofs by hand (lib_int, lib_ring, lib_nat), no axioms.
-/
import W1.lang.All27wI
import W1.lib.RingTac
import W1.lib.Semi
import W1.lib.IntRing

namespace All27w

open DetChain YMChain FiniteRecChain HeckeMult

theorem inner_jk (s N : Nat) (hN : 8 * (2 * s + 1) + 1 ≤ N) (j k : Int) :
    Z.add (SE s N j k) (Z.neg (SO s N j k)) =
      Z.mul (sg j) (Z.mul (sg k) (delta Z (18 * QBinom.Gj Hecke36.g36 k + 6 * QBinom.Gj Hecke36.g36 j) (2 * s))) := by
  obtain ⟨q, r, t, hrt, hq⟩ := ColCert10.ediv 1 (k - j)
  cases r with
  | zero =>
    have hk : k = j + 2 * q := by
      calc k = (k - j) + j := by lib_int
        _ = ((0 : Nat) : Int) + ((1 + 1 : Nat) : Int) * q + j := by rw [hq]
        _ = j + 2 * q := by show (0 : Int) + 2 * q + j = _; lib_int
    rw [hk]; exact inner_even s N hN j q
  | succ r =>
    cases r with
    | zero =>
      have hk : k = j + 2 * q + 1 := by
        calc k = (k - j) + j := by lib_int
          _ = ((0 + 1 : Nat) : Int) + ((1 + 1 : Nat) : Int) * q + j := by rw [hq]
          _ = j + 2 * q + 1 := by show (1 : Int) + 2 * q + j = _; lib_int
      rw [hk]; exact inner_odd s N hN j q
    | succ r' =>
      exfalso
      have h2 : r' + t + 1 = 0 := Nat.succ.inj ((show r' + t + 1 + 1 = r' + 1 + 1 + t by lib_nat).trans hrt)
      nomatch h2

theorem colE (s M : Nat) (hM : 2 * s + 1 ≤ 2 * M) (a y : Int) :
    sumK Z (fun j => sumK Z (fun k => Z.mul (rE (3 * a + 1) y j k) (HE s a y)) (zl (2 * M))) (zl (2 * M)) = HE s a y := by
  by_cases h : (3 * a + 1) * (3 * a + 1) + 27 * (y * y) = Int.ofNat (2 * s + 1)
  · rw [sumK_ext Z _ _ (fun j => (sumK_mul Z (HE s a y) (fun k => rE (3 * a + 1) y j k) (zl (2 * M))).symm),
      ← sumK_mul, count_even s (2 * M) a y h hM]
    lib_ring
  · unfold HE; rw [ite_neg' _ _ h]
    exact zero_sum (2 * M) _ (fun j k => by lib_ring)

theorem colO (s M : Nat) (hM : 2 * s + 1 ≤ 2 * M) (b e : Int) :
    sumK Z (fun j => sumK Z (fun k => Z.mul (rO (3 * b - 5 * e) (2 * e + 1) j k) (HO s b e)) (zl (2 * M))) (zl (2 * M)) = HO s b e := by
  by_cases h : 4 * ((3 * b - 5 * e) * (3 * b - 5 * e)) + 2 * ((3 * b - 5 * e) * (2 * e + 1)) + 7 * ((2 * e + 1) * (2 * e + 1)) = Int.ofNat (2 * s + 1)
  · rw [sumK_ext Z _ _ (fun j => (sumK_mul Z (HO s b e) (fun k => rO (3 * b - 5 * e) (2 * e + 1) j k) (zl (2 * M))).symm),
      ← sumK_mul, count_odd s (2 * M) b e h hM]
    lib_ring
  · unfold HO; rw [ite_neg' _ _ h]
    exact zero_sum (2 * M) _ (fun j k => by lib_ring)

theorem swap4 (G : Int → Int → Int → Int → Int) (L1 L2 L3 L4 : List Int) :
    sumK Z (fun j => sumK Z (fun k => sumK Z (fun a => sumK Z (fun y => G j k a y) L4) L3) L2) L1 =
      sumK Z (fun a => sumK Z (fun y => sumK Z (fun j => sumK Z (fun k => G j k a y) L2) L1) L4) L3 := by
  have e1 : ∀ j, sumK Z (fun k => sumK Z (fun a => sumK Z (fun y => G j k a y) L4) L3) L2 =
      sumK Z (fun a => sumK Z (fun y => sumK Z (fun k => G j k a y) L2) L4) L3 := fun j => by
    rw [sumK_swap Z (fun k a => sumK Z (fun y => G j k a y) L4) L3 L2]
    exact sumK_ext Z _ _ (fun a => sumK_swap Z (fun k y => G j k a y) L4 L2) L3
  rw [sumK_ext Z _ _ e1, sumK_swap Z (fun j a => sumK Z (fun y => sumK Z (fun k => G j k a y) L2) L4) L3 L1]
  exact sumK_ext Z _ _ (fun a => sumK_swap Z (fun j y => sumK Z (fun k => G j k a y) L2) L4 L1) L3

theorem sumK_neg {A : Type} (f : A → Int) : ∀ l : List A, sumK Z (fun a => Z.neg (f a)) l = Z.neg (sumK Z f l)
  | [] => by show Z.zero = Z.neg Z.zero; lib_ring
  | a :: l => by
    show Z.add (Z.neg (f a)) (sumK Z (fun a => Z.neg (f a)) l) = Z.neg (Z.add (f a) (sumK Z f l))
    rw [sumK_neg f l]; lib_ring

/-- the counts. -/
def cE (s N : Nat) : Int := sumK Z (fun a => sumK Z (fun y => HE s a y) (zl N)) (zl N)
def cO (s N : Nat) : Int := sumK Z (fun b => sumK Z (fun e => HO s b e) (zl N)) (zl N)

/-- **27a: [q^(2s+1)] η(6z)η(18z) = cE − cO.** -/
theorem eta27w_odd (s : Nat) :
    Trunc.nth Z (2 * s + 2) ((Trunc.TR Z (2 * s + 2)).mul (Trunc.qe Z (2 * s + 2)) ((Trunc.TR Z (2 * s + 2)).mul
      (QBinom.pp (Trunc.TR Z (2 * s + 2)) (Frobenius.pw (Trunc.TR Z (2 * s + 2)) (Trunc.qe Z (2 * s + 2)) 6) (2 * s + 2))
      (QBinom.pp (Trunc.TR Z (2 * s + 2)) (Frobenius.pw (Trunc.TR Z (2 * s + 2)) (Trunc.qe Z (2 * s + 2)) 18) (2 * s + 2)))) (2 * s + 1) =
    Z.add (cE s (8 * (2 * s + 1) + 1)) (Z.neg (cO s (8 * (2 * s + 1) + 1))) := by
  have hN : 8 * (2 * s + 1) + 1 ≤ 8 * (2 * s + 1) + 1 := Nat.le_refl _
  have hM : 2 * s + 1 ≤ 2 * (2 * s + 2) := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_left _ (2 * s + 2)) (Nat.le_of_eq (by lib_nat)))
  rw [Hecke36.dbl27 (2 * s + 2) (2 * s) (Nat.lt_succ_self _)]
  unfold Hecke36.dbl
  have hj : ∀ j, Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs j))
      (sumK Z (fun k => Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs k))
        (delta Z (18 * QBinom.Gj Hecke36.g36 k + 6 * QBinom.Gj Hecke36.g36 j) (2 * s))) (zl (2 * (2 * s + 2)))) =
      sumK Z (fun k => Z.add (SE s (8 * (2 * s + 1) + 1) j k) (Z.neg (SO s (8 * (2 * s + 1) + 1) j k))) (zl (2 * (2 * s + 2))) := fun j => by
    rw [mul_sumK]
    exact sumK_ext Z _ _ (fun k => (inner_jk s (8 * (2 * s + 1) + 1) hN j k).symm) (zl (2 * (2 * s + 2)))
  rw [sumK_ext Z _ _ hj]
  rw [sumK_ext Z _ _ (fun j => sumK_add Z (fun k => SE s (8 * (2 * s + 1) + 1) j k) (fun k => Z.neg (SO s (8 * (2 * s + 1) + 1) j k)) (zl (2 * (2 * s + 2)))), sumK_add,
    sumK_ext Z _ _ (fun j => sumK_neg (fun k => SO s (8 * (2 * s + 1) + 1) j k) (zl (2 * (2 * s + 2)))), sumK_neg]
  have hE : sumK Z (fun j => sumK Z (fun k => SE s (8 * (2 * s + 1) + 1) j k) (zl (2 * (2 * s + 2)))) (zl (2 * (2 * s + 2))) = cE s (8 * (2 * s + 1) + 1) := by
    unfold SE
    rw [swap4 (fun j k a y => Z.mul (rE (3 * a + 1) y j k) (HE s a y)) (zl (2 * (2 * s + 2))) (zl (2 * (2 * s + 2))) (zl (8 * (2 * s + 1) + 1)) (zl (8 * (2 * s + 1) + 1))]
    exact sumK_ext Z _ _ (fun a => sumK_ext Z _ _ (fun y => colE s (2 * s + 2) hM a y) (zl (8 * (2 * s + 1) + 1))) (zl (8 * (2 * s + 1) + 1))
  have hO : sumK Z (fun j => sumK Z (fun k => SO s (8 * (2 * s + 1) + 1) j k) (zl (2 * (2 * s + 2)))) (zl (2 * (2 * s + 2))) = cO s (8 * (2 * s + 1) + 1) := by
    unfold SO
    rw [swap4 (fun j k b e => Z.mul (rO (3 * b - 5 * e) (2 * e + 1) j k) (HO s b e)) (zl (2 * (2 * s + 2))) (zl (2 * (2 * s + 2))) (zl (8 * (2 * s + 1) + 1)) (zl (8 * (2 * s + 1) + 1))]
    exact sumK_ext Z _ _ (fun b => sumK_ext Z _ _ (fun e => colO s (2 * s + 2) hM b e) (zl (8 * (2 * s + 1) + 1))) (zl (8 * (2 * s + 1) + 1))
  rw [hE, hO]

end All27w

#print axioms All27w.inner_jk
#print axioms All27w.colE
#print axioms All27w.colO
#print axioms All27w.swap4
#print axioms All27w.sumK_neg
#print axioms All27w.eta27w_odd
