/-
  lang/Ap36 — T47, cycle 578: **36a at every prime p ≡ 1 (mod 3)**: [q^p]η(6z)⁴ = −Σ_x χ(x³ + 1) = a_p(y² = x³ + 1).

    g36, g36_shift, e2G, cond_int, cond_iff     exponent of the pair (j, i) and the condition (6j+1)² + 3(2i+1)² = 4p
    pos_eq, j_eq                                  uniqueness of i, j
    etaC36 p                                      the coefficient of q^p in η(6z)⁴ (computed in ℤ[q]/(q^(2p+1)))
    ap36_split
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Coef36
import W1.lang.GzGen
import W1.lang.W36
import W1.lang.CubicSign

namespace Hecke36

open DetChain YMChain FiniteRecChain Hecke32 FTAChain

def g36 (N m : Nat) : Nat := 2 * QBinom.Ta N m + QBinom.Tb N m

theorem g36_shift (N m : Nat) : g36 (N + 1) (m + 1) = g36 N m := by
  show 2 * QBinom.Ta (N + 1) (m + 1) + QBinom.Tb (N + 1) (m + 1) = 2 * QBinom.Ta N m + QBinom.Tb N m
  rw [QBinom.ta_shift, QBinom.tb_shift]

theorem e2G (j : Int) : 2 * Int.ofNat (QBinom.Gj g36 j) = 3 * (j * j) + j := by
  cases j with
  | ofNat k =>
    have h := e_two 0 k
    calc 2 * Int.ofNat (QBinom.Gj g36 (Int.ofNat k)) = Int.ofNat (2 * (2 * QBinom.Ta 0 k + QBinom.Tb 0 k)) := rfl
      _ = _ := by rw [h]; show 3 * ((Int.ofNat k - 0) * (Int.ofNat k - 0)) + (Int.ofNat k - 0) = 3 * (Int.ofNat k * Int.ofNat k) + Int.ofNat k; lib_int
  | negSucc k =>
    have h := e_two (k + 1) 0
    calc 2 * Int.ofNat (QBinom.Gj g36 (Int.negSucc k)) = Int.ofNat (2 * (2 * QBinom.Ta (k + 1) 0 + QBinom.Tb (k + 1) 0)) := rfl
      _ = _ := by
        rw [h]
        show 3 * ((0 - (Int.ofNat k + 1)) * (0 - (Int.ofNat k + 1))) + (0 - (Int.ofNat k + 1)) =
          3 * (-(Int.ofNat k + 1) * -(Int.ofNat k + 1)) + -(Int.ofNat k + 1)
        lib_int

theorem cond_int (j : Int) (i : Nat) : Int.ofNat (4 * (6 * QBinom.Gj g36 j + 3 * (i * i + i) + 1)) =
    (6 * j + 1) * (6 * j + 1) + 3 * ((2 * Int.ofNat i + 1) * (2 * Int.ofNat i + 1)) := by
  have e := e2G j
  show 4 * (6 * Int.ofNat (QBinom.Gj g36 j) + 3 * (Int.ofNat i * Int.ofNat i + Int.ofNat i) + 1) = _
  calc _ = 12 * (2 * Int.ofNat (QBinom.Gj g36 j)) + 12 * (Int.ofNat i * Int.ofNat i + Int.ofNat i) + 4 := by lib_int
    _ = 12 * (3 * (j * j) + j) + 12 * (Int.ofNat i * Int.ofNat i + Int.ofNat i) + 4 := by rw [e]
    _ = _ := by lib_int

theorem cond_iff (j : Int) (i n : Nat) : 6 * QBinom.Gj g36 j + 3 * (i * i + i) = n ↔
    (6 * j + 1) * (6 * j + 1) + 3 * ((2 * Int.ofNat i + 1) * (2 * Int.ofNat i + 1)) = 4 * Int.ofNat (n + 1) := by
  constructor
  · intro h; rw [← cond_int, h]; rfl
  · intro h
    rw [← cond_int] at h
    have h' : 4 * (6 * QBinom.Gj g36 j + 3 * (i * i + i) + 1) = 4 * (n + 1) := Int.ofNat.inj (show Int.ofNat _ = Int.ofNat (4 * (n + 1)) from h)
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 3) h')

theorem pos_eq (i i1 : Nat) (x : Int) (h1 : 2 * Int.ofNat i + 1 = x ∨ 2 * Int.ofNat i + 1 = -x)
    (h2 : 2 * Int.ofNat i1 + 1 = x ∨ 2 * Int.ofNat i1 + 1 = -x) : i = i1 := by
  have same : 2 * Int.ofNat i + 1 = 2 * Int.ofNat i1 + 1 → i = i1 := fun h =>
    Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) (Nat.succ.inj (Int.ofNat.inj (show Int.ofNat (2 * i + 1) = Int.ofNat (2 * i1 + 1) from h)))
  have opp : 2 * Int.ofNat i + 1 = -(2 * Int.ofNat i1 + 1) → False := fun h => by
    have : Int.ofNat (2 * i + 1 + (2 * i1 + 1)) = Int.ofNat 0 := by
      show (2 * Int.ofNat i + 1) + (2 * Int.ofNat i1 + 1) = 0
      rw [h]; lib_int
    exact Nat.noConfusion (Int.ofNat.inj this)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact same (h1.trans h2.symm)
  · exact absurd (h1.trans (by rw [h2]; lib_int)) opp
  · exact absurd (h1.trans (by rw [h2])) opp
  · exact same (h1.trans h2.symm)

theorem j_eq (j j1 : Int) (h : 6 * j + 1 = 6 * j1 + 1) : j = j1 :=
  HeckeInert.int_cancel' j j1 5 (by
    show j * 6 = j1 * 6
    calc j * 6 = (6 * j + 1) - 1 := by lib_int
      _ = (6 * j1 + 1) - 1 := by rw [h]
      _ = _ := by lib_int)

theorem Gj_ge (j : Int) : Int.natAbs j ≤ QBinom.Gj g36 j := by
  cases j with
  | ofNat k => exact Nat.le_trans (QBinom.ta_ge 0 k) (Nat.le_trans (Nat.le_add_left _ (QBinom.Ta 0 k)) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_add_right _ _)))
  | negSucc k => exact Nat.le_trans (QBinom.tb_ge (k + 1) 0) (Nat.le_add_left _ _)

section
variable (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h3 : 2 * m + 1 + 1 + 1 ≠ 3)
  (a b c : Int) (hab : a * a + 3 * (b * b) = Int.ofNat (2 * m + 1 + 1 + 1)) (hc : a - 1 = 3 * c)
  (r1 r2 : Int) (hr1 : a + b = 2 * r1 + 1) (hr2 : a - b = 2 * r2 + 1)
  (j1 j2 : Int) (i1 i2 : Nat) (hj1 : 6 * j1 + 1 = a - 3 * b) (hj2 : 6 * j2 + 1 = a + 3 * b)
  (hi1 : 2 * Int.ofNat i1 + 1 = a + b ∨ 2 * Int.ofNat i1 + 1 = -(a + b)) (hi2 : 2 * Int.ofNat i2 + 1 = a - b ∨ 2 * Int.ofNat i2 + 1 = -(a - b))
  (hne : j1 ≠ j2)
  (c1 : 6 * QBinom.Gj g36 j1 + 3 * (i1 * i1 + i1) = 2 * m + 1 + 1) (c2 : 6 * QBinom.Gj g36 j2 + 3 * (i2 * i2 + i2) = 2 * m + 1 + 1)

include hpr h3 hab hc hr1 hr2 hj1 hj2 hi1 hi2 hne c1 c2 in
theorem point (j : Int) (i : Nat) :
    Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs j)) (Z.mul (Frobenius.pw Z (Z.neg Z.one) i) (Z.mul (Cheb.emb Z (2 * i + 1))
      (delta Z (6 * QBinom.Gj g36 j + 3 * (i * i + i)) (2 * m + 1 + 1)))) =
    Z.add (Z.mul (delta Z j j1) (Z.mul (delta Z i i1) (a + b))) (Z.mul (delta Z j j2) (Z.mul (delta Z i i2) (a - b))) := by
  rw [pw_neg_one, pw_neg_one, emb_int, show Int.ofNat (2 * i + 1) = 2 * Int.ofNat i + 1 from rfl]
  by_cases hcnd : 6 * QBinom.Gj g36 j + 3 * (i * i + i) = 2 * m + 1 + 1
  · have hd : delta Z (6 * QBinom.Gj g36 j + 3 * (i * i + i)) (2 * m + 1 + 1) = Z.one := by unfold delta; rw [ite_pos' _ _ hcnd]
    have hI := (cond_iff j i _).mp hcnd
    rw [hd]
    rcases rep36 (2 * m + 1) hpr h3 a b hab c hc j i hI with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hjj : j = j1 := j_eq j j1 (hu.trans hj1.symm)
      have hii : i = i1 := pos_eq i i1 (a + b) hv hi1
      have hw := weight j i (a + b) r1 hr1 ⟨-b, by rw [hu]; lib_int⟩ hv
      have hn2 : ¬ j = j2 := fun e => hne (hjj.symm.trans e)
      rw [show delta Z j j1 = Z.one by unfold delta; rw [ite_pos' _ _ hjj], show delta Z i i1 = Z.one by unfold delta; rw [ite_pos' _ _ hii],
        show delta Z j j2 = Z.zero by unfold delta; rw [ite_neg' _ _ hn2]]
      have e : sg2 (Int.natAbs j) * (sg2 i * ((2 * Int.ofNat i + 1) * 1)) = a + b := by
        rw [show (2 * Int.ofNat i + 1) * 1 = 2 * Int.ofNat i + 1 by lib_int]; exact hw
      show sg2 (Int.natAbs j) * (sg2 i * ((2 * Int.ofNat i + 1) * 1)) = 1 * (1 * (a + b)) + 0 * (delta Z i i2 * (a - b))
      rw [e]; lib_int
    · have hjj : j = j2 := j_eq j j2 (hu.trans hj2.symm)
      have hii : i = i2 := pos_eq i i2 (a - b) hv hi2
      have hw := weight j i (a - b) r2 hr2 ⟨b, by rw [hu]; lib_int⟩ hv
      have hn1 : ¬ j = j1 := fun e => hne (e.symm.trans hjj)
      rw [show delta Z j j2 = Z.one by unfold delta; rw [ite_pos' _ _ hjj], show delta Z i i2 = Z.one by unfold delta; rw [ite_pos' _ _ hii],
        show delta Z j j1 = Z.zero by unfold delta; rw [ite_neg' _ _ hn1]]
      have e : sg2 (Int.natAbs j) * (sg2 i * ((2 * Int.ofNat i + 1) * 1)) = a - b := by
        rw [show (2 * Int.ofNat i + 1) * 1 = 2 * Int.ofNat i + 1 by lib_int]; exact hw
      show sg2 (Int.natAbs j) * (sg2 i * ((2 * Int.ofNat i + 1) * 1)) = 0 * (delta Z i i1 * (a + b)) + 1 * (1 * (a - b))
      rw [e]; lib_int
  · have hd : delta Z (6 * QBinom.Gj g36 j + 3 * (i * i + i)) (2 * m + 1 + 1) = Z.zero := by unfold delta; rw [ite_neg' _ _ hcnd]
    rw [hd]
    have t1 : Z.mul (delta Z j j1) (Z.mul (delta Z i i1) (a + b)) = Z.zero := by
      by_cases hj : j = j1
      · by_cases hi : i = i1
        · exact absurd (by rw [hj, hi]; exact c1) hcnd
        · unfold delta; rw [ite_neg' _ _ hi]; lib_ring
      · unfold delta; rw [ite_neg' _ _ hj]; lib_ring
    have t2 : Z.mul (delta Z j j2) (Z.mul (delta Z i i2) (a - b)) = Z.zero := by
      by_cases hj : j = j2
      · by_cases hi : i = i2
        · exact absurd (by rw [hj, hi]; exact c2) hcnd
        · unfold delta; rw [ite_neg' _ _ hi]; lib_ring
      · unfold delta; rw [ite_neg' _ _ hj]; lib_ring
    rw [t1, t2]; lib_ring
end

theorem sum2 (N J : Nat) (j1 j2 : Int) (i1 i2 : Nat) (b1 : Int.natAbs j1 ≤ N) (b2 : Int.natAbs j2 ≤ N) (d1 : i1 < J) (d2 : i2 < J) (x1 x2 : Int) :
    sumK Z (fun j => sumK Z (fun i => Z.add (Z.mul (delta Z j j1) (Z.mul (delta Z i i1) x1)) (Z.mul (delta Z j j2) (Z.mul (delta Z i i2) x2))) (jl J))
      (HeckeMult.zl N) = Z.add x1 x2 := by
  have inner : ∀ j, sumK Z (fun i => Z.add (Z.mul (delta Z j j1) (Z.mul (delta Z i i1) x1)) (Z.mul (delta Z j j2) (Z.mul (delta Z i i2) x2))) (jl J) =
      Z.add (Z.mul (delta Z j j1) x1) (Z.mul (delta Z j j2) x2) := fun j => by
    rw [sumK_add, ← mul_sumK, ← mul_sumK, ← sumK_mul, ← sumK_mul, count_jl i1 J d1, count_jl i2 J d2]; lib_ring
  rw [sumK_ext Z _ _ inner, sumK_add, ← sumK_mul, ← sumK_mul, HeckeMult.count_zl Z j1 N b1, HeckeMult.count_zl Z j2 N b2]; lib_ring

/-- The coefficient of qⁿ in η(6z)⁴, computed in ℤ[q]/(q^(2n+1)). -/
def etaC36 (n : Nat) : Int :=
  Trunc.nth Z (2 * n + 1) ((Trunc.TR Z (2 * n + 1)).mul (Trunc.qe Z (2 * n + 1)) ((Trunc.TR Z (2 * n + 1)).mul
    ((Trunc.TR Z (2 * n + 1)).mul (QBinom.pp (Trunc.TR Z (2 * n + 1)) (Frobenius.pw (Trunc.TR Z (2 * n + 1)) (Trunc.qe Z (2 * n + 1)) 6) (2 * n + 1))
      (QBinom.pp (Trunc.TR Z (2 * n + 1)) (Frobenius.pw (Trunc.TR Z (2 * n + 1)) (Trunc.qe Z (2 * n + 1)) 6) (2 * n + 1)))
    ((Trunc.TR Z (2 * n + 1)).mul (QBinom.pp (Trunc.TR Z (2 * n + 1)) (Frobenius.pw (Trunc.TR Z (2 * n + 1)) (Trunc.qe Z (2 * n + 1)) 6) (2 * n + 1))
      (QBinom.pp (Trunc.TR Z (2 * n + 1)) (Frobenius.pw (Trunc.TR Z (2 * n + 1)) (Trunc.qe Z (2 * n + 1)) 6) (2 * n + 1))))) n

/-- **36a at every prime p ≡ 1 (mod 3)**: [q^p]η(6z)⁴ = −Σ_x χ(x³ + 1) = a_p(y² = x³ + 1). -/
theorem ap36_split (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (N : Nat) (hN : 2 * m + 1 + 1 = 3 * N) :
    etaC36 (2 * m + 1 + 1 + 1) = -CubicJacob.psi m (ZMod.ring (2 * m + 1 + 1)).one := by
  obtain ⟨a, b, hab, ⟨c, hc⟩, hS⟩ := CubicSign.cubic_exact m hpr N hN
  have h3 : 2 * m + 1 + 1 + 1 ≠ 3 := fun h => by
    have hm : 2 * m = 0 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))
    rw [hm] at hN
    cases N with
    | zero => exact Nat.noConfusion hN
    | succ N => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (hN.trans (by lib_nat : 3 * (N + 1) = 3 * N + 1 + 1 + 1))))
  obtain ⟨r1, hr1⟩ := odd_ab m a b hab
  obtain ⟨r2, hr2'⟩ := odd_ab m a (-b) (by rw [show (-b) * (-b) = b * b by lib_int]; exact hab)
  have hr2 : a - b = 2 * r2 + 1 := by rw [show a - b = a + -b by lib_int]; exact hr2'
  obtain ⟨j1, hj1'⟩ := j_of a b c hc r1 hr1 1 (Or.inl rfl)
  obtain ⟨j2, hj2'⟩ := j_of a b c hc r1 hr1 (-1) (Or.inr rfl)
  have hj1 : 6 * j1 + 1 = a - 3 * b := hj1'.symm.trans (by lib_int)
  have hj2 : 6 * j2 + 1 = a + 3 * b := hj2'.symm.trans (by lib_int)
  obtain ⟨i1, hi1⟩ := i_of (a + b) r1 hr1
  obtain ⟨i2, hi2⟩ := i_of (a - b) r2 hr2
  have c1 : 6 * QBinom.Gj g36 j1 + 3 * (i1 * i1 + i1) = 2 * m + 1 + 1 := (cond_iff j1 i1 _).mpr (by
    rw [hj1]; rcases hi1 with h | h <;> rw [h] <;> (rw [← hab]; lib_int))
  have c2 : 6 * QBinom.Gj g36 j2 + 3 * (i2 * i2 + i2) = 2 * m + 1 + 1 := (cond_iff j2 i2 _).mpr (by
    rw [hj2]; rcases hi2 with h | h <;> rw [h] <;> (rw [← hab]; lib_int))
  have hne : j1 ≠ j2 := fun e => by
    have hb : b = 0 := HeckeInert.int_cancel' b 0 5 (by
      show b * 6 = 0 * 6
      calc b * 6 = (a + 3 * b) - (a - 3 * b) := by lib_int
        _ = (6 * j2 + 1) - (6 * j1 + 1) := by rw [hj1, hj2]
        _ = _ := by rw [e]; lib_int)
    rw [hb] at hab
    have hsq : Int.natAbs a * Int.natAbs a = 2 * m + 1 + 1 + 1 :=
      Int.ofNat.inj (show Int.ofNat (Int.natAbs a) * Int.ofNat (Int.natAbs a) = Int.ofNat (2 * m + 1 + 1 + 1) by
        rw [← sq_natAbs]; exact (show a * a = a * a + 3 * (0 * 0) by lib_int).trans hab)
    cases hpr (Int.natAbs a) ⟨Int.natAbs a, hsq.symm⟩ with
    | inl h1 => rw [h1] at hsq; exact Nat.noConfusion (Nat.succ.inj hsq.symm |>.trans rfl |> fun e => (show 2 * m + 1 + 1 = 0 from e))
    | inr h1 =>
      rw [h1] at hsq
      have : 1 = 2 * m + 1 + 1 + 1 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) (hsq.trans (Nat.mul_one _).symm).symm
      exact Nat.noConfusion (Nat.succ.inj this |>.symm |> fun e => (show 2 * m + 1 + 1 = 0 from e))
  have hle : ∀ (j : Int) (i : Nat), 6 * QBinom.Gj g36 j + 3 * (i * i + i) = 2 * m + 1 + 1 →
      Int.natAbs j ≤ 2 * (2 * (2 * m + 1 + 1 + 1) + 1) ∧ i < 2 * (2 * (2 * m + 1 + 1 + 1) + 1) + 2 := fun j i h => by
    have hG : QBinom.Gj g36 j ≤ 2 * m + 1 + 1 :=
      Nat.le_trans (Nat.le_add_right _ (5 * QBinom.Gj g36 j + 3 * (i * i + i))) (Nat.le_of_eq ((by lib_nat : QBinom.Gj g36 j + (5 * QBinom.Gj g36 j + 3 * (i * i + i)) = 6 * QBinom.Gj g36 j + 3 * (i * i + i)).trans h))
    have hI : i ≤ 2 * m + 1 + 1 :=
      Nat.le_trans (Nat.le_add_left i (i * i + 2 * (i * i + i) + 6 * QBinom.Gj g36 j)) (Nat.le_of_eq ((by lib_nat : i * i + 2 * (i * i + i) + 6 * QBinom.Gj g36 j + i = 6 * QBinom.Gj g36 j + 3 * (i * i + i)).trans h))
    exact ⟨Nat.le_trans (Gj_ge j) (Nat.le_trans hG (Nat.le_trans (Nat.le_add_right _ (6 * m + 12)) (Nat.le_of_eq (by lib_nat)))),
      Nat.lt_of_le_of_lt hI (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_add_right _ (6 * m + 13)) (Nat.le_of_eq (by lib_nat))))⟩
  have hn : 2 * m + 1 + 1 + 1 < 2 * (2 * m + 1 + 1 + 1) + 1 :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_add_right _ (2 * m + 3)) (Nat.le_of_eq (by lib_nat)))
  let F : Nat → Int := fun e => sumK Z (fun i => Z.mul (Frobenius.pw Z (Z.neg Z.one) i) (Z.mul (Cheb.emb Z (2 * i + 1))
    (delta Z (6 * e + 3 * (i * i + i)) (2 * m + 1 + 1)))) (jl (2 * (2 * (2 * m + 1 + 1 + 1) + 1) + 2))
  calc etaC36 (2 * m + 1 + 1 + 1)
      = sumK Z (fun m' => Z.mul (F (g36 (2 * (2 * (2 * m + 1 + 1 + 1) + 1)) m')) (Frobenius.pw Z (Z.neg Z.one) m'))
          (jl (2 * (2 * (2 * (2 * m + 1 + 1 + 1) + 1)) + 1)) := coef36 _ (2 * m + 1 + 1) hn
    _ = QBinom.es Z (fun m' => F (g36 (2 * (2 * (2 * m + 1 + 1 + 1) + 1)) m')) (Z.neg Z.one) (2 * (2 * (2 * (2 * m + 1 + 1 + 1) + 1)) + 1) :=
          (es_jl _ _).symm
    _ = Z.mul (Frobenius.pw Z (Z.neg Z.one) (2 * (2 * (2 * m + 1 + 1 + 1) + 1))) (QBinom.Bg Z F g36 (2 * (2 * (2 * m + 1 + 1 + 1) + 1))) :=
          QBinom.gzg Z F g36 g36_shift _
    _ = QBinom.Bg Z F g36 (2 * (2 * (2 * m + 1 + 1 + 1) + 1)) := by rw [QBinom.pm_even]; lib_ring
    _ = sumK Z (fun j => sumK Z (fun i => Z.add (Z.mul (delta Z j j1) (Z.mul (delta Z i i1) (a + b)))
          (Z.mul (delta Z j j2) (Z.mul (delta Z i i2) (a - b)))) (jl (2 * (2 * (2 * m + 1 + 1 + 1) + 1) + 2))) (HeckeMult.zl (2 * (2 * (2 * m + 1 + 1 + 1) + 1))) := by
          apply sumK_ext; intro j
          show Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs j)) (F (QBinom.Gj g36 j)) = _
          rw [mul_sumK]
          exact sumK_ext Z _ _ (fun i => point m hpr h3 a b c hab hc r1 r2 hr1 hr2 j1 j2 i1 i2 hj1 hj2 hi1 hi2 hne c1 c2 j i) _
    _ = Z.add (a + b) (a - b) := sum2 _ _ j1 j2 i1 i2 (hle j1 i1 c1).1 (hle j2 i2 c2).1 (hle j1 i1 c1).2 (hle j2 i2 c2).2 _ _
    _ = _ := by rw [show -CubicJacob.psi m (ZMod.ring (2 * m + 1 + 1)).one = 2 * a from hS]; show (a + b) + (a - b) = 2 * a; lib_int

end Hecke36

#print axioms Hecke36.g36_shift
#print axioms Hecke36.e2G
#print axioms Hecke36.cond_int
#print axioms Hecke36.cond_iff
#print axioms Hecke36.pos_eq
#print axioms Hecke36.j_eq
#print axioms Hecke36.Gj_ge
#print axioms Hecke36.point
#print axioms Hecke36.sum2
#print axioms Hecke36.ap36_split
