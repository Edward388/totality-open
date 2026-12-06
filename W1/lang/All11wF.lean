/-
  lang/All11wF — T51: **11a, the weight-one factor at every exponent** (port of lang/All27wF):
    [q^(n+1)] η(2z)η(22z) = Σ_(b, c ∈ zl(2(n + 1))) (−1)^|b| [N((6c + 1 − b) + bω) = n + 1],
  i.e. the signed count of α = a + bω ∈ ℤ[(1 + √−11)/2] with N α = n + 1 and a + b ≡ 1 (mod 6).
    col11      for each (b, c) the (j, k)-count is 1 or the indicator is 0 (All11wE.count11)
    c11        the signed count
    eta11w     the theorem (dbl11, inner11, swap4)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.All11wI
import W1.lang.Dbl11w
import W1.lang.All27wF
import W1.lib.RingTac
import W1.lib.Semi
import W1.lib.IntRing

namespace All11w

open DetChain YMChain FiniteRecChain HeckeMult
open All27w (sg zero_sum swap4)

theorem col11 (n M : Nat) (hM : n + 1 ≤ 2 * M) (b c : Int) :
    sumK Z (fun j => sumK Z (fun k => Z.mul (r11 b c j k) (Z.mul (sg b) (H11 n b c))) (zl (2 * M))) (zl (2 * M)) =
      Z.mul (sg b) (H11 n b c) := by
  by_cases h : nrm (6 * c + 1 - b) b = Int.ofNat (n + 1)
  · rw [sumK_ext Z _ _ (fun j => (sumK_mul Z (Z.mul (sg b) (H11 n b c)) (fun k => r11 b c j k) (zl (2 * M))).symm),
      ← sumK_mul, count11 (n + 1) (2 * M) b c h hM]
    lib_ring
  · unfold H11; rw [ite_neg' _ _ h]
    rw [show Z.mul (sg b) Z.zero = Z.zero from by show sg b * 0 = 0; lib_int]
    exact zero_sum (2 * M) (fun j k => Z.mul (r11 b c j k) Z.zero)
      (fun j k => by show r11 b c j k * 0 = 0; lib_int)

/-- the signed count. -/
def c11 (n N : Nat) : Int := sumK Z (fun b => sumK Z (fun c => Z.mul (sg b) (H11 n b c)) (zl N)) (zl N)

/-- **11a: [q^(n+1)] η(2z)η(22z) = c11.** -/
theorem eta11w (n : Nat) :
    Trunc.nth Z (n + 2) ((Trunc.TR Z (n + 2)).mul (Trunc.qe Z (n + 2)) ((Trunc.TR Z (n + 2)).mul
      (QBinom.pp (Trunc.TR Z (n + 2)) (Frobenius.pw (Trunc.TR Z (n + 2)) (Trunc.qe Z (n + 2)) 2) (n + 2))
      (QBinom.pp (Trunc.TR Z (n + 2)) (Frobenius.pw (Trunc.TR Z (n + 2)) (Trunc.qe Z (n + 2)) 22) (n + 2)))) (n + 1) =
    c11 n (2 * (n + 1)) := by
  have hN : 2 * (n + 1) ≤ 2 * (n + 1) := Nat.le_refl _
  have hM : n + 1 ≤ 2 * (n + 2) := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_left _ (n + 2)) (Nat.le_of_eq (by lib_nat)))
  rw [Hecke36.dbl11 (n + 2) n (Nat.lt_succ_self _)]
  unfold Hecke36.dbl11d
  have hj : ∀ j, Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs j))
      (sumK Z (fun k => Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs k))
        (delta Z (22 * QBinom.Gj Hecke36.g36 k + 2 * QBinom.Gj Hecke36.g36 j) n)) (zl (2 * (n + 2)))) =
      sumK Z (fun k => S11 n (2 * (n + 1)) j k) (zl (2 * (n + 2))) := fun j => by
    rw [mul_sumK]
    exact sumK_ext Z _ _ (fun k => (inner11 n (2 * (n + 1)) hN j k).symm) (zl (2 * (n + 2)))
  rw [sumK_ext Z _ _ hj]
  unfold S11
  rw [swap4 (fun j k b c => Z.mul (r11 b c j k) (Z.mul (sg b) (H11 n b c))) (zl (2 * (n + 2))) (zl (2 * (n + 2))) (zl (2 * (n + 1))) (zl (2 * (n + 1)))]
  exact sumK_ext Z _ _ (fun b => sumK_ext Z _ _ (fun c => col11 n (n + 2) hM b c) (zl (2 * (n + 1)))) (zl (2 * (n + 1)))

end All11w

#print axioms All11w.col11
#print axioms All11w.c11
#print axioms All11w.eta11w
