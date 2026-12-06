/-
  lang/All11wI — T51 (11a weight-one factor, the inner step; port of lang/All27wI): **for each (j, k) the signed term of the
  double sum equals the signed (b, c)-count it hits**:
    H11 n b c = [N((6c + 1 − b) + bω) = n + 1],   S11 = Σ_(b, c ∈ zl N) r11(b, c, j, k)·sg(b)·H11
    sg_sub   sg j·sg k = sg(k − j)            (parity of k − j, ColCert10.ediv; Sign27w.sign_even/sign_odd)
    inner11  S11 = sg j·(sg k·δ(22G(k) + 2G(j), n))     (N ≥ 2(n + 1))
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import W1.lang.All11wE
import W1.lang.All27wI
import W1.lang.Coef11w
import W1.lib.RingTac
import W1.lib.IntRing
import W1.lib.Semi

namespace All11w

open DetChain YMChain FiniteRecChain HeckeMult
open All27w (sg pt_sum zero_sum)

def H11 (n : Nat) (b c : Int) : Int := if nrm (6 * c + 1 - b) b = Int.ofNat (n + 1) then Z.one else Z.zero

def S11 (n N : Nat) (j k : Int) : Int :=
  sumK Z (fun b => sumK Z (fun c => Z.mul (r11 b c j k) (Z.mul (sg b) (H11 n b c))) (zl N)) (zl N)

/-- **sg j·sg k = sg(k − j).** -/
theorem sg_sub (j k : Int) : Z.mul (sg j) (sg k) = sg (k - j) := by
  obtain ⟨q, r, t, hrt, hq⟩ := ColCert10.ediv 1 (k - j)
  cases r with
  | zero =>
    have hk : k - j = 2 * q := by
      calc k - j = ((0 : Nat) : Int) + ((1 + 1 : Nat) : Int) * q := hq
        _ = 2 * q := by show (0 : Int) + 2 * q = _; lib_int
    rw [All27w.sign_even j k q hk, hk, show 2 * q = 0 + 2 * q by lib_int, All27w.sg_even 0 q]
    rfl
  | succ r =>
    cases r with
    | zero =>
      have hk : k - j = 2 * q + 1 := by
        calc k - j = ((0 + 1 : Nat) : Int) + ((1 + 1 : Nat) : Int) * q := hq
          _ = 2 * q + 1 := by show (1 : Int) + 2 * q = _; lib_int
      rw [All27w.sign_odd j k q hk, hk, show 2 * q + 1 = 1 + 2 * q by lib_int, All27w.sg_even 1 q]
      rfl
    | succ r' =>
      exfalso
      have h2 : r' + t + 1 = 0 := Nat.succ.inj ((show r' + t + 1 + 1 = r' + 1 + 1 + t by lib_nat).trans hrt)
      nomatch h2

/-- the exponent of (j, k) as the norm of its α. -/
theorem nrm_jk (j k : Int) :
    nrm (6 * k + 1 - (k - j)) (k - j) = 1 + Int.ofNat (2 * QBinom.Gj Hecke36.g36 j + 22 * QBinom.Gj Hecke36.g36 k) := by
  rw [Trunc.exp11 j k]
  have e := exp_jk (k - j) k
  rw [show k - (k - j) = j by lib_int] at e
  rw [← e]
  lib_int

/-- **the inner identity.** -/
theorem inner11 (n N : Nat) (hN : 2 * (n + 1) ≤ N) (j k : Int) :
    S11 n N j k = Z.mul (sg j) (Z.mul (sg k) (delta Z (22 * QBinom.Gj Hecke36.g36 k + 2 * QBinom.Gj Hecke36.g36 j) n)) := by
  have h0 : R11 (k - j) k j k := ⟨rfl, rfl⟩
  have hpt : ∀ b c, r11 b c j k = Z.mul (delta Z b (k - j)) (delta Z c k) := fun b c => by
    unfold r11
    by_cases hr : R11 b c j k
    · have hb : b = k - j := hr.2.symm
      have hc : c = k := hr.1.symm
      rw [ite_pos' _ _ hr]; unfold delta; rw [ite_pos' _ _ hb, ite_pos' _ _ hc]; rfl
    · rw [ite_neg' _ _ hr]
      by_cases hb : b = k - j
      · by_cases hc : c = k
        · exact absurd (show R11 b c j k by rw [hb, hc]; exact h0) hr
        · unfold delta; rw [ite_neg' _ _ hc]; show (0 : Int) = _ * 0; lib_int
      · unfold delta; rw [ite_neg' _ _ hb]; show (0 : Int) = 0 * _; lib_int
  have hpt' : ∀ b c, Z.mul (r11 b c j k) (Z.mul (sg b) (H11 n b c)) =
      Z.mul (Z.mul (delta Z b (k - j)) (delta Z c k)) (Z.mul (sg b) (H11 n b c)) := fun b c => by rw [hpt b c]
  unfold S11
  rw [sumK_ext Z _ _ (fun b => sumK_ext Z _ _ (fun c => hpt' b c) _)]
  have hval := nrm_jk j k
  by_cases hC : 22 * QBinom.Gj Hecke36.g36 k + 2 * QBinom.Gj Hecke36.g36 j = n
  · have he : 1 + j * (3 * j + 1) + 11 * (k * (3 * k + 1)) = Int.ofNat (n + 1) := by
      rw [show 1 + j * (3 * j + 1) + 11 * (k * (3 * k + 1)) = 1 + 3 * (j * j) + j + 33 * (k * k) + 11 * k by lib_int,
        ← Trunc.exp11 j k, Nat.add_comm (2 * QBinom.Gj Hecke36.g36 j), hC]
      show Int.ofNat (1 + n) = Int.ofNat (n + 1)
      rw [Nat.add_comm]
    obtain ⟨bj, bk⟩ := Bij11wB.box_bound j k (n + 1) he
    have bkj : Int.natAbs (k - j) ≤ 2 * (n + 1) :=
      Nat.le_trans (AbsTri.abs_sub k j) (Nat.le_trans (Nat.add_le_add bk bj) (Nat.le_of_eq (by lib_nat)))
    rw [pt_sum N (fun b c => Z.mul (sg b) (H11 n b c)) _ _ (Nat.le_trans bkj hN)
      (Nat.le_trans bk (Nat.le_trans (Nat.le_add_left (n + 1) (n + 1)) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) hN)))]
    show Z.mul (sg (k - j)) (H11 n (k - j) k) = _
    unfold H11
    rw [ite_pos' _ _ (hval.trans (by rw [Nat.add_comm (2 * QBinom.Gj Hecke36.g36 j), hC]; show Int.ofNat (1 + n) = Int.ofNat (n + 1); rw [Nat.add_comm]))]
    unfold delta; rw [ite_pos' _ _ hC, ← sg_sub j k]
    lib_ring
  · have hz : ∀ b c, Z.mul (Z.mul (delta Z b (k - j)) (delta Z c k)) (Z.mul (sg b) (H11 n b c)) = Z.zero := fun b c => by
      by_cases hb : b = k - j
      · by_cases hc : c = k
        · rw [hb, hc]; unfold H11
          rw [ite_neg' _ _ (fun hh => hC (by
            have h1 : 1 + Int.ofNat (22 * QBinom.Gj Hecke36.g36 k + 2 * QBinom.Gj Hecke36.g36 j) = Int.ofNat (n + 1) := by
              rw [Nat.add_comm (22 * QBinom.Gj Hecke36.g36 k)]
              exact hval.symm.trans hh
            exact Nat.succ.inj ((Nat.add_comm _ 1).trans (Int.ofNat.inj (show Int.ofNat (1 + _) = Int.ofNat (n + 1) from h1)))))]
          lib_ring
        · unfold delta; rw [ite_neg' _ _ hc]; lib_ring
      · unfold delta; rw [ite_neg' _ _ hb]; lib_ring
    rw [zero_sum N _ hz]
    unfold delta; rw [ite_neg' _ _ hC]; lib_ring

end All11w

#print axioms All11w.H11
#print axioms All11w.S11
#print axioms All11w.sg_sub
#print axioms All11w.nrm_jk
#print axioms All11w.inner11
