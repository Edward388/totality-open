/-
  lang/Sign27w — T47, cycle 827 (27a weight-one factor, the sign): **(−1)^(|j| + |k|) is +1 when k − j is even and −1 when odd**:
    sg            sg j = (−1)^|j|
    sg_succ       sg (j + 1) = −sg j        (cases on the Int constructors)
    sg_pred       sg (j − 1) = −sg j
    sg_addN, sg_subN, sg_even   sg (j + 2y) = sg j
    sg_sq         sg j · sg j = 1
    sign_even     k − j = 2y ⇒ sg j · sg k = 1
    sign_odd      k − j = 2e + 1 ⇒ sg j · sg k = −1
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.Inner27w
import W1.lib.RingTac
import W1.lib.IntRing

namespace All27w

open Frobenius

def sg (j : Int) : Int := pw Z (Z.neg Z.one) (Int.natAbs j)

theorem sg_succ (j : Int) : sg (j + 1) = Z.neg (sg j) := by
  cases j with
  | ofNat m =>
    show pw Z (Z.neg Z.one) (m + 1) = Z.neg (pw Z (Z.neg Z.one) m)
    show Z.mul (pw Z (Z.neg Z.one) m) (Z.neg Z.one) = Z.neg (pw Z (Z.neg Z.one) m)
    lib_ring
  | negSucc m =>
    cases m with
    | zero =>
      show pw Z (Z.neg Z.one) 0 = Z.neg (pw Z (Z.neg Z.one) 1)
      show Z.one = Z.neg (Z.mul Z.one (Z.neg Z.one))
      lib_ring
    | succ m =>
      show pw Z (Z.neg Z.one) (m + 1) = Z.neg (pw Z (Z.neg Z.one) (m + 1 + 1))
      show pw Z (Z.neg Z.one) (m + 1) = Z.neg (Z.mul (pw Z (Z.neg Z.one) (m + 1)) (Z.neg Z.one))
      lib_ring

theorem sg_pred (j : Int) : sg (j - 1) = Z.neg (sg j) := by
  have h := sg_succ (j - 1)
  rw [show j - 1 + 1 = j by lib_int] at h
  calc sg (j - 1) = Z.neg (Z.neg (sg (j - 1))) := by lib_ring
    _ = Z.neg (sg j) := by rw [h]

theorem sg_addN (j : Int) : ∀ n : Nat, sg (j + Int.ofNat (2 * n)) = sg j
  | 0 => by rw [show j + Int.ofNat (2 * 0) = j by show j + 0 = j; lib_int]
  | n + 1 => by
    rw [show j + Int.ofNat (2 * (n + 1)) = j + Int.ofNat (2 * n) + 1 + 1 by
          show j + (2 * Int.ofNat n + 2) = j + 2 * Int.ofNat n + 1 + 1; lib_int,
      sg_succ, sg_succ, sg_addN j n]
    lib_ring

theorem sg_subN (j : Int) : ∀ n : Nat, sg (j - Int.ofNat (2 * n)) = sg j
  | 0 => by rw [show j - Int.ofNat (2 * 0) = j by show j - 0 = j; lib_int]
  | n + 1 => by
    rw [show j - Int.ofNat (2 * (n + 1)) = j - Int.ofNat (2 * n) - 1 - 1 by
          show j - (2 * Int.ofNat n + 2) = j - 2 * Int.ofNat n - 1 - 1; lib_int,
      sg_pred, sg_pred, sg_subN j n]
    lib_ring

theorem sg_even (j y : Int) : sg (j + 2 * y) = sg j := by
  cases y with
  | ofNat n =>
    show sg (j + 2 * Int.ofNat n) = sg j
    rw [show j + 2 * Int.ofNat n = j + Int.ofNat (2 * n) from rfl]
    exact sg_addN j n
  | negSucc n =>
    have e1 : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    have e2 : Int.ofNat (2 * (n + 1)) = 2 * Int.ofNat (n + 1) := rfl
    rw [show j + 2 * Int.negSucc n = j - Int.ofNat (2 * (n + 1)) by rw [e1, e2]; lib_int]
    exact sg_subN j (n + 1)

theorem sg_sq (j : Int) : Z.mul (sg j) (sg j) = Z.one := by
  show Z.mul (pw Z (Z.neg Z.one) (Int.natAbs j)) (pw Z (Z.neg Z.one) (Int.natAbs j)) = Z.one
  generalize Int.natAbs j = n
  induction n with
  | zero => show Z.mul Z.one Z.one = Z.one; lib_ring
  | succ n ih =>
    show Z.mul (Z.mul (pw Z (Z.neg Z.one) n) (Z.neg Z.one)) (Z.mul (pw Z (Z.neg Z.one) n) (Z.neg Z.one)) = Z.one
    calc Z.mul (Z.mul (pw Z (Z.neg Z.one) n) (Z.neg Z.one)) (Z.mul (pw Z (Z.neg Z.one) n) (Z.neg Z.one))
        = Z.mul (pw Z (Z.neg Z.one) n) (pw Z (Z.neg Z.one) n) := by lib_ring
      _ = Z.one := ih

theorem sign_even (j k y : Int) (h : k - j = 2 * y) : Z.mul (sg j) (sg k) = Z.one := by
  rw [show k = j + 2 * y by
        calc k = (k - j) + j := by lib_int
          _ = 2 * y + j := by rw [h]
          _ = j + 2 * y := by lib_int,
    sg_even]
  exact sg_sq j

theorem sign_odd (j k e : Int) (h : k - j = 2 * e + 1) : Z.mul (sg j) (sg k) = Z.neg Z.one := by
  rw [show k = j + 2 * e + 1 by
        calc k = (k - j) + j := by lib_int
          _ = 2 * e + 1 + j := by rw [h]
          _ = j + 2 * e + 1 := by lib_int,
    sg_succ, sg_even]
  calc Z.mul (sg j) (Z.neg (sg j)) = Z.neg (Z.mul (sg j) (sg j)) := by lib_ring
    _ = Z.neg Z.one := by rw [sg_sq]

end All27w

#print axioms All27w.sg_succ
#print axioms All27w.sg_pred
#print axioms All27w.sg_addN
#print axioms All27w.sg_subN
#print axioms All27w.sg_even
#print axioms All27w.sg_sq
#print axioms All27w.sign_even
#print axioms All27w.sign_odd
