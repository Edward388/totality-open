/-
  lang/LucMul — T43, cycle 492: the Lucas splitting U_{mn}(s) = U_m(s)·U_n(V_m(s)) in ℕ (the analogue of TwoPrime.gN_split).

  U_k = (lu t k).1, V_k = (cd t k).1 (= C_k(s)), s = t + 2.
    add_rc      a + c = b + c ⇒ a = b   (core Nat.add_right_cancel uses propext)
    lu_add      U_{j+2m} + U_j = U_{j+m}·V_m          (two-step induction on m: V_0 = 2, V_1 = s, V_{m+2} + V_m = s·V_{m+1})
    lu_mul      V_m = t' + 2 ⇒ U_{mn}(s) = U_m(s)·U_n(t' + 2)   (two-step induction on n)
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.LucU

namespace Cheb

open FTAChain

theorem add_rc (c : Nat) : ∀ a b, a + c = b + c → a = b := by
  induction c with
  | zero => intro a b h; exact h
  | succ c ih => intro a b h; exact ih a b (Nat.succ.inj h)

theorem lu_add2 (t : Nat) : ∀ m, (∀ j, (lu t (j + m + m)).1 + (lu t j).1 = (lu t (j + m)).1 * (cd t m).1) ∧
    (∀ j, (lu t (j + (m + 1) + (m + 1))).1 + (lu t j).1 = (lu t (j + (m + 1))).1 * (cd t (m + 1)).1)
  | 0 => by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · show (lu t j).1 + (lu t j).1 = (lu t j).1 * 2
      generalize (lu t j).1 = u; lib_nat
    · rw [show j + (0 + 1) + (0 + 1) = j + 2 by lib_nat, lu_rec]
      show (t + 2) * (lu t (j + 1)).1 = (lu t (j + 1)).1 * (2 + t)
      generalize (lu t (j + 1)).1 = u; lib_nat
  | m + 1 => by
    obtain ⟨P0, P1⟩ := lu_add2 t m
    refine ⟨P1, fun j => ?_⟩
    have A := P1 (j + 1)
    have B := P0 (j + 2)
    have R1 := lu_rec t (j + m + m + 2)
    have R2 := lu_rec t j
    have R3 := rec2 t m
    rw [show j + 1 + (m + 1) + (m + 1) = j + m + m + 2 + 1 by lib_nat, show j + 1 + (m + 1) = j + m + 2 by lib_nat] at A
    rw [show j + 2 + m + m = j + m + m + 2 by lib_nat, show j + 2 + m = j + m + 2 by lib_nat] at B
    rw [show j + (m + 1 + 1) + (m + 1 + 1) = j + m + m + 2 + 2 by lib_nat, show j + (m + 1 + 1) = j + m + 2 by lib_nat]
    generalize (lu t (j + m + m + 2 + 2)).1 = a4 at R1 ⊢
    generalize (lu t (j + m + m + 2 + 1)).1 = a3 at R1 A
    generalize (lu t (j + m + m + 2)).1 = a2 at R1 B
    generalize (lu t (j + 2)).1 = b2 at R2 B
    generalize (lu t (j + 1)).1 = b1 at R2 A
    generalize (lu t j).1 = b0 at R2 ⊢
    generalize (lu t (j + m + 2)).1 = c at A B ⊢
    generalize (cd t (m + 1 + 1)).1 = v2 at R3 ⊢
    generalize (cd t (m + 1)).1 = v1 at R3 A
    generalize (cd t m).1 = v0 at R3 B
    apply add_rc (a2 + b2)
    calc a4 + b0 + (a2 + b2) = (a4 + a2) + (b2 + b0) := by lib_nat
      _ = (t + 2) * a3 + (t + 2) * b1 := by rw [R1, R2]
      _ = (t + 2) * (a3 + b1) := by lib_nat
      _ = (t + 2) * (c * v1) := by rw [A]
      _ = c * ((t + 2) * v1) := by lib_nat
      _ = c * (v2 + v0) := by rw [R3]
      _ = c * v2 + c * v0 := by lib_nat
      _ = c * v2 + (a2 + b2) := by rw [B]

theorem lu_add (t m j : Nat) : (lu t (j + m + m)).1 + (lu t j).1 = (lu t (j + m)).1 * (cd t m).1 := (lu_add2 t m).1 j

theorem lu_mul2 (t t' m : Nat) (hv : (cd t m).1 = t' + 2) : ∀ n,
    (lu t (m * n)).1 = (lu t m).1 * (lu t' n).1 ∧ (lu t (m * (n + 1))).1 = (lu t m).1 * (lu t' (n + 1)).1
  | 0 => by
    refine ⟨?_, ?_⟩
    · show 0 = (lu t m).1 * 0; rfl
    · show (lu t (m * 1)).1 = (lu t m).1 * (0 + 1)
      rw [Nat.mul_one, Nat.zero_add, Nat.mul_one]
  | n + 1 => by
    obtain ⟨h0, h1⟩ := lu_mul2 t t' m hv n
    refine ⟨h1, ?_⟩
    have L := lu_add t m (m * n)
    rw [show m * n + m + m = m * (n + 1 + 1) by lib_nat, show m * n + m = m * (n + 1) by lib_nat, hv, h0, h1] at L
    have R := lu_rec t' n
    apply add_rc ((lu t m).1 * (lu t' n).1)
    rw [L]
    generalize (lu t m).1 = um at R ⊢
    generalize (lu t' (n + 2)).1 = x2 at R ⊢
    generalize (lu t' (n + 1)).1 = x1 at R ⊢
    generalize (lu t' n).1 = x0 at R ⊢
    calc um * x1 * (t' + 2) = um * ((t' + 2) * x1) := by lib_nat
      _ = um * (x2 + x0) := by rw [R]
      _ = um * x2 + um * x0 := by lib_nat

theorem lu_mul (t t' m n : Nat) (hv : (cd t m).1 = t' + 2) : (lu t (m * n)).1 = (lu t m).1 * (lu t' n).1 :=
  (lu_mul2 t t' m hv n).1

end Cheb

#print axioms Cheb.add_rc
#print axioms Cheb.lu_add2
#print axioms Cheb.lu_add
#print axioms Cheb.lu_mul2
#print axioms Cheb.lu_mul
