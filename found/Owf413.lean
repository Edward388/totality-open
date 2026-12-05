/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 413. found/Owf413 -- the arithmetic that closes the counting condition (T332,
  Liu--Pass forward for general one-way functions, B6 7).

  With A = #(Ev, T o G), gQ <= A, u = #(O, T) <= R X, |Sd| 2 = R X, cE = Kl R the event size,
  cE <= cQ + hv, 64 hv <= 7 cE (heavy outputs, K0 = 63) and 16 2^N <= E' cE, the hybrid bound
      A X 64 E' <= 64 u Kl E' + 2 Kl R X E' + 64 2^N X
  gives the condition of Owf407.fwd_coreS:
      8 |Sd| gQ <= 4 u cQ + 2 |Sd| cQ.
    * small: 64 E' hv + 2 cE E' + 64 P <= 16 E' cQ;
    * hf_arith.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf412

namespace Found.Owf413

theorem small (E cE cQ hv P : Nat) (hc : cE <= cQ + hv) (hh : hv * 64 <= 7 * cE) (hP : 16 * P <= E * cE) :
    64 * E * hv + 2 * cE * E + 64 * P <= 16 * E * cQ := by
  have h1 : 64 * E * hv <= 7 * E * cE := by
    have := Nat.mul_le_mul_left E hh
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans this (Nat.le_of_eq ?_))
    · lib_nat
    · lib_nat
  have h2 : 64 * P <= 4 * E * cE := by
    have := Nat.mul_le_mul_left 4 hP
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans this (Nat.le_of_eq ?_))
    · lib_nat
    · lib_nat
  have h3 : 64 * E * hv + 2 * cE * E + 64 * P <= 13 * (E * cE) := by
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add h1 (Nat.le_refl (2 * cE * E))) h2) (Nat.le_of_eq ?_)
    lib_nat
  have h4 : 64 * cE <= 64 * cQ + 7 * cE := by
    refine Nat.le_trans (Nat.mul_le_mul_left 64 hc) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add_left hh _))
    lib_nat
  have h5 : 57 * cE <= 64 * cQ := by
    have e : 64 * cE = 57 * cE + 7 * cE := by lib_nat
    rw [e] at h4
    exact Found.Owf117.cancel_r _ _ _ h4
  have a1 : 64 * (64 * E * hv + 2 * cE * E + 64 * P) <= 832 * (E * cE) :=
    Nat.le_trans (Nat.mul_le_mul_left 64 h3) (Nat.le_of_eq (by lib_nat))
  have a2 : 832 * (E * cE) <= 912 * (E * cE) := Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl)
  have a3 : 912 * (E * cE) = 16 * E * (57 * cE) := by lib_nat
  have a4 : 16 * E * (57 * cE) <= 16 * E * (64 * cQ) := Nat.mul_le_mul_left _ h5
  have h6 : 64 * (64 * E * hv + 2 * cE * E + 64 * P) <= 64 * (16 * E * cQ) :=
    Nat.le_trans a1 (Nat.le_trans a2 (by rw [a3]; exact Nat.le_trans a4 (Nat.le_of_eq (by lib_nat))))
  exact Nat.le_of_mul_le_mul_left h6 (Nat.succ_pos 63)

theorem i1 (Sd A X E k : Nat) : 8 * Sd * A * (k * E * X) = 8 * Sd * (A * X * k * E) := by lib_nat

theorem i2 (Sd u Kl E R X P k : Nat) : 8 * Sd * (k * u * Kl * E + 2 * Kl * R * X * E + k * P * X) =
    4 * k * u * Kl * E * (Sd * 2) + 16 * Sd * (Kl * R) * X * E + 8 * k * Sd * P * X := by lib_nat

theorem i3 (u Kl E R X k : Nat) : 4 * k * u * Kl * E * (R * X) = 4 * k * E * X * u * (Kl * R) := by lib_nat

theorem i4 (E X u cQ hv k : Nat) : 4 * k * E * X * u * (cQ + hv) = 4 * k * E * X * u * cQ + 4 * k * E * X * u * hv := by
  lib_nat

theorem i6 (E X Sd hv k : Nat) : 4 * k * E * X * (Sd * 2) * hv = 8 * k * E * X * Sd * hv := by lib_nat

theorem i7 (Sd X E cE hv P k : Nat) : 8 * k * E * X * Sd * hv + 16 * Sd * cE * X * E + 8 * k * Sd * P * X =
    8 * Sd * X * (k * E * hv + 2 * cE * E + k * P) := by lib_nat

theorem i8 (Sd X E cQ : Nat) : 8 * Sd * X * (16 * E * cQ) = 2 * 64 * E * X * Sd * cQ := by lib_nat

theorem i9 (a b c d : Nat) : a + b + c + d = a + (b + c + d) := by lib_nat

theorem i10 (E X u cQ Sd k : Nat) :
    4 * k * E * X * u * cQ + 2 * k * E * X * Sd * cQ = (4 * u * cQ + 2 * Sd * cQ) * (k * E * X) := by
  lib_nat

theorem hf_arith (Sd gQ A u cQ cE hv Kl R X P E : Nat) (hX : 1 <= X) (hE : 1 <= E)
    (ha : A * X * 64 * E <= 64 * u * Kl * E + 2 * Kl * R * X * E + 64 * P * X)
    (hb : gQ <= A) (hcE : cE = Kl * R) (hc : cE <= cQ + hv) (hh : hv * 64 <= 7 * cE)
    (hu : u <= R * X) (hS : Sd * 2 = R * X) (hP : 16 * P <= E * cE) :
    8 * Sd * gQ <= 4 * u * cQ + 2 * Sd * cQ := by
  have s1 : 8 * Sd * gQ * (64 * E * X) <= 8 * Sd * (A * X * 64 * E) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)) (Nat.le_of_eq (i1 Sd A X E 64))
  have s2 := Nat.le_trans s1 (Nat.mul_le_mul_left (8 * Sd) ha)
  rw [i2, hS, i3, <- hcE] at s2
  have s4 : 4 * 64 * E * X * u * cE <= 4 * 64 * E * X * u * cQ + 4 * 64 * E * X * u * hv :=
    Nat.le_trans (Nat.mul_le_mul_left _ hc) (Nat.le_of_eq (i4 E X u cQ hv 64))
  have s5 : 4 * 64 * E * X * u * hv <= 8 * 64 * E * X * Sd * hv := by
    have := Nat.mul_le_mul_right hv (Nat.mul_le_mul_left (4 * 64 * E * X) hu)
    refine Nat.le_trans this (Nat.le_of_eq ?_)
    rw [<- hS, i6]
  have s6 : 8 * 64 * E * X * Sd * hv + 16 * Sd * cE * X * E + 8 * 64 * Sd * P * X <= 2 * 64 * E * X * Sd * cQ := by
    rw [i7, <- i8]
    exact Nat.mul_le_mul_left (8 * Sd * X) (small E cE cQ hv P hc hh hP)
  have s7 : 8 * Sd * gQ * (64 * E * X) <= (4 * u * cQ + 2 * Sd * cQ) * (64 * E * X) := by
    refine Nat.le_trans s2 ?_
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right s4 _) _) ?_
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left s5 _) _) _) ?_
    rw [i9]
    refine Nat.le_trans (Nat.add_le_add_left s6 _) (Nat.le_of_eq (i10 E X u cQ Sd 64))
  have hM : 1 * 1 * 1 <= 64 * E * X :=
    Nat.mul_le_mul (Nat.mul_le_mul (show 1 <= 64 from Nat.le_of_ble_eq_true rfl) hE) hX
  exact Found.Pnp101.cancel_r hM s7

end Found.Owf413

#print axioms Found.Owf413.small
#print axioms Found.Owf413.i1
#print axioms Found.Owf413.i2
#print axioms Found.Owf413.i3
#print axioms Found.Owf413.i4
#print axioms Found.Owf413.i6
#print axioms Found.Owf413.i7
#print axioms Found.Owf413.i8
#print axioms Found.Owf413.i9
#print axioms Found.Owf413.i10
#print axioms Found.Owf413.hf_arith
