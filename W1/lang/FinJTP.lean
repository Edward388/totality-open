/-
  lang/FinJTP — T47, cycle 545: exponent bookkeeping for the finite Jacobi triple product, E(N, m) = (m − N)² in ℕ.

    Ex N m = (m − N)² + (N − m)²   (one of the two is 0)
    ex_up, ex_dn          Ex N (N + t) = t², Ex (N + t) N = t²
    ex_0, ex_a1, ex_b1    the boundary cases m = 0, 1 of the recursion
    ex_a, ex_b, ex_c      the three exponent identities behind the double Pascal step:
       Ex(N+1, m+2) + 2(m+2) = Ex(N, m+2) + 2N + 1,  Ex(N+1, m+2) = Ex(N, m+1),
       Ex(N+1, m+2) + 2(2N − m) = Ex(N, m) + 2N + 1   (m ≤ 2N)
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.QBinom2
import W1.lang.LucMul

namespace QBinom

open FTAChain

def Ex (N m : Nat) : Nat := (m - N) * (m - N) + (N - m) * (N - m)

theorem sub_add_l (N t : Nat) : N + t - N = t := by
  have h := LibInt.nsub_add_add t 0 N
  rw [Nat.zero_add, show t + N = N + t by lib_nat] at h; exact h

theorem sub_add_r (N t : Nat) : N - (N + t) = 0 := by
  have h := LibInt.nsub_add_add 0 t N
  rw [Nat.zero_add, show t + N = N + t by lib_nat, LibInt.nzero_sub] at h; exact h

theorem ex_up (N t : Nat) : Ex N (N + t) = t * t := by
  show (N + t - N) * (N + t - N) + (N - (N + t)) * (N - (N + t)) = _
  rw [sub_add_l, sub_add_r]; lib_nat

theorem ex_dn (N t : Nat) : Ex (N + t) N = t * t := by
  show (N - (N + t)) * (N - (N + t)) + (N + t - N) * (N + t - N) = _
  rw [sub_add_l, sub_add_r]; lib_nat

theorem ex_0 (N : Nat) : Ex (N + 1) 0 = Ex N 0 + (2 * N + 1) := by
  rw [show N + 1 = 0 + (N + 1) by lib_nat, ex_dn, show N = 0 + N by lib_nat, ex_dn]
  rw [show 0 + N = N by lib_nat]; lib_nat

theorem ex_b1 (N : Nat) : Ex (N + 1) 1 = Ex N 0 := by
  rw [show N + 1 = 1 + N by lib_nat, ex_dn, show N = 0 + N by lib_nat, ex_dn]; lib_nat

theorem ex_a1 (N : Nat) : Ex N 1 + (2 * N + 1) = Ex (N + 1) 1 + 2 := by
  rw [ex_b1]
  cases N with
  | zero => rfl
  | succ N =>
    rw [show N + 1 = 1 + N by lib_nat, ex_dn, show 1 + N = 0 + (1 + N) by lib_nat, ex_dn]; lib_nat

/-- Case split m + 1 versus N. -/
theorem ex_a (N m : Nat) : Ex (N + 1) (m + 2) + 2 * (m + 2) = Ex N (m + 2) + (2 * N + 1) := by
  cases Nat.lt_or_ge (m + 1) N with
  | inl h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (m + 2) N h
    rw [← ht, show t + (m + 2) + 1 = (m + 2) + (t + 1) by lib_nat, ex_dn, show t + (m + 2) = (m + 2) + t by lib_nat, ex_dn]; lib_nat
  | inr h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 N (m + 1) h
    rw [show m + 2 = (N + 1) + t by rw [show m + 2 = (m + 1) + 1 from rfl, ← ht]; lib_nat, ex_up, show N + 1 + t = N + (t + 1) by lib_nat, ex_up]; lib_nat

theorem ex_b (N m : Nat) : Ex (N + 1) (m + 2) = Ex N (m + 1) := by
  cases Nat.lt_or_ge (m + 1) N with
  | inl h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (m + 2) N h
    rw [← ht, show t + (m + 2) + 1 = (m + 2) + (t + 1) by lib_nat, ex_dn, show t + (m + 2) = (m + 1) + (t + 1) by lib_nat, ex_dn]
  | inr h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 N (m + 1) h
    rw [show m + 2 = (N + 1) + t by rw [show m + 2 = (m + 1) + 1 from rfl, ← ht]; lib_nat, ex_up, show m + 1 = N + t by rw [← ht]; lib_nat, ex_up]

theorem ex_c (N m : Nat) (hm : m ≤ 2 * N) : Ex (N + 1) (m + 2) + 2 * (2 * N - m) = Ex N m + (2 * N + 1) := by
  obtain ⟨s, hs⟩ := Cheb.le_dest2 m (2 * N) hm
  have h2 : 2 * N - m = s := by rw [← hs]; exact sub_add_l' s m
  rw [h2]
  cases Nat.lt_or_ge m N with
  | inl h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (m + 1) N h
    -- N = m + 1 + t, s = N + N − m = 2t + m + 2
    have hs' : s = m + 2 * t + 2 := by
      have := hs; rw [← ht] at this
      exact Cheb.add_rc m _ _ (this.trans (by lib_nat))
    rw [hs', ← ht]
    cases t with
    | zero =>
      rw [show 0 + (m + 1) + 1 = (m + 2) + 0 by lib_nat, ex_dn, show 0 + (m + 1) = m + 1 by lib_nat, ex_dn]; lib_nat
    | succ t =>
      rw [show t + 1 + (m + 1) + 1 = (m + 2) + (t + 1) by lib_nat, ex_dn, show t + 1 + (m + 1) = m + (t + 2) by lib_nat, ex_dn]; lib_nat
  | inr h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 N m h
    -- m = N + t, s = N − t
    have hs' : s + t = N := Cheb.add_rc N _ _ ((show s + t + N = s + (t + N) by lib_nat).trans (by rw [ht]; exact hs.trans (by lib_nat)))
    rw [← ht]
    cases t with
    | zero => rw [show 0 + N + 2 = (N + 1) + 1 by lib_nat, ex_up, show 0 + N = N + 0 by lib_nat, ex_up]; rw [← hs']; lib_nat
    | succ t =>
      rw [show t + 1 + N + 2 = (N + 1) + (t + 2) by lib_nat, ex_up, show t + 1 + N = N + (t + 1) by lib_nat, ex_up]
      rw [← hs']; lib_nat
where
  sub_add_l' (s m : Nat) : s + m - m = s := by
    have h := LibInt.nsub_add_add s 0 m
    rw [Nat.zero_add] at h; exact h

end QBinom

#print axioms QBinom.sub_add_l
#print axioms QBinom.sub_add_r
#print axioms QBinom.ex_up
#print axioms QBinom.ex_dn
#print axioms QBinom.ex_0
#print axioms QBinom.ex_b1
#print axioms QBinom.ex_a1
#print axioms QBinom.ex_a
#print axioms QBinom.ex_b
#print axioms QBinom.ex_c
