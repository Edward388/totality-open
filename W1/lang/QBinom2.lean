/-
  lang/QBinom2 — T47, cycle 544: the other Pascal rule and the double Pascal rule for Gaussian binomials (base Q).

    sym_rel     (1 − Q^(k+1))·[n; k+1] = (1 − Q^(n−k))·[n; k]
    pascalA     [n+1; k+1] = Q^(k+1)·[n; k+1] + [n; k]
    dpascal     [n+2; m+2] = Q^(m+2)·[n; m+2] + (1 + Q^(n+1))·[n; m+1] + Q^(n−m)·[n; m]     (m ≤ n)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.QBinom

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R) (Q : R)

theorem sub_succ_le (n k : Nat) (h : k + 1 ≤ n) : ∃ d, n - k = d + 1 ∧ n = d + 1 + k := by
  obtain ⟨d, hd⟩ := Cheb.le_dest2 (k + 1) n h
  refine ⟨d, ?_, by rw [← hd]; lib_nat⟩
  rw [← hd, show d + (k + 1) = (d + 1) + k by lib_nat]
  have h' := LibInt.nsub_add_add (d + 1) 0 k
  rw [Nat.zero_add] at h'; exact h'

theorem gb_zero : ∀ m, gb K Q m 0 = K.one
  | 0 => rfl
  | _ + 1 => rfl

theorem sym_rel : ∀ n k, K.mul (K.add K.one (K.neg (Frobenius.pw K Q (k + 1)))) (gb K Q n (k + 1)) =
    K.mul (K.add K.one (K.neg (Frobenius.pw K Q (n - k)))) (gb K Q n k)
  | 0, k => by
    show K.mul (K.add K.one (K.neg (Frobenius.pw K Q (k + 1)))) K.zero = K.mul (K.add K.one (K.neg (Frobenius.pw K Q (0 - k)))) (gb K Q 0 k)
    rw [LibInt.nzero_sub]
    show _ = K.mul (K.add K.one (K.neg K.one)) _
    lib_ring
  | n + 1, 0 => by
    show K.mul (K.add K.one (K.neg (K.mul K.one Q))) (K.add (gb K Q n 1) (K.mul (Frobenius.pw K Q n) (gb K Q n 0))) =
      K.mul (K.add K.one (K.neg (K.mul (Frobenius.pw K Q n) Q))) (gb K Q (n + 1) 0)
    rw [gb_zero, gb_zero]
    have ih : K.mul (K.add K.one (K.neg (K.mul K.one Q))) (gb K Q n 1) = K.mul (K.add K.one (K.neg (Frobenius.pw K Q n))) (gb K Q n 0) :=
      sym_rel n 0
    rw [gb_zero] at ih
    calc _ = K.add (K.mul (K.add K.one (K.neg (K.mul K.one Q))) (gb K Q n 1))
          (K.mul (K.add K.one (K.neg Q)) (Frobenius.pw K Q n)) := by lib_ring
      _ = _ := by rw [ih]; lib_ring
  | n + 1, k + 1 => by
    -- [n+1; k+2] = [n; k+2] + Q^(n−k−1)[n; k+1],  [n+1; k+1] = [n; k+1] + Q^(n−k)[n; k]
    show K.mul (K.add K.one (K.neg (Frobenius.pw K Q (k + 1 + 1)))) (K.add (gb K Q n (k + 1 + 1)) (K.mul (Frobenius.pw K Q (n - (k + 1))) (gb K Q n (k + 1)))) =
      K.mul (K.add K.one (K.neg (Frobenius.pw K Q (n + 1 - (k + 1))))) (K.add (gb K Q n (k + 1)) (K.mul (Frobenius.pw K Q (n - k)) (gb K Q n k)))
    have i1 := sym_rel n (k + 1)
    have i0 := sym_rel n k
    have hs : n + 1 - (k + 1) = n - k := LibInt.nsub_succ_succ n k
    rw [hs]
    cases Nat.lt_or_ge n (k + 1) with
    | inl h =>
      -- n ≤ k: [n; k+1] = [n; k+2] = 0
      rw [gb_big K Q n (k + 1) h, gb_big K Q n (k + 1 + 1) (Nat.lt_succ_of_lt h)]
      rw [gb_big K Q n (k + 1) h] at i0
      rw [show K.mul (K.add K.one (K.neg (Frobenius.pw K Q (n - k)))) (K.add K.zero (K.mul (Frobenius.pw K Q (n - k)) (gb K Q n k))) =
        K.mul (Frobenius.pw K Q (n - k)) (K.mul (K.add K.one (K.neg (Frobenius.pw K Q (n - k)))) (gb K Q n k)) by lib_ring, ← i0]
      lib_ring
    | inr h =>
      obtain ⟨d, hd1, hd2⟩ := sub_succ_le n k h
      have hd3 : n - (k + 1) = d := by
        rw [hd2, show d + 1 + k = (d + k) + 1 by lib_nat, LibInt.nsub_succ_succ]
        have h' := LibInt.nsub_add_add d 0 k
        rw [Nat.zero_add] at h'; exact h'
      rw [hd3] at i1 ⊢
      rw [hd1] at i0 ⊢
      have e2 : Frobenius.pw K Q (k + 1 + 1) = K.mul (K.mul (Frobenius.pw K Q k) Q) Q := rfl
      have e1 : Frobenius.pw K Q (k + 1) = K.mul (Frobenius.pw K Q k) Q := rfl
      have ed : Frobenius.pw K Q (d + 1) = K.mul (Frobenius.pw K Q d) Q := rfl
      rw [e2] at i1 ⊢
      rw [e1, ed] at i0
      rw [ed]
      generalize Frobenius.pw K Q k = A at i0 i1 ⊢
      generalize Frobenius.pw K Q d = B at i0 i1 ⊢
      generalize gb K Q n (k + 1 + 1) = X2 at i1 ⊢
      generalize gb K Q n (k + 1) = X1 at i0 i1 ⊢
      generalize gb K Q n k = X0 at i0 ⊢
      calc _ = K.add (K.mul (K.add K.one (K.neg (K.mul (K.mul A Q) Q))) X2) (K.mul B (K.mul (K.add K.one (K.neg (K.mul (K.mul A Q) Q))) X1)) := by lib_ring
        _ = K.add (K.mul (K.add K.one (K.neg B)) X1) (K.mul B (K.mul (K.add K.one (K.neg (K.mul (K.mul A Q) Q))) X1)) := by rw [i1]
        _ = K.add (K.mul (K.add K.one (K.neg (K.mul B Q))) X1) (K.mul (K.mul B Q) (K.mul (K.add K.one (K.neg (K.mul A Q))) X1)) := by lib_ring
        _ = K.add (K.mul (K.add K.one (K.neg (K.mul B Q))) X1) (K.mul (K.mul B Q) (K.mul (K.add K.one (K.neg (K.mul B Q))) X0)) := by rw [i0]
        _ = _ := by lib_ring

theorem pascalA (n k : Nat) : gb K Q (n + 1) (k + 1) = K.add (K.mul (Frobenius.pw K Q (k + 1)) (gb K Q n (k + 1))) (gb K Q n k) := by
  have hs := sym_rel K Q n k
  calc gb K Q (n + 1) (k + 1) = K.add (gb K Q n (k + 1)) (K.mul (Frobenius.pw K Q (n - k)) (gb K Q n k)) := rfl
    _ = K.add (K.add (K.mul (Frobenius.pw K Q (k + 1)) (gb K Q n (k + 1))) (gb K Q n k))
          (K.add (K.mul (K.add K.one (K.neg (Frobenius.pw K Q (k + 1)))) (gb K Q n (k + 1)))
            (K.neg (K.mul (K.add K.one (K.neg (Frobenius.pw K Q (n - k)))) (gb K Q n k)))) := by lib_ring
    _ = _ := by rw [hs]; lib_ring

theorem dpascal (n m : Nat) (h : m ≤ n) : gb K Q (n + 2) (m + 2) =
    K.add (K.add (K.mul (Frobenius.pw K Q (m + 2)) (gb K Q n (m + 2)))
      (K.mul (K.add K.one (Frobenius.pw K Q (n + 1))) (gb K Q n (m + 1))))
      (K.mul (Frobenius.pw K Q (n - m)) (gb K Q n m)) := by
  rw [show n + 2 = (n + 1) + 1 from rfl, show m + 2 = (m + 1) + 1 from rfl, pascalA]
  show K.add (K.mul (Frobenius.pw K Q (m + 1 + 1)) (K.add (gb K Q n (m + 1 + 1)) (K.mul (Frobenius.pw K Q (n - (m + 1))) (gb K Q n (m + 1)))))
    (K.add (gb K Q n (m + 1)) (K.mul (Frobenius.pw K Q (n - m)) (gb K Q n m))) = _
  cases Nat.lt_or_ge m n with
  | inl hl =>
    obtain ⟨d, hd1, hd2⟩ := sub_succ_le n m hl
    have hd3 : n - (m + 1) = d := by
      rw [hd2, show d + 1 + m = (d + m) + 1 by lib_nat, LibInt.nsub_succ_succ]
      have h' := LibInt.nsub_add_add d 0 m
      rw [Nat.zero_add] at h'; exact h'
    rw [hd3, hd1, hd2, show d + 1 + m + 1 = (m + 1 + 1) + d by lib_nat, HasseCM.pw_add' K Q (m + 1 + 1) d,
      show Frobenius.pw K Q (d + 1) = K.mul (Frobenius.pw K Q d) Q from rfl]
    generalize Frobenius.pw K Q (m + 1 + 1) = A
    generalize Frobenius.pw K Q d = B
    lib_ring
  | inr hg =>
    have e : m = n := Nat.le_antisymm h hg
    subst e
    rw [gb_big K Q m (m + 1) (Nat.lt_succ_self m), gb_big K Q m (m + 1 + 1) (Nat.lt_succ_of_lt (Nat.lt_succ_self m))]
    lib_ring

end QBinom

#print axioms QBinom.sub_succ_le
#print axioms QBinom.gb_zero
#print axioms QBinom.sym_rel
#print axioms QBinom.pascalA
#print axioms QBinom.dpascal
