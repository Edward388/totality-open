/-
  lang/JacobiL — T47, cycle 555: Jacobi's weighted sum modulo q^M: in every commutative ring with q^M = 0, N = 2M + 2,
    Σ_{m ≤ 2N} m·(−1)^m·q^(Ex2 N m) = sg (2M+1) · ((q²; q²)_(M+1))³,    Ex2 N m = j² + j (j = m − N), sg n = (−1)^(n+1).
    sg, jd2_pp     jd2 n = sg n · (q²;q²)_n · (q²;q²)_(n+1)
    e2_ge_l/r      Ex2 N m ≥ N − (m + 1), ≥ m − N
    jacobi3_mod
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.JacobiE

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

def sg : Nat → R
  | 0 => K.neg K.one
  | n + 1 => K.neg (sg n)

theorem jd2_pp (q : R) : ∀ n, jd2 K q n = K.mul (sg K n) (K.mul (pp K (K.mul q q) n) (pp K (K.mul q q) (n + 1)))
  | 0 => by
    show K.neg (K.add K.one (K.neg (K.mul q q))) = K.mul (K.neg K.one) (K.mul K.one (K.mul K.one (K.add K.one (K.neg (K.mul K.one (K.mul q q))))))
    lib_ring
  | n + 1 => by
    show K.mul (jd2 K q n) (K.neg (K.mul (K.add K.one (K.neg (Frobenius.pw K q (2 * (n + 1))))) (K.add K.one (K.neg (Frobenius.pw K q (2 * (n + 1) + 2)))))) =
      K.mul (K.neg (sg K n)) (K.mul (K.mul (pp K (K.mul q q) n) (K.add K.one (K.neg (Frobenius.pw K (K.mul q q) (n + 1)))))
        (K.mul (pp K (K.mul q q) (n + 1)) (K.add K.one (K.neg (Frobenius.pw K (K.mul q q) (n + 1 + 1))))))
    rw [jd2_pp q n, pwQ, pwQ, show 2 * (n + 1 + 1) = 2 * (n + 1) + 2 by lib_nat]
    lib_ring

theorem e2_ge_l (N m : Nat) : N - (m + 1) ≤ Ex2 N m :=
  Nat.le_trans (Nat.le_add_left _ ((N - (m + 1)) * (N - (m + 1)))) (Nat.le_add_left _ _)
theorem e2_ge_r (N m : Nat) : m - N ≤ Ex2 N m :=
  Nat.le_trans (Nat.le_add_left _ ((m - N) * (m - N))) (Nat.le_add_right _ _)

theorem jacobi3_mod (q : R) (M : Nat) (hq : Frobenius.pw K q M = K.zero) :
    em K (fun m => Frobenius.pw K q (Ex2 (2 * M + 2) m)) (K.neg K.one) (2 * (2 * M + 2) + 1) =
      K.mul (sg K (2 * M + 1)) (K.mul (K.mul (pp K (K.mul q q) (M + 1)) (pp K (K.mul q q) (M + 1))) (pp K (K.mul q q) (M + 1))) := by
  have hq1 : Frobenius.pw K q (M + 1) = K.zero := pw_ge K q M hq 1
  have hQ : Frobenius.pw K (K.mul q q) (M + 1) = K.zero := by
    rw [pwQ]; exact pw_zero_of_le K q (M + 1) _ hq1 (Nat.le_trans (Nat.le_add_left (M + 1) (M + 1)) (Nat.le_of_eq (by lib_nat)))
  have hst := pp_stable K (K.mul q q) (M + 1) hQ
  generalize hP : pp K (K.mul q q) (M + 1) = P at hst
  have hterm : ∀ m, m < 2 * (2 * M + 2) + 1 →
      K.mul (K.mul P P) (dd K q (2 * M + 2) m) = K.mul P (Frobenius.pw K q (Ex2 (2 * M + 2) m)) := by
    intro m _
    show K.mul (K.mul P P) (K.mul (gb K (K.mul q q) (2 * (2 * M + 2)) m) (Frobenius.pw K q (Ex2 (2 * M + 2) m))) = _
    cases Nat.lt_or_ge m (M + 1) with
    | inl h1 =>
      have hz : Frobenius.pw K q (Ex2 (2 * M + 2) m) = K.zero := by
        apply pw_zero_of_le K q M _ hq
        apply Nat.le_trans _ (e2_ge_l (2 * M + 2) m)
        obtain ⟨d, hd⟩ := Cheb.le_dest2 m M (Nat.le_of_lt_succ h1)
        rw [show 2 * M + 2 = (m + 1) + (d + 1 + M) by rw [← hd]; lib_nat, sub_add_l]
        exact Nat.le_add_left M (d + 1)
      rw [hz]; lib_ring
    | inr h1 =>
      cases Nat.lt_or_ge (3 * M + 3) m with
      | inl h2 =>
        have hz : Frobenius.pw K q (Ex2 (2 * M + 2) m) = K.zero := by
          apply pw_zero_of_le K q (M + 1) _ hq1
          apply Nat.le_trans _ (e2_ge_r (2 * M + 2) m)
          obtain ⟨d, hd⟩ := Cheb.le_dest2 (3 * M + 3 + 1) m h2
          rw [show m = (2 * M + 2) + (d + (M + 1) + 1) by rw [← hd]; lib_nat, sub_add_l]
          exact Nat.le_trans (Nat.le_add_left (M + 1) d) (Nat.le_succ _)
        rw [hz]; lib_ring
      | inr h2 =>
        have hm2 : m ≤ 2 * (2 * M + 2) := Nat.le_trans h2 (Nat.le_trans (Nat.le_add_right (3 * M + 3) (M + 1)) (Nat.le_of_eq (by lib_nat)))
        have hg := gb_pp K (K.mul q q) (2 * (2 * M + 2)) m hm2
        obtain ⟨a, ha⟩ := Cheb.le_dest2 (M + 1) m h1
        obtain ⟨c, hc⟩ := Cheb.le_dest2 m (3 * M + 3) h2
        have h4 : 2 * (2 * M + 2) = m + ((M + 1) + c) := by
          rw [show 2 * (2 * M + 2) = (c + m) + (M + 1) by rw [hc]; lib_nat]; lib_nat
        have hs : 2 * (2 * M + 2) - m = (M + 1) + c := by rw [h4, sub_add_l]
        have e1 : pp K (K.mul q q) m = P := by rw [← ha, Nat.add_comm, hst]
        have e2 : pp K (K.mul q q) (2 * (2 * M + 2) - m) = P := by rw [hs, hst]
        have e3 : pp K (K.mul q q) (2 * (2 * M + 2)) = P := by rw [show 2 * (2 * M + 2) = (M + 1) + (3 * M + 3) by lib_nat, hst]
        rw [e1, e2, e3] at hg
        generalize gb K (K.mul q q) (2 * (2 * M + 2)) m = G at hg ⊢
        calc _ = K.mul (K.mul (K.mul G P) P) (Frobenius.pw K q (Ex2 (2 * M + 2) m)) := by lib_ring
          _ = _ := by rw [hg]
  have hes := em_scale K (K.mul P P) (dd K q (2 * M + 2)) _ (K.neg K.one) _ hterm
  have hes2 := em_scale K P (fun m => Frobenius.pw K q (Ex2 (2 * M + 2) m)) _ (K.neg K.one) (2 * (2 * M + 2) + 1) (fun m _ => rfl)
  have hD : em K (dd K q (2 * M + 2)) (K.neg K.one) (2 * (2 * M + 2) + 1) = jd2 K q (2 * M + 1) := dd_at K q (2 * M + 1)
  rw [hD, ← hes2, jd2_pp] at hes
  have f1 : pp K (K.mul q q) (2 * M + 1) = P := by rw [show 2 * M + 1 = (M + 1) + M by lib_nat, hst]
  have f2 : pp K (K.mul q q) (2 * M + 1 + 1) = P := by rw [show 2 * M + 1 + 1 = (M + 1) + (M + 1) by lib_nat, hst]
  rw [f1, f2] at hes
  obtain ⟨y, hy⟩ := pp_unit K (K.mul q q) (M + 1) hQ (M + 1)
  rw [hP] at hy
  generalize em K (fun m => Frobenius.pw K q (Ex2 (2 * M + 2) m)) (K.neg K.one) (2 * (2 * M + 2) + 1) = S at hes ⊢
  calc S = K.mul (K.mul P y) S := by rw [hy]; lib_ring
    _ = K.mul y (K.mul P S) := by lib_ring
    _ = K.mul y (K.mul (K.mul P P) (K.mul (sg K (2 * M + 1)) (K.mul P P))) := by rw [← hes]
    _ = K.mul (K.mul P y) (K.mul (sg K (2 * M + 1)) (K.mul (K.mul P P) P)) := by lib_ring
    _ = _ := by rw [hy]; lib_ring

end QBinom

#print axioms QBinom.jd2_pp
#print axioms QBinom.e2_ge_l
#print axioms QBinom.e2_ge_r
#print axioms QBinom.jacobi3_mod
