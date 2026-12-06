/-
  lang/JacobiMod — T47, cycle 552: the weighted (Jacobi) side modulo q^M: in every commutative ring with q^M = 0,
    Σ_{m ≤ 2N} m·q^((m−N)²)·(−q)^m = (q²; q²)_M · jd (N − 1),   N = 2M + 2,
  jd (N − 1) = −q(1 − q²)∏_{k=1}^{N−1}(−q)(1 − q^(2k))(1 − q^(2k+2)).
    em_scale    c·Σ m f(m) z^m = Σ m g(m) z^m if c·f = g termwise
    jacobi_mod
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.JacobiD

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

theorem em_scale (c : R) (f g : Nat → R) (z : R) : ∀ L, (∀ m, m < L → K.mul c (f m) = g m) → K.mul c (em K f z L) = em K g z L
  | 0, _ => by show K.mul c K.zero = K.zero; lib_ring
  | L + 1, h => by
    show K.mul c (K.add (em K f z L) (K.mul (Cheb.emb K L) (K.mul (f L) (Frobenius.pw K z L)))) =
      K.add (em K g z L) (K.mul (Cheb.emb K L) (K.mul (g L) (Frobenius.pw K z L)))
    rw [← em_scale c f g z L (fun m hm => h m (Nat.lt_succ_of_lt hm)), ← h L (Nat.lt_succ_self L)]; lib_ring

theorem jacobi_mod (q : R) (M : Nat) (hq : Frobenius.pw K q M = K.zero) :
    em K (fun m => Frobenius.pw K q (Ex (2 * M + 2) m)) (K.neg q) (2 * (2 * M + 2) + 1) =
      K.mul (pp K (K.mul q q) (M + 1)) (jd K q (2 * M + 1)) := by
  have hq1 : Frobenius.pw K q (M + 1) = K.zero := pw_ge K q M hq 1
  have hQ : Frobenius.pw K (K.mul q q) (M + 1) = K.zero := by
    rw [pwQ]; exact pw_zero_of_le K q (M + 1) _ hq1 (Nat.le_trans (Nat.le_add_left (M + 1) (M + 1)) (Nat.le_of_eq (by lib_nat)))
  have hst := pp_stable K (K.mul q q) (M + 1) hQ
  generalize hP : pp K (K.mul q q) (M + 1) = P at hst
  have hterm : ∀ m, m < 2 * (2 * M + 2) + 1 →
      K.mul (K.mul P P) (bj K q (2 * M + 2) m) = K.mul P (Frobenius.pw K q (Ex (2 * M + 2) m)) := by
    intro m hm
    rw [fjtp]
    cases Nat.lt_or_ge m (M + 1) with
    | inl h1 =>
      have hz : Frobenius.pw K q (Ex (2 * M + 2) m) = K.zero := by
        apply pw_zero_of_le K q (M + 1) _ hq1
        apply Nat.le_trans _ (ex_ge_l (2 * M + 2) m)
        obtain ⟨d, hd⟩ := Cheb.le_dest2 m M (Nat.le_of_lt_succ h1)
        rw [show 2 * M + 2 = m + (d + 1 + (M + 1)) by rw [← hd]; lib_nat, sub_add_l]
        exact Nat.le_add_left (M + 1) (d + 1)
      rw [hz]; lib_ring
    | inr h1 =>
      cases Nat.lt_or_ge (3 * M + 3) m with
      | inl h2 =>
        have hz : Frobenius.pw K q (Ex (2 * M + 2) m) = K.zero := by
          apply pw_zero_of_le K q (M + 1) _ hq1
          apply Nat.le_trans _ (ex_ge_r (2 * M + 2) m)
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
        calc _ = K.mul (K.mul (K.mul G P) P) (Frobenius.pw K q (Ex (2 * M + 2) m)) := by lib_ring
          _ = _ := by rw [hg]
  have hes := em_scale K (K.mul P P) (bj K q (2 * M + 2)) _ (K.neg q) _ hterm
  have hes2 := em_scale K P (fun m => Frobenius.pw K q (Ex (2 * M + 2) m)) _ (K.neg q) (2 * (2 * M + 2) + 1) (fun m _ => rfl)
  have hD : em K (bj K q (2 * M + 2)) (K.neg q) (2 * (2 * M + 2) + 1) = jd K q (2 * M + 1) := dj_at K q (2 * M + 1)
  rw [hD, ← hes2] at hes
  obtain ⟨y, hy⟩ := pp_unit K (K.mul q q) (M + 1) hQ (M + 1)
  rw [hP] at hy
  calc em K (fun m => Frobenius.pw K q (Ex (2 * M + 2) m)) (K.neg q) (2 * (2 * M + 2) + 1)
      = K.mul (K.mul P y) (em K (fun m => Frobenius.pw K q (Ex (2 * M + 2) m)) (K.neg q) (2 * (2 * M + 2) + 1)) := by rw [hy]; lib_ring
    _ = K.mul y (K.mul P (em K (fun m => Frobenius.pw K q (Ex (2 * M + 2) m)) (K.neg q) (2 * (2 * M + 2) + 1))) := by lib_ring
    _ = K.mul y (K.mul (K.mul P P) (jd K q (2 * M + 1))) := by rw [← hes]
    _ = K.mul (K.mul P y) (K.mul P (jd K q (2 * M + 1))) := by lib_ring
    _ = _ := by rw [hy]; lib_ring

end QBinom

#print axioms QBinom.em_scale
#print axioms QBinom.jacobi_mod
