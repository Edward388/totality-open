/-
  lang/PentL — T47, cycle 570: the two-parameter triple product at x = −1 and its nilpotent limit:
  in every commutative ring with ab = Q, a^M = 0 and b^M = 0, for N = 2M:
    Σ_{m ≤ 2N} (−1)^m a^(Ta N m) b^(Tb N m) = (Q; Q)_M · ∏_{k<N} (−(1 − aQ^k)(1 − bQ^k)).
  (With Q = t³, a = t², b = t this is Euler's pentagonal theorem mod t^M; Ta, Tb from PentE, j = m − N, 2Ta + Tb = (3j² + j)/2.)

    dg_big, ev_dg, gp_at        value of the finite product at x = −1
    ta_ge, tb_ge                Ta N m ≥ m − N, Tb N m ≥ N − m
    pent_gen
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.PentD
import W1.lang.JacobiE

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R) (a b Q : R) (hab : K.mul a b = Q)

theorem dg_big (N m : Nat) (h : 2 * N < m) : dg K a b Q N m = K.zero := by
  show K.mul (gb K Q (2 * N) m) _ = K.zero
  rw [gb_big K _ _ _ h]; lib_ring

theorem dg_ext (N : Nat) : ∀ t, dg K a b Q N (2 * N + 1 + t) = K.zero :=
  fun t => dg_big K a b Q N _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ t))

def pr : Nat → R
  | 0 => K.one
  | N + 1 => K.mul (pr N) (K.neg (K.mul (K.add K.one (K.neg (K.mul a (Frobenius.pw K Q N)))) (K.add K.one (K.neg (K.mul b (Frobenius.pw K Q N))))))

include hab in
theorem ev_dg : ∀ N, es K (dg K a b Q N) (K.neg K.one) (2 * N + 1) = pr K a b Q N
  | 0 => by
    show K.add K.zero (K.mul (K.mul K.one (K.mul K.one K.one)) K.one) = K.one; lib_ring
  | N + 1 => by
    have hr := es_rec3 K (dg K a b Q N) (dg K a b Q (N + 1)) (K.mul b (Frobenius.pw K Q N)) (K.add K.one (Frobenius.pw K Q (2 * N + 1)))
      (K.mul a (Frobenius.pw K Q N)) (K.neg K.one) (dg_h0 K a b Q hab N) (dg_h1 K a b Q hab N) (dg_h2 K a b Q hab N) (2 * N + 1)
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 2 by lib_nat, hr]
    rw [show 2 * N + 1 + 2 = (2 * N + 1) + 2 from rfl, es_ext K _ _ _ (dg_ext K a b Q N) 2, es_ext K _ _ _ (dg_ext K a b Q N) 1, ev_dg N]
    show _ = K.mul (pr K a b Q N) _
    have e : Frobenius.pw K Q (2 * N + 1) = K.mul (K.mul a b) (K.mul (Frobenius.pw K Q N) (Frobenius.pw K Q N)) := by
      rw [hab, pw_sum K Q N N (2 * N) (by lib_nat)]
      show K.mul (Frobenius.pw K Q (2 * N)) Q = _; lib_ring
    rw [e]
    generalize Frobenius.pw K Q N = P
    lib_ring

theorem tr2_ge : ∀ k, k ≤ tr2 k
  | 0 => Nat.le_refl 0
  | _ + 1 => Nat.le_add_left _ _

theorem ta_ge (N m : Nat) : m - N ≤ Ta N m := Nat.le_trans (tr2_ge _) (Nat.le_add_right _ _)
theorem tb_ge (N m : Nat) : N - m ≤ Tb N m := Nat.le_trans (tr2_ge _) (Nat.le_add_left _ _)

include hab in
/-- **The general pentagonal-type identity mod a^M, b^M.** -/
theorem pent_gen (M : Nat) (ha : Frobenius.pw K a M = K.zero) (hb : Frobenius.pw K b M = K.zero) :
    es K (fun m => K.mul (Frobenius.pw K a (Ta (2 * M) m)) (Frobenius.pw K b (Tb (2 * M) m))) (K.neg K.one) (2 * (2 * M) + 1) =
      K.mul (pp K Q M) (pr K a b Q (2 * M)) := by
  have hQ : Frobenius.pw K Q M = K.zero := by rw [pwQab K a b Q hab, ha]; lib_ring
  have hst := pp_stable K Q M hQ
  generalize hP : pp K Q M = P at hst
  have hterm : ∀ m, m < 2 * (2 * M) + 1 → K.mul (K.mul P P) (dg K a b Q (2 * M) m) =
      K.mul P (K.mul (Frobenius.pw K a (Ta (2 * M) m)) (Frobenius.pw K b (Tb (2 * M) m))) := by
    intro m _
    show K.mul (K.mul P P) (K.mul (gb K Q (2 * (2 * M)) m) (K.mul (Frobenius.pw K a (Ta (2 * M) m)) (Frobenius.pw K b (Tb (2 * M) m)))) = _
    cases Nat.lt_or_ge m M with
    | inl h1 =>
      have hz : Frobenius.pw K b (Tb (2 * M) m) = K.zero := by
        apply pw_zero_of_le K b M _ hb
        apply Nat.le_trans _ (tb_ge (2 * M) m)
        obtain ⟨d, hd⟩ := Cheb.le_dest2 (m + 1) M h1
        rw [show 2 * M = m + (d + 1 + M) by rw [← hd]; lib_nat, sub_add_l]
        exact Nat.le_add_left M (d + 1)
      rw [hz]; lib_ring
    | inr h1 =>
      cases Nat.lt_or_ge (3 * M) m with
      | inl h2 =>
        have hz : Frobenius.pw K a (Ta (2 * M) m) = K.zero := by
          apply pw_zero_of_le K a M _ ha
          apply Nat.le_trans _ (ta_ge (2 * M) m)
          obtain ⟨d, hd⟩ := Cheb.le_dest2 (3 * M + 1) m h2
          rw [show m = 2 * M + (d + M + 1) by rw [← hd]; lib_nat, sub_add_l]
          exact Nat.le_trans (Nat.le_add_left M d) (Nat.le_succ _)
        rw [hz]; lib_ring
      | inr h2 =>
        have hm2 : m ≤ 2 * (2 * M) := Nat.le_trans h2 (Nat.le_trans (Nat.le_add_right (3 * M) M) (Nat.le_of_eq (by lib_nat)))
        have hg := gb_pp K Q (2 * (2 * M)) m hm2
        obtain ⟨a', ha'⟩ := Cheb.le_dest2 M m h1
        obtain ⟨c, hc⟩ := Cheb.le_dest2 m (3 * M) h2
        have h4 : 2 * (2 * M) = m + (M + c) := by
          rw [show 2 * (2 * M) = (c + m) + M by rw [hc]; lib_nat]; lib_nat
        have hs : 2 * (2 * M) - m = M + c := by rw [h4, sub_add_l]
        have e1 : pp K Q m = P := by rw [← ha', Nat.add_comm, hst]
        have e2 : pp K Q (2 * (2 * M) - m) = P := by rw [hs, hst]
        have e3 : pp K Q (2 * (2 * M)) = P := by rw [show 2 * (2 * M) = M + 3 * M by lib_nat, hst]
        rw [e1, e2, e3] at hg
        generalize gb K Q (2 * (2 * M)) m = G at hg ⊢
        calc _ = K.mul (K.mul (K.mul G P) P) (K.mul (Frobenius.pw K a (Ta (2 * M) m)) (Frobenius.pw K b (Tb (2 * M) m))) := by lib_ring
          _ = _ := by rw [hg]
  have hes := es_scale K (K.mul P P) (dg K a b Q (2 * M)) _ (K.neg K.one) _ hterm
  have hes2 := es_scale K P (fun m => K.mul (Frobenius.pw K a (Ta (2 * M) m)) (Frobenius.pw K b (Tb (2 * M) m))) _ (K.neg K.one)
    (2 * (2 * M) + 1) (fun m _ => rfl)
  rw [ev_dg K a b Q hab, ← hes2] at hes
  obtain ⟨y, hy⟩ := pp_unit K Q M hQ M
  rw [hP] at hy
  generalize es K (fun m => K.mul (Frobenius.pw K a (Ta (2 * M) m)) (Frobenius.pw K b (Tb (2 * M) m))) (K.neg K.one) (2 * (2 * M) + 1) = S at hes ⊢
  calc S = K.mul (K.mul P y) S := by rw [hy]; lib_ring
    _ = K.mul y (K.mul P S) := by lib_ring
    _ = K.mul y (K.mul (K.mul P P) (pr K a b Q (2 * M))) := by rw [← hes]
    _ = K.mul (K.mul P y) (K.mul P (pr K a b Q (2 * M))) := by lib_ring
    _ = _ := by rw [hy]; lib_ring

end QBinom

#print axioms QBinom.dg_big
#print axioms QBinom.dg_ext
#print axioms QBinom.ev_dg
#print axioms QBinom.tr2_ge
#print axioms QBinom.ta_ge
#print axioms QBinom.tb_ge
#print axioms QBinom.pent_gen
