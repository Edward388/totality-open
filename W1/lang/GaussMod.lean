/-
  lang/GaussMod — T47, cycle 549: **Gauss's identity modulo q^M**: in any commutative ring with q^M = 0,
    Σ_{m ≤ 4M} (−1)^m q^((m − 2M)²) = (q²; q²)_M · ∏_{k<2M} (−(1 − q^(2k+1))²),
  i.e. Σ_j (−1)^j q^(j²) = ∏(1 − q^(2k))(1 − q^(2k−1))² = ∏(1 − q^n)²/(1 − q^(2n)) coefficientwise below degree M.

    pw_ge, pp_stable, unit_sub, pp_unit    nilpotent bookkeeping: q^(M+t) = 0, (Q;Q)_(T+t) = (Q;Q)_T, 1 − x and (Q;Q)_n are units
    ex_ge                                   Ex N m ≥ N − m and ≥ m − N
    es_scale                                c·Σ f = Σ g if c·f = g termwise
    gauss_mod
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.FinJTP3
import W1.lang.ChebKey

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

theorem pw_ge (x : R) (M : Nat) (h : Frobenius.pw K x M = K.zero) : ∀ t, Frobenius.pw K x (M + t) = K.zero
  | 0 => h
  | t + 1 => by show K.mul (Frobenius.pw K x (M + t)) x = K.zero; rw [pw_ge x M h t]; lib_ring

theorem pp_stable (Q : R) (T : Nat) (h : Frobenius.pw K Q T = K.zero) : ∀ t, pp K Q (T + t) = pp K Q T
  | 0 => rfl
  | t + 1 => by
    show K.mul (pp K Q (T + t)) (K.add K.one (K.neg (Frobenius.pw K Q (T + t + 1)))) = _
    rw [pp_stable Q T h t, show T + t + 1 = T + (t + 1) from rfl, pw_ge K Q T h]; lib_ring

theorem unit_sub (x : R) (M : Nat) (h : Frobenius.pw K x M = K.zero) : ∃ y, K.mul (K.add K.one (K.neg x)) y = K.one :=
  ⟨Cheb.geo K x M, by
    have g := Cheb.geo_mul K x M
    rw [h] at g
    calc _ = K.neg (K.mul (K.add x (K.neg K.one)) (Cheb.geo K x M)) := by lib_ring
      _ = _ := by rw [g]; lib_ring⟩

theorem pp_unit (Q : R) (T : Nat) (h : Frobenius.pw K Q T = K.zero) : ∀ n, ∃ y, K.mul (pp K Q n) y = K.one
  | 0 => ⟨K.one, by show K.mul K.one K.one = K.one; lib_ring⟩
  | n + 1 => by
    obtain ⟨y, hy⟩ := pp_unit Q T h n
    have hx : Frobenius.pw K (Frobenius.pw K Q (n + 1)) T = K.zero := by
      rw [TwoPower.pwpow, show (n + 1) * T = T + n * T by lib_nat, pw_ge K Q T h]
    obtain ⟨u, hu⟩ := unit_sub K _ T hx
    refine ⟨K.mul y u, ?_⟩
    show K.mul (K.mul (pp K Q n) (K.add K.one (K.neg (Frobenius.pw K Q (n + 1))))) (K.mul y u) = K.one
    calc _ = K.mul (K.mul (pp K Q n) y) (K.mul (K.add K.one (K.neg (Frobenius.pw K Q (n + 1)))) u) := by lib_ring
      _ = _ := by rw [hy, hu]; lib_ring

theorem le_sq' (a : Nat) : a ≤ a * a := by
  cases a with
  | zero => exact Nat.le_refl 0
  | succ k => exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le k)))

theorem ex_ge_l (N m : Nat) : N - m ≤ Ex N m := Nat.le_trans (le_sq' _) (Nat.le_add_left _ _)
theorem ex_ge_r (N m : Nat) : m - N ≤ Ex N m := Nat.le_trans (le_sq' _) (Nat.le_add_right _ _)

theorem es_scale (c : R) (f g : Nat → R) (z : R) : ∀ L, (∀ m, m < L → K.mul c (f m) = g m) → K.mul c (es K f z L) = es K g z L
  | 0, _ => by show K.mul c K.zero = K.zero; lib_ring
  | L + 1, h => by
    show K.mul c (K.add (es K f z L) (K.mul (f L) (Frobenius.pw K z L))) = K.add (es K g z L) (K.mul (g L) (Frobenius.pw K z L))
    rw [← es_scale c f g z L (fun m hm => h m (Nat.lt_succ_of_lt hm)), ← h L (Nat.lt_succ_self L)]; lib_ring

theorem pw_zero_of_le (x : R) (M E : Nat) (h : Frobenius.pw K x M = K.zero) (hE : M ≤ E) : Frobenius.pw K x E = K.zero := by
  obtain ⟨t, ht⟩ := Cheb.le_dest2 M E hE
  rw [← ht, Nat.add_comm]; exact pw_ge K x M h t

/-- **Gauss's identity mod q^M** (N = 2M, Q = q², P = (Q; Q)_M). -/
theorem gauss_mod (q : R) (M : Nat) (hq : Frobenius.pw K q M = K.zero) :
    es K (fun m => Frobenius.pw K q (Ex (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1) =
      K.mul (pp K (K.mul q q) M) (jf K q (K.neg K.one) (2 * M)) := by
  have hQ : Frobenius.pw K (K.mul q q) M = K.zero := by
    rw [pwQ]; exact pw_zero_of_le K q M _ hq (Nat.le_trans (Nat.le_add_left M M) (Nat.le_of_eq (by lib_nat)))
  have hst := pp_stable K (K.mul q q) M hQ
  generalize hP : pp K (K.mul q q) M = P at hst
  -- termwise: P·P·bj N m = P·q^(Ex N m)
  have hterm : ∀ m, m < 2 * (2 * M) + 1 → K.mul (K.mul P P) (bj K q (2 * M) m) = K.mul P (Frobenius.pw K q (Ex (2 * M) m)) := by
    intro m hm
    rw [fjtp]
    cases Nat.lt_or_ge m M with
    | inl h1 =>
      have hz : Frobenius.pw K q (Ex (2 * M) m) = K.zero := by
        apply pw_zero_of_le K q M _ hq
        apply Nat.le_trans _ (ex_ge_l (2 * M) m)
        obtain ⟨d, hd⟩ := Cheb.le_dest2 (m + 1) M h1
        rw [show 2 * M = m + (d + 1 + M) by rw [← hd]; lib_nat, sub_add_l]
        exact Nat.le_add_left M (d + 1)
      rw [hz]; lib_ring
    | inr h1 =>
      cases Nat.lt_or_ge (3 * M) m with
      | inl h2 =>
        have hz : Frobenius.pw K q (Ex (2 * M) m) = K.zero := by
          apply pw_zero_of_le K q M _ hq
          apply Nat.le_trans _ (ex_ge_r (2 * M) m)
          obtain ⟨d, hd⟩ := Cheb.le_dest2 (3 * M + 1) m h2
          rw [show m = 2 * M + (d + M + 1) by rw [← hd]; lib_nat, sub_add_l]
          exact Nat.le_trans (Nat.le_add_left M d) (Nat.le_succ _)
        rw [hz]; lib_ring
      | inr h2 =>
        have hm2 : m ≤ 2 * (2 * M) := Nat.le_trans h2 (Nat.le_trans (Nat.le_add_right (3 * M) M) (Nat.le_of_eq (by lib_nat)))
        have hg := gb_pp K (K.mul q q) (2 * (2 * M)) m hm2
        obtain ⟨a, ha⟩ := Cheb.le_dest2 M m h1
        obtain ⟨c, hc⟩ := Cheb.le_dest2 m (3 * M) h2
        have h4 : 2 * (2 * M) = m + (M + c) := by
          rw [show 2 * (2 * M) = (c + m) + M by rw [hc]; lib_nat]; lib_nat
        have hs : 2 * (2 * M) - m = M + c := by rw [h4, sub_add_l]
        have e1 : pp K (K.mul q q) m = P := by rw [← ha, Nat.add_comm, hst]
        have e2 : pp K (K.mul q q) (2 * (2 * M) - m) = P := by rw [hs, hst]
        have e3 : pp K (K.mul q q) (2 * (2 * M)) = P := by rw [show 2 * (2 * M) = M + 3 * M by lib_nat, hst]
        rw [e1, e2, e3] at hg
        generalize gb K (K.mul q q) (2 * (2 * M)) m = G at hg ⊢
        calc _ = K.mul (K.mul (K.mul G P) P) (Frobenius.pw K q (Ex (2 * M) m)) := by lib_ring
          _ = _ := by rw [hg]
  have hes := es_scale K (K.mul P P) (bj K q (2 * M)) _ (K.neg K.one) _ hterm
  have hes2 := es_scale K P (fun m => Frobenius.pw K q (Ex (2 * M) m)) _ (K.neg K.one) (2 * (2 * M) + 1) (fun m _ => rfl)
  rw [ev_jtp, ← hes2] at hes
  -- cancel P
  obtain ⟨y, hy⟩ := pp_unit K (K.mul q q) M hQ M
  rw [hP] at hy
  calc es K (fun m => Frobenius.pw K q (Ex (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1)
      = K.mul (K.mul P y) (es K (fun m => Frobenius.pw K q (Ex (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1)) := by rw [hy]; lib_ring
    _ = K.mul y (K.mul P (es K (fun m => Frobenius.pw K q (Ex (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1))) := by lib_ring
    _ = K.mul y (K.mul (K.mul P P) (jf K q (K.neg K.one) (2 * M))) := by rw [← hes]
    _ = K.mul (K.mul P y) (K.mul P (jf K q (K.neg K.one) (2 * M))) := by lib_ring
    _ = _ := by rw [hy]; lib_ring

end QBinom

#print axioms QBinom.pw_ge
#print axioms QBinom.pp_stable
#print axioms QBinom.unit_sub
#print axioms QBinom.pp_unit
#print axioms QBinom.le_sq'
#print axioms QBinom.ex_ge_l
#print axioms QBinom.ex_ge_r
#print axioms QBinom.es_scale
#print axioms QBinom.pw_zero_of_le
#print axioms QBinom.gauss_mod
