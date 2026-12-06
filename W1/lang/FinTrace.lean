/-
  lang/FinTrace — T43, cycle 76: y² = x³ − x over any finite field 𝔽_q containing i (i² = −1).

  For every FF of order q with an injective key and i² = −1:
    fin_trace     ∃ u v, u² + v² = q, Σ_x χ(x³ − x) = ±2u, and Σ_x χ(x³ − x) = 7 − q + 8X for an integer X
  i.e. a = −Σ satisfies a² ≤ 4q (Hasse's bound for this curve over every such field) and a ≡ q + 1 (mod 8) — the Frobenius
  trace of the CM curve over 𝔽_q is the trace of a Gaussian integer of norm q, for every q (𝔽_p, 𝔽_{p²}, …).

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.FinSign
import W1.lang.CMModular

namespace FinTrace

open YMChain FiniteRecChain FinField FinConic FinMoment

variable {R : Type} [DecidableEq R] (F : FF R)

theorem fin_trace (key : R → Nat) (hkey : ∀ x y, key x = key y → x = y) (i : R) (hi : F.K.mul i i = F.K.neg F.K.one) :
    ∃ u v : Nat, u * u + v * v = 2 * F.h + 1 ∧
      (sumK Z (fun x => chi F (FinSign.f F x)) F.els = Int.ofNat (2 * u) ∨
        sumK Z (fun x => chi F (FinSign.f F x)) F.els = -Int.ofNat (2 * u)) ∧
      ∃ X : Int, sumK Z (fun x => chi F (FinSign.f F x)) F.els = 7 + -1 * Int.ofNat (2 * F.h + 1) + 8 * X := by
  have hi0 := FinSign.i_ne_zero F i hi
  have hm1 : chi F (F.K.neg F.K.one) = 1 := by rw [← hi]; exact chi_sq F i hi0
  have hIi : FinSign.I F i = 1 := by
    have h1 : F.K.add F.K.one (F.K.neg i) ≠ F.K.zero := fun e => by
      have := FinMoment.eq_of_sub_zero F _ _ e
      rw [← this, F.K.one_mul] at hi
      exact F.ne_pm hi.symm
    have e : FinSign.f F i = F.K.mul (F.K.add F.K.one (F.K.neg i)) (F.K.add F.K.one (F.K.neg i)) := by
      have id : FinSign.f F i = F.K.add (F.K.mul (F.K.add F.K.one (F.K.neg i)) (F.K.add F.K.one (F.K.neg i)))
          (F.K.mul (F.K.add i (F.K.neg F.K.one)) (F.K.add (F.K.mul i i) F.K.one)) := by
        show F.K.add (F.K.mul (F.K.mul i i) i) (F.K.neg i) = _
        lib_ring
      rw [id, hi, DetChain.add_neg' F.K F.K.one, DetChain.mul_zero, DetChain.add_zero']
    unfold FinSign.I
    rw [e, chi_sq F _ h1, ite_pos' _ _ rfl]
  have hM8 := FinSign.sign_mod8 F key hkey i hi
  rw [hIi] at hM8
  generalize hH : sumK Z (fun x => FinPairing.ltI key x (FinSign.rho F key x) * FinSign.J F key x) F.els = H2 at hM8
  match F.nonres with
  | ⟨n, hn0, hnr⟩ =>
    have hh0 : F.h ≠ 0 := fun e => hnr (by rw [e]; rfl)
    have hchin : chi F n = -1 := chi_neg_of F n hn0 hnr
    have hM := FinMoment.moment F
    have hG := FinClass.grouped F n hn0 hchin
    rw [hm1] at hM
    rw [hM] at hG
    have hP1 : PP F + -1 ≠ 0 := fun e => by
      have e2 : Int.ofNat (2 * F.h + 1) = Int.ofNat 1 := by
        have : PP F = (PP F + -1) + 1 := by lib_int
        show PP F = _; rw [this, e]; rfl
      have e3 : 2 * F.h = 0 := Nat.succ.inj (Int.ofNat.inj e2)
      apply hh0
      cases hh : F.h with
      | zero => rfl
      | succ h' => rw [hh] at e3; exact absurd e3 (fun e => Nat.noConfusion (show Nat.succ (2 * h' + 1) = 0 from by rw [← e]; lib_nat))
    have hAB : phi F F.K.one * phi F F.K.one + phi F n * phi F n = 4 * PP F := by
      have hz : (PP F + -1) * (phi F F.K.one * phi F F.K.one + phi F n * phi F n + -1 * (4 * PP F)) = 0 := by
        have : (PP F + -1) * (phi F F.K.one * phi F F.K.one + phi F n * phi F n + -1 * (4 * PP F))
            = (PP F + -1) * (phi F F.K.one * phi F F.K.one + phi F n * phi F n)
              + -1 * (2 * (PP F * ((1 + 1) * (PP F + -1)))) := by lib_int
        rw [this, ← hG]; lib_int
      cases LibInt.int_noZD _ _ hz with
      | inl h => exact absurd h hP1
      | inr h =>
        have h' : phi F F.K.one * phi F F.K.one + phi F n * phi F n + -1 * (4 * PP F) = 0 := h
        have : phi F F.K.one * phi F F.K.one + phi F n * phi F n
            = (phi F F.K.one * phi F F.K.one + phi F n * phi F n + -1 * (4 * PP F)) + 4 * PP F := by lib_int
        rw [this, h']; lib_int
    match CMModular.nat_sq (phi F F.K.one), CMModular.nat_sq (phi F n) with
    | ⟨a, ha, hsa⟩, ⟨b, hb, _⟩ =>
      rw [ha, hb] at hAB
      have hnat : a * a + b * b = 4 * (2 * F.h + 1) := Int.ofNat.inj hAB
      match CMModular.halves a b _ hnat with
      | ⟨u, v, hau, _, huv⟩ =>
        have hS : sumK Z (fun x => chi F (FinSign.f F x)) F.els = chi F i * phi F F.K.one := by
          rw [← FinConic.phi_scale F F.K.one _ hi0, F.K.one_mul, hi]
          exact sumK_ext Z _ _ (fun x => by
            show chi F (F.K.add (F.K.mul (F.K.mul x x) x) (F.K.neg x)) = chi F (F.K.mul x (F.K.add (F.K.mul x x) (F.K.neg F.K.one)))
            rw [show F.K.add (F.K.mul (F.K.mul x x) x) (F.K.neg x) = F.K.mul x (F.K.add (F.K.mul x x) (F.K.neg F.K.one)) by lib_ring]) _
        refine ⟨u, v, huv, ?_, ⟨H2, ?_⟩⟩
        · rw [hS]
          have hchi : chi F i = 1 ∨ chi F i = -1 := by
            cases FinClass.chi_cases F i with
            | inl h0 => exact absurd h0 (FinClass.chi_ne_zero F _ hi0)
            | inr h => exact h
          rw [← hau]
          cases hchi with
          | inl e => cases hsa with
            | inl e' => left; rw [e, e']; lib_int
            | inr e' => right; rw [e, e']; lib_int
          | inr e => cases hsa with
            | inl e' => right; rw [e, e']; lib_int
            | inr e' => left; rw [e, e']; lib_int
        · rw [hM8]
          show 3 + -1 * PP F + 4 * 1 + 8 * H2 = 7 + -1 * PP F + 8 * H2
          lib_int

end FinTrace

#print axioms FinTrace.fin_trace

namespace FinTrace

open YMChain FiniteRecChain FinField

/-- **Hasse's bound** for y² = x³ − x over every 𝔽_q containing i: (Σ_x χ(x³ − x))² ≤ 4q. -/
theorem hasse_bound {R : Type} [DecidableEq R] (F : FF R) (key : R → Nat) (hkey : ∀ x y, key x = key y → x = y)
    (i : R) (hi : F.K.mul i i = F.K.neg F.K.one) :
    ∃ s : Nat, (sumK FinConic.Z (fun x => chi F (FinSign.f F x)) F.els = Int.ofNat s ∨
      sumK FinConic.Z (fun x => chi F (FinSign.f F x)) F.els = -Int.ofNat s) ∧ s * s ≤ 4 * (2 * F.h + 1) := by
  match fin_trace F key hkey i hi with
  | ⟨u, v, huv, hS, _⟩ =>
    refine ⟨2 * u, hS, ?_⟩
    rw [← huv, show 2 * u * (2 * u) = 4 * (u * u) by lib_nat]
    exact Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)

/-- the value order on 𝔽_p is an injective key -/
theorem key_p (m : Nat) (x y : ZMod.Zp (2 * m + 1 + 1)) (h : x.val = y.val) : x = y := Subtype.ext h

end FinTrace

#print axioms FinTrace.hasse_bound
#print axioms FinTrace.key_p
