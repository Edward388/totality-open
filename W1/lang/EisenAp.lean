/-
  lang/EisenAp — T43, cycle 155: the exact formula for y² = x³ + 1 at every split p (p ≡ 1 mod 3).

  p = 2m + 3 prime, 3 | p − 1. For ANY x, y with x² + 3y² = p and x ≡ 1 (mod 3):
    three_ne_r, p_ne_three        3k ≠ 1, 2;  3 | p − 1 ⇒ p ≠ 3
    eisen_ap                      Σ_{t ∈ 𝔽_p} χ(t³ + 1) = −2x,   i.e. a_p = 2x
    eisen_exists                  such an x exists
    count_mod6                    6 | #E(𝔽_p) = p + 1 − a_p
  (FinCubicExact: ψ(1) = ±2u with u² + 3w² = p; EisenUnique: x = ±u; FinCubicTrace: ψ(1) ≡ 1 mod 3 fixes the sign.)
  This is a_p = ψ(π) + ψ(π̄) for π = x + y√−3 ≡ 1 mod 3, the Hecke character of ℚ(√−3) attached to y² = x³ + 1,
  with no choice left — the Eisenstein counterpart of GaussAp.

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.EisenUnique
import W1.lang.FinCubicExact

namespace EisenAp

open FTAChain ZMod YMChain FiniteRecChain

theorem three_ne_r (k : Int) (r : Nat) (hr0 : r ≠ 0) (hr : r < 3) (h : 3 * k = Int.ofNat r) : False := by
  cases k with
  | ofNat q =>
    have e : 3 * q = r := Int.ofNat.inj h
    cases q with
    | zero => exact hr0 e.symm
    | succ q =>
      have : 3 * (q + 1) ≥ 3 := Nat.le_add_left 3 (3 * q)
      rw [e] at this; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hr this)
  | negSucc q =>
    have e : (3 : Int) * Int.negSucc q = Int.negSucc (3 * q + 2) := by
      show -(3 * Int.ofNat (q + 1)) = Int.negSucc (3 * q + 2)
      rw [show (3 : Int) * Int.ofNat (q + 1) = Int.ofNat (3 * q + 2 + 1) by
        show Int.ofNat (3 * (q + 1)) = Int.ofNat (3 * q + 2 + 1); rw [show 3 * (q + 1) = 3 * q + 2 + 1 by lib_nat]]
      rfl
    rw [e] at h
    exact Int.noConfusion h

theorem p_ne_three (m N : Nat) (hN : 2 * (m + 1) = 3 * N) : 2 * m + 1 + 1 + 1 ≠ 3 := fun e => by
  have hm : m = 0 := by
    cases m with
    | zero => rfl
    | succ k => exact absurd (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj ((show 2 * (k + 1) + 1 + 1 + 1 = 2 * k + 2 + 1 + 1 + 1 by lib_nat).symm.trans e)))) (fun h => Nat.noConfusion h)
  rw [hm] at hN
  exact three_ne_r (Int.ofNat N) 2 (fun h => Nat.noConfusion h) (Nat.lt_succ_self 2)
    (congrArg Int.ofNat hN.symm)

/-- **y² = x³ + 1: Σ_t χ(t³ + 1) = −2x for every x ≡ 1 (mod 3) with x² + 3y² = p.** -/
theorem eisen_ap (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (N : Nat)
    (hN : 2 * (m + 1) = 3 * N) (x y : Int) (hxy : x * x + 3 * (y * y) = Int.ofNat (2 * m + 1 + 1 + 1))
    (hx : ∃ s, x = 3 * s + 1) :
    FinCubic.psi (FinField.ffp m hpr) (FinField.ffp m hpr).K.one = -2 * x := by
  match FinCubicExact.fin_cubic_trace (FinField.ffp m hpr) N hN, FinCubicTrace.psi_one_mod3_ff (FinField.ffp m hpr) N hN, hx with
  | ⟨u, w, huw, hpsi⟩, ⟨T, hT⟩, ⟨s, hs⟩ =>
    have huw' : Int.ofNat u * Int.ofNat u + 3 * (Int.ofNat w * Int.ofNat w) = Int.ofNat (2 * m + 1 + 1 + 1) :=
      congrArg Int.ofNat (huw.trans (show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by lib_nat))
    have hsq := EisenUnique.eisen_unique (2 * m + 1) hpr (p_ne_three m N hN) x y (Int.ofNat u) (Int.ofNat w) hxy huw'
    have hpm : FinCubic.psi (FinField.ffp m hpr) (FinField.ffp m hpr).K.one = 2 * x ∨
        FinCubic.psi (FinField.ffp m hpr) (FinField.ffp m hpr).K.one = -2 * x := by
      have h2u : Int.ofNat (2 * u) = 2 * Int.ofNat u := rfl
      cases QuarticFamily.sq_eq _ _ hsq with
      | inl e =>
        cases hpsi with
        | inl h => left; rw [h, h2u, e]
        | inr h => right; rw [h, h2u, e]; lib_int
      | inr e =>
        cases hpsi with
        | inl h => right; rw [h, h2u, e]; lib_int
        | inr h => left; rw [h, h2u, e]; lib_int
    cases hpm with
    | inl h =>
      exfalso
      apply three_ne_r (T - 2 * s) 1 (fun h => Nat.noConfusion h) (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
      have : 2 * x = 1 + 3 * T := h.symm.trans hT
      rw [hs] at this
      show _ = 1
      rw [show 3 * (T - 2 * s) = 1 + 3 * T + -(2 * (3 * s + 1)) + 1 by lib_int, ← this]; lib_int
    | inr h => exact h

/-- **Existence: there is an x ≡ 1 (mod 3) with x² + 3y² = p, and then a_p = 2x.** -/
theorem eisen_exists (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (N : Nat)
    (hN : 2 * (m + 1) = 3 * N) :
    ∃ x y : Int, x * x + 3 * (y * y) = Int.ofNat (2 * m + 1 + 1 + 1) ∧ (∃ s, x = 3 * s + 1) ∧
      FinCubic.psi (FinField.ffp m hpr) (FinField.ffp m hpr).K.one = -2 * x := by
  match FinCubicExact.fin_cubic_trace (FinField.ffp m hpr) N hN, FinCubicTrace.psi_one_mod3_ff (FinField.ffp m hpr) N hN with
  | ⟨u, w, huw, hpsi⟩, ⟨T, hT⟩ =>
    have huw' : Int.ofNat u * Int.ofNat u + 3 * (Int.ofNat w * Int.ofNat w) = Int.ofNat (2 * m + 1 + 1 + 1) :=
      congrArg Int.ofNat (huw.trans (show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by lib_nat))
    have h2u : Int.ofNat (2 * u) = 2 * Int.ofNat u := rfl
    generalize FinCubic.psi (FinField.ffp m hpr) (FinField.ffp m hpr).K.one = S at hpsi hT ⊢
    have fin : ∀ x : Int, x * x = Int.ofNat u * Int.ofNat u → S = -2 * x →
        ∃ x y : Int, x * x + 3 * (y * y) = Int.ofNat (2 * m + 1 + 1 + 1) ∧ (∃ s, x = 3 * s + 1) ∧ S = -2 * x :=
      fun x hx hS => ⟨x, Int.ofNat w, by rw [hx]; exact huw', ⟨x + T, by
        have : -2 * x = 1 + 3 * T := hS.symm.trans hT
        rw [show 3 * (x + T) + 1 = 3 * x + (1 + 3 * T) by lib_int, ← this]; lib_int⟩, hS⟩
    cases hpsi with
    | inl h => exact fin (-Int.ofNat u) (by lib_int) (by rw [h, h2u]; lib_int)
    | inr h => exact fin (Int.ofNat u) rfl (by rw [h, h2u]; lib_int)

/-- **6 | #E(𝔽_p) = p + 1 + Σ_t χ(t³ + 1)** for y² = x³ + 1 at every p ≡ 1 (mod 3). -/
theorem count_mod6 (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (N : Nat)
    (hN : 2 * (m + 1) = 3 * N) :
    ∃ k, Int.ofNat (2 * m + 1 + 1 + 1) + 1 + FinCubic.psi (FinField.ffp m hpr) (FinField.ffp m hpr).K.one = 6 * k := by
  match eisen_exists m hpr N hN with
  | ⟨x, y, hxy, ⟨s, hs⟩, hpsi⟩ =>
    rw [hpsi]
    have hm : Int.ofNat (2 * m + 1 + 1 + 1) = 2 * Int.ofNat m + 3 := rfl
    have e3 : 2 * (Int.ofNat m + 2 + -x) = 3 * (3 * (s * s) + y * y) := by
      rw [show 2 * (Int.ofNat m + 2 + -x) = (2 * Int.ofNat m + 3) + 1 + -2 * x by lib_int, ← hm, ← hxy, hs]; lib_int
    cases FermatUnique.int_euclid 1 Eisen.prime3 2 _ _ (e3.trans rfl) with
    | inl h =>
      match h with
      | ⟨c, hc⟩ => exact absurd (hc.symm.trans rfl) (fun e => three_ne_r c 2 (fun h => Nat.noConfusion h) (Nat.lt_succ_self 2) e)
    | inr h =>
      match h with
      | ⟨c, hc⟩ =>
        exact ⟨c, by
          have : Int.ofNat m + 2 + -x = 3 * c := hc
          rw [hm, show 2 * Int.ofNat m + 3 + 1 + -2 * x = 2 * (Int.ofNat m + 2 + -x) by lib_int, this]; lib_int⟩

end EisenAp

#print axioms EisenAp.three_ne_r
#print axioms EisenAp.p_ne_three
#print axioms EisenAp.eisen_ap
#print axioms EisenAp.eisen_exists
#print axioms EisenAp.count_mod6
