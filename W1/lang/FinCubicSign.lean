/-
  lang/FinCubicSign — T43, cycle 85: the exact sign and Hasse's bound for y² = x³ + 1 over every 𝔽_q with q ≡ 1 (mod 3).

    fin_cubic_exact   ∃ a b ∈ ℤ, a² + 3b² = q, a ≡ 1 (mod 3), −Σ_x χ(x³ + 1) = 2a
    fin_hasse3        (Σ_x χ(x³ + 1))² ≤ 4q                    (Hasse's bound for this curve over every such field)
  Port of CubicSign.cubic_exact to the interface: the Frobenius trace of y² = x³ + 1 over 𝔽_q is the trace 2a of the
  primary Eisenstein integer a + b√−3 of norm q (q = p, p², … — the Hecke character of ℚ(√−3) at every prime power).

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.FinCubicExact
import W1.lang.CubicSign

namespace FinCubicSign

open FTAChain YMChain FiniteRecChain FinField FinConic FinMoment FinCubic

variable {R : Type} [DecidableEq R] (F : FF R)

theorem fin_cubic_exact (N : Nat) (hN : 2 * F.h = 3 * N) :
    ∃ a b : Int, a * a + 3 * (b * b) = Int.ofNat (2 * F.h + 1) ∧ LibGcd.IDv 3 (a - 1) ∧ -psi F F.K.one = 2 * a := by
  match FinCubicExact.fin_cubic_trace F N hN, FinCubicTrace.psi_one_mod3_ff F N hN with
  | ⟨u, w, huw, hs⟩, ⟨T, hT⟩ =>
    have hs' : psi F F.K.one = 2 * Int.ofNat u ∨ psi F F.K.one = 2 * -Int.ofNat u := by
      cases hs with
      | inl e => left; rw [e]; rfl
      | inr e => right; rw [e]; show -(2 * Int.ofNat u) = 2 * -Int.ofNat u; lib_int
    -- 1 + T is even
    have hev : ∃ s, 1 + T = 2 * s := by
      match GaussInt.int_even_odd (1 + T) with
      | Or.inl h => exact h
      | Or.inr ⟨s0, h0⟩ =>
        exfalso
        have hodd : psi F F.K.one = 2 * (s0 + T) + 1 := by
          rw [hT]
          calc 1 + 3 * T = (1 + T) + 2 * T := by lib_int
            _ = 2 * (s0 + T) + 1 := by rw [h0]; lib_int
        cases hs' with
        | inl e => exact GaussInt.int_odd_ne_even (s0 + T) (Int.ofNat u) (hodd.symm.trans e)
        | inr e => exact GaussInt.int_odd_ne_even (s0 + T) (-Int.ofNat u) (hodd.symm.trans e)
    match hev with
    | ⟨s0, hs2⟩ =>
      have hTs : T = 2 * s0 + -1 := by
        calc T = (1 + T) + -1 := by lib_int
          _ = 2 * s0 + -1 := by rw [hs2]
      have hpsi : psi F F.K.one = 2 * (3 * s0 + -1) := by rw [hT, hTs]; lib_int
      have hu : 3 * s0 + -1 = Int.ofNat u ∨ 3 * s0 + -1 = -Int.ofNat u := by
        cases hs' with
        | inl e => left; exact CubicTrace.cancel_N 2 (fun e => Nat.noConfusion e) _ _ (hpsi.symm.trans e)
        | inr e => right; exact CubicTrace.cancel_N 2 (fun e => Nat.noConfusion e) _ _ (hpsi.symm.trans e)
      refine ⟨1 + -3 * s0, Int.ofNat w, ?_, ⟨-s0, by lib_int⟩, ?_⟩
      · have hsq : (1 + -3 * s0) * (1 + -3 * s0) = Int.ofNat u * Int.ofNat u := by
          cases hu with
          | inl e => rw [← e]; lib_int
          | inr e =>
            have : Int.ofNat u = -(3 * s0 + -1) := by rw [e]; lib_int
            rw [this]; lib_int
        rw [hsq]
        show Int.ofNat (u * u + 3 * (w * w)) = _
        rw [huw]
      · rw [hpsi]; lib_int


theorem sq_nn : ∀ x : Int, ∃ n : Nat, x * x = Int.ofNat n
  | Int.ofNat n => ⟨n * n, rfl⟩
  | Int.negSucc n => ⟨(n + 1) * (n + 1), rfl⟩

/-- **Hasse's bound**: a² ≤ 4q for a = −Σ_x χ(x³ + 1). -/
theorem fin_hasse3 (N : Nat) (hN : 2 * F.h = 3 * N) :
    ∃ s : Nat, psi F F.K.one * psi F F.K.one + Int.ofNat s = 4 * Int.ofNat (2 * F.h + 1) := by
  match fin_cubic_exact F N hN with
  | ⟨a, b, hab, _, hs⟩ =>
    match sq_nn b with
    | ⟨n, hn⟩ =>
      refine ⟨12 * n, ?_⟩
      have e : psi F F.K.one = -(2 * a) := by rw [← hs]; lib_int
      rw [e, ← hab, show Int.ofNat (12 * n) = 12 * Int.ofNat n from rfl, ← hn]
      lib_int

end FinCubicSign

#print axioms FinCubicSign.fin_cubic_exact
#print axioms FinCubicSign.sq_nn
#print axioms FinCubicSign.fin_hasse3
