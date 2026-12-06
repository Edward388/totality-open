/-
  lang/FinCubicExact — T43, cycle 83: y² = x³ + 1 over every finite field 𝔽_q with q ≡ 1 (mod 3).

    psi_zero, chi_g, chi_gg     ψ(0) = 0, χ(g) = −1 for a primitive root, χ(g²) = 1
    fin_cubic_trace             ∃ u w, u² + 3w² = q ∧ ψ(1) = ±2u
  Port of CubicTrace to the interface (FinCubic, FinCubicTrace, FinCyclic, FinDLog).

  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.FinCubicTrace
import W1.lang.CMModular
import W1.lang.EisenNorm

namespace FinCubicExact

open FTAChain YMChain FiniteRecChain FinField FinConic FinMoment FinCubic FinDLog OrdMul

variable {R : Type} [DecidableEq R] (F : FF R)

theorem cancel_N (N : Nat) (hN : N ≠ 0) (X Y : Int) (h : Int.ofNat N * X = Int.ofNat N * Y) : X = Y :=
  CubicTrace.cancel_N N hN X Y h

theorem psi_zero : psi F F.K.zero = 0 := by
  show sumK Z (fun x => chi F (F.K.add (cube F x) F.K.zero)) F.els = 0
  rw [sumK_ext Z _ (chi F) (fun x => by rw [DetChain.add_zero']; exact FinConic.chi_cube F x)]
  exact chi_sum F

theorem chi_g (g : R) (hg : Ord F.K g (2 * F.h)) : chi F g = -1 := by
  have hg0 := FinDLog.g_ne_zero F g hg
  cases FinClass.chi_cases F g with
  | inl h0 => exact absurd h0 (FinClass.chi_ne_zero F g hg0)
  | inr h =>
    cases h with
    | inr h1 => exact h1
    | inl h1 =>
      exfalso
      have hp := FinClass.chi_pw_one F g h1
      match hg.2 F.h hp with
      | ⟨c, hc⟩ =>
        have hpos := FinCyclic.h_pos F
        cases c with
        | zero => rw [Nat.mul_zero] at hc; rw [hc] at hpos; exact Nat.not_succ_le_zero 0 hpos
        | succ c =>
          have : 2 * F.h ≤ F.h := by
            calc 2 * F.h ≤ 2 * F.h * c + 2 * F.h := Nat.le_add_left _ _
              _ = F.h := hc.symm
          have h2 : F.h < 2 * F.h := by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hpos
          exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 this)

theorem chi_gg (g : R) (hg0 : g ≠ F.K.zero) : chi F (F.K.mul g g) = 1 := chi_sq F g hg0

theorem fin_cubic_trace (N : Nat) (hN : 2 * F.h = 3 * N) :
    ∃ u w : Nat, u * u + 3 * (w * w) = 2 * F.h + 1 ∧
      (psi F F.K.one = Int.ofNat (2 * u) ∨ psi F F.K.one = -Int.ofNat (2 * u)) := by
  have hN0 : N ≠ 0 := fun e => by
    rw [e] at hN
    have := FinCyclic.h_pos F
    have h2 : 2 * 1 ≤ 2 * F.h := Nat.mul_le_mul_left 2 this
    rw [hN] at h2; exact Nat.not_succ_le_zero 1 h2
  match FinCyclic.primitive_root_ff F, FinCyclic.split_pow_ff F 1 0 ⟨N, by rw [hN]; lib_nat⟩ with
  | ⟨g, hg⟩, ⟨w, hw3', hw1'⟩ =>
    have hw1 : w ≠ F.K.one := fun e => hw1' (by rw [e]; exact TwoPower.pwone F.K _)
    have hw3 : cube F w = F.K.one := by
      rw [← hw3']; show _ = F.K.mul (F.K.mul (F.K.mul F.K.one w) w) w; unfold cube; lib_ring
    have hg0 : g ≠ F.K.zero := FinDLog.g_ne_zero F g hg
    have hP : PP F = 3 * Int.ofNat N + 1 := by
      show Int.ofNat (2 * F.h + 1) = _
      rw [hN]; rfl
    -- second moment, grouped
    have hpw : pows F g (2 * F.h) = pows F g (3 * N) := congrArg (pows F g) hN
    have M := moment_c F w hw1 hw3
    rw [sum_split_ff F Z g hg _ F.comp, hpw,
      FinCubicTrace.group3_ff F g hg0 (fun a => psi F a * psi F a) (fun a t ht => psi_sq_const F a t ht) N,
      psi_zero F] at M
    have S2 : psi F F.K.one * psi F F.K.one + psi F g * psi F g + psi F (F.K.mul g g) * psi F (F.K.mul g g)
        = 6 * PP F := by
      apply cancel_N N hN0
      have : Int.ofNat N * (6 * PP F) = 2 * PP F * (PP F + -1) := by rw [hP]; lib_int
      rw [this, ← M]
      show Int.ofNat N * _ = (0 * 0 : Int) + Int.ofNat N * _
      lib_int
    -- twisted sum, grouped
    have T := twisted F
    rw [sum_split_ff F Z g hg _ F.comp, hpw,
      FinCubicTrace.group3_ff F g hg0 (fun a => chi F a * psi F a) (fun a t ht => chi_psi_const F a t ht) N,
      chi_zero, FinConic.chi_one F, chi_g F g hg, chi_gg F g hg0] at T
    have S1 : psi F F.K.one + -1 * psi F g + psi F (F.K.mul g g) = 0 := by
      apply cancel_N N hN0
      rw [show Int.ofNat N * 0 = 0 by lib_int, ← T]
      show _ = 0 * psi F F.K.zero + _
      lib_int
    -- ψ(1) = 2c
    have hE := FinCubicTrace.psi_one_even F w hw1 hw3
    generalize hc : Int.ofNat F.h + -1 + -1 * sumK Z (fun x => FinCubicTrace.nq F (F.K.add (cube F x) F.K.one)) F.els = c at hE
    -- (A₂ + c)² + 3c² = 3p
    have key : (psi F (F.K.mul g g) + c) * (psi F (F.K.mul g g) + c) + 3 * (c * c) = 3 * PP F := by
      have h1 : psi F g = psi F F.K.one + psi F (F.K.mul g g) := by
        have e : psi F F.K.one + psi F (F.K.mul g g)
            = (psi F F.K.one + -1 * psi F g + psi F (F.K.mul g g)) + psi F g := by lib_int
        rw [S1] at e
        rw [e]; lib_int
      rw [h1, hE] at S2
      apply cancel_N 2 (fun e => Nat.noConfusion e)
      show (2 : Int) * _ = 2 * _
      rw [show (2 : Int) * (3 * PP F) = 6 * PP F by lib_int, ← S2]
      lib_int
    match CMModular.nat_sq (psi F (F.K.mul g g) + c), CMModular.nat_sq c with
    | ⟨n, hn, _⟩, ⟨u, hu, hsu⟩ =>
      rw [hn, hu] at key
      have key' : Int.ofNat (n * n + 3 * (u * u)) = Int.ofNat (3 * (2 * F.h + 1)) := key
      have hnat := Int.ofNat.inj key'
      have h3 : 3 ∣ n * n := by
        have a : Dv (2 + 1) (3 * (u * u) + n * n) := ⟨2 * F.h + 1, by rw [Nat.add_comm, hnat]; lib_nat⟩
        have b : Dv (2 + 1) (3 * (u * u)) := ⟨u * u, by lib_nat⟩
        exact PrimRoot.dvd_of_dv (dv_sub 2 _ _ b a)
      have h3' : 3 ∣ n := by
        cases LibGcd.euclid_prime EisenNorm.prime3' h3 with
        | inl x => exact x
        | inr x => exact x
      match h3' with
      | ⟨wv, ewv⟩ =>
        refine ⟨u, wv, ?_, ?_⟩
        · apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 2)
          rw [← hnat, ewv]; lib_nat
        · rw [hE]
          cases hsu with
          | inl e => left; rw [e]; show 2 * Int.ofNat u = Int.ofNat (2 * u); rfl
          | inr e => right; rw [e]; show 2 * -Int.ofNat u = -Int.ofNat (2 * u)
                     show 2 * -Int.ofNat u = -(2 * Int.ofNat u); lib_int


end FinCubicExact

#print axioms FinCubicExact.cancel_N
#print axioms FinCubicExact.psi_zero
#print axioms FinCubicExact.chi_g
#print axioms FinCubicExact.chi_gg
#print axioms FinCubicExact.fin_cubic_trace
