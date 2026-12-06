/-
  lang/CubicTrace — T43, cycle 54: the Frobenius trace of y² = x³ + 1 at p ≡ 1 (mod 3) is ±2u with p = u² + 3w².

  p = 2m + 3, p − 1 = 3N, g a primitive root, A_i = ψ(g^i) with ψ(a) = Σ_x χ(x³ + a).
    psi_zero       ψ(0) = 0
    chi_g          χ(g) = −1, χ(g²) = 1
    sumA2          A₀² + A₁² + A₂² = 6p            (CubicMoment.moment_c, CubicClass.group3, DLog.sum_split)
    sumA1          A₀ − A₁ + A₂ = 0                 (CubicJacob.twisted)
    psi_one_even   ψ(1) is even                     (#{x : x³ = −1} = 3, p odd)
    cubic_trace    ∃ u w, u² + 3w² = p ∧ Σ_x χ(x³ + 1) = ±2u
  Since a_p(y² = x³ + 1) = −Σ_x χ(x³ + 1), the trace at every split prime of ℤ[ω] is ±2u — the Hecke-character trace of
  ℚ(√−3) — and with CMEisen (a_p = 0 at p ≡ 2 mod 3) the CM correspondence for y² = x³ + 1 holds at every prime p > 3
  up to sign, as for y² = x³ − x (CMModular).

  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.CubicClass
import W1.lang.CubicMoment
import W1.lang.CMModular
import W1.lang.EisenNorm

namespace CubicTrace

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Jacobsthal JacobMoment CubicJacob CubicMoment DLog CubicClass OrdMul

variable (m : Nat)

theorem psi_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : psi m (ring (2 * m + 1 + 1)).zero = 0 := by
  show sumK Z (fun x => chi m ((ring (2 * m + 1 + 1)).add (cube m x) (ring (2 * m + 1 + 1)).zero)) (L m) = 0
  rw [sumK_ext Z _ (chi m) (fun x => by rw [DetChain.add_zero']; exact chi_cube m hpr x)]
  exact chi_sum m hpr

theorem chi_g (g : Zp (2 * m + 1 + 1))
    (hg : Ord (ring (2 * m + 1 + 1)) g (2 * m + 1 + 1)) : chi m g = -1 := by
  have hg0 : g ≠ (ring (2 * m + 1 + 1)).zero := fun h => by
    have := hg.1; rw [h, HasseCM.pw_zero_succ] at this; exact PowerSum.one_ne_zero' (2 * m + 1) this.symm
  cases JacobClass.chi_cases m g with
  | inl h0 => exact absurd h0 (JacobClass.chi_ne_zero m g hg0)
  | inr h =>
    cases h with
    | inr h1 => exact h1
    | inl h1 =>
      exfalso
      have hp := JacobClass.chi_pw_one m g h1
      match hg.2 (m + 1) hp with
      | ⟨c, hc⟩ =>
        cases c with
        | zero => rw [Nat.mul_zero] at hc; exact Nat.noConfusion hc
        | succ c =>
          have : 2 * m + 1 + 1 ≤ m + 1 := by rw [hc, Nat.mul_succ]; exact Nat.le_add_left _ _
          have h2 : m + 1 < 2 * m + 1 + 1 := Nat.succ_lt_succ (by rw [Nat.two_mul]; exact Nat.lt_succ_of_le (Nat.le_add_left m m))
          exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 this)

theorem chi_gg (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (g : Zp (2 * m + 1 + 1))
    (hg0 : g ≠ (ring (2 * m + 1 + 1)).zero) : chi m ((ring (2 * m + 1 + 1)).mul g g) = 1 := chi_sq m hpr g hg0

def nq (z : Zp (2 * m + 1 + 1)) : Int := if chi m z = -1 then 1 else 0

theorem chi_split (z : Zp (2 * m + 1 + 1)) : chi m z = 1 + -1 * delta Z z (ring (2 * m + 1 + 1)).zero + -2 * nq m z := by
  by_cases hz : z = (ring (2 * m + 1 + 1)).zero
  · rw [hz, chi_zero, delta_one m _ _ rfl]
    show (0 : Int) = 1 + -1 * 1 + -2 * (if (0 : Int) = -1 then 1 else 0)
    rw [ite_neg' _ _ (fun e => Int.noConfusion e)]; rfl
  · rw [delta_zero m _ _ hz]
    unfold nq
    cases JacobClass.chi_cases m z with
    | inl h0 => exact absurd h0 (JacobClass.chi_ne_zero m z hz)
    | inr h =>
      cases h with
      | inl h1 => rw [h1, ite_neg' _ _ (fun e => Int.noConfusion e)]; rfl
      | inr h1 => rw [h1, ite_pos' _ _ rfl]; rfl

theorem delta_cube_neg (z : Zp (2 * m + 1 + 1)) :
    delta Z ((ring (2 * m + 1 + 1)).add (cube m z) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).zero = delta Z (cube m ((ring (2 * m + 1 + 1)).neg z)) (ring (2 * m + 1 + 1)).one := by
  have ec : cube m ((ring (2 * m + 1 + 1)).neg z) = (ring (2 * m + 1 + 1)).neg (cube m z) := by unfold cube; lib_ring
  rw [ec]
  by_cases h : (ring (2 * m + 1 + 1)).add (cube m z) (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).zero
  · have h' : (ring (2 * m + 1 + 1)).neg (cube m z) = (ring (2 * m + 1 + 1)).one := by
      have := DetChain.neg_unique (ring (2 * m + 1 + 1)) _ _ h
      rw [this, DetChain.neg_neg']
    rw [delta_one m _ _ h, delta_one m _ _ h']
  · have h' : (ring (2 * m + 1 + 1)).neg (cube m z) ≠ (ring (2 * m + 1 + 1)).one := fun e => h (by rw [← e]; exact (ring (2 * m + 1 + 1)).add_neg _)
    rw [delta_zero m _ _ h, delta_zero m _ _ h']

/-- **ψ(1) is even**: ψ(1) = 2 (m − Σ nq). -/
theorem psi_one_even (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (w : Zp (2 * m + 1 + 1))
    (hw1 : w ≠ (ring (2 * m + 1 + 1)).one) (hw3 : cube m w = (ring (2 * m + 1 + 1)).one) :
    psi m (ring (2 * m + 1 + 1)).one = 2 * (Int.ofNat m + -1 * sumK Z (fun x => nq m ((ring (2 * m + 1 + 1)).add (cube m x) (ring (2 * m + 1 + 1)).one)) (L m)) := by
  show sumK Z (fun x => chi m ((ring (2 * m + 1 + 1)).add (cube m x) (ring (2 * m + 1 + 1)).one)) (L m) = _
  have pt : ∀ x, chi m ((ring (2 * m + 1 + 1)).add (cube m x) (ring (2 * m + 1 + 1)).one) = Z.add (Z.add 1 (Z.mul (-1) (delta Z (cube m ((ring (2 * m + 1 + 1)).neg x)) (ring (2 * m + 1 + 1)).one)))
      (Z.mul (-2) (nq m ((ring (2 * m + 1 + 1)).add (cube m x) (ring (2 * m + 1 + 1)).one))) := fun x => by
    rw [chi_split, delta_cube_neg]; rfl
  rw [sumK_ext Z _ _ pt, sumK_add, sumK_add, ← mul_sumK, ← mul_sumK, sum_one]
  have hneg : sumK Z (fun x => delta Z (cube m ((ring (2 * m + 1 + 1)).neg x)) (ring (2 * m + 1 + 1)).one) (L m) = 3 := by
    have hr := reindex Z (L m) (compL m) (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).neg (fun x => DetChain.neg_neg' (ring (2 * m + 1 + 1)) x)
      (fun x => DetChain.neg_neg' (ring (2 * m + 1 + 1)) x) (fun y => delta Z (cube m y) (ring (2 * m + 1 + 1)).one)
    rw [hr]
    exact count_roots m hpr w hw1 hw3
  rw [hneg]
  have hP : Int.ofNat (2 * m + 1 + 1 + 1) = Int.ofNat m + Int.ofNat m + 3 := by
    rw [show 2 * m + 1 + 1 + 1 = m + m + 3 by lib_nat]; rfl
  show Int.ofNat (2 * m + 1 + 1 + 1) + -1 * 3 + -2 * _ = _
  rw [hP]
  lib_int

theorem cancel_N (N : Nat) (hN : N ≠ 0) (X Y : Int) (h : Int.ofNat N * X = Int.ofNat N * Y) : X = Y := by
  have h0 : Int.ofNat N * (X + -1 * Y) = 0 := by
    rw [show Int.ofNat N * (X + -1 * Y) = Int.ofNat N * X + -1 * (Int.ofNat N * Y) by lib_int, h]; lib_int
  cases LibInt.int_noZD _ _ h0 with
  | inl h1 => exact absurd (Int.ofNat.inj h1) hN
  | inr h1 =>
    have h2 : X + -1 * Y = 0 := h1
    have : X = (X + -1 * Y) + Y := by lib_int
    rw [this, h2]; lib_int

/-- **The Frobenius trace of y² = x³ + 1 at p ≡ 1 (mod 3) is ±2u with p = u² + 3w².** -/
theorem cubic_trace (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (N : Nat)
    (hN : 2 * m + 1 + 1 = 3 * N) :
    ∃ u w : Nat, u * u + 3 * (w * w) = 2 * m + 1 + 1 + 1 ∧
      (psi m (ring (2 * m + 1 + 1)).one = Int.ofNat (2 * u) ∨ psi m (ring (2 * m + 1 + 1)).one = -Int.ofNat (2 * u)) := by
  have hN0 : N ≠ 0 := fun e => by rw [e] at hN; exact Nat.noConfusion hN
  match PrimRoot.primitive_root (2 * m + 1) hpr,
      CycloSplit.split_of_dvd (2 * m + 1) hpr 1 ⟨N, by rw [hN]; lib_nat⟩ with
  | ⟨g, hg⟩, ⟨w, hw1, hw3'⟩ =>
    have hw3 : cube m w = (ring (2 * m + 1 + 1)).one := by
      rw [← hw3', show (1 + 2 : Nat) = 3 from rfl, Eisen.pw3]; unfold cube; lib_ring
    have hg0 : g ≠ (ring (2 * m + 1 + 1)).zero := fun h => by
      have := hg.1; rw [h, HasseCM.pw_zero_succ] at this; exact PowerSum.one_ne_zero' (2 * m + 1) this.symm
    have hP : P m = 3 * Int.ofNat N + 1 := by
      show Int.ofNat (2 * m + 1 + 1 + 1) = _
      rw [hN]; rfl
    -- second moment, grouped
    have hpw : pows (2 * m + 1) g (2 * m + 1 + 1) = pows (2 * m + 1) g (3 * N) := congrArg (pows (2 * m + 1) g) hN
    have M := moment_c m hpr w hw1 hw3
    rw [show L m = CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1) from rfl,
      sum_split (2 * m + 1) Z hpr g hg, hpw,
      group3 (2 * m + 1) hpr g hg0 (fun a => psi m a * psi m a) (fun a t ht => psi_sq_const m hpr a t ht) N,
      psi_zero m hpr] at M
    have S2 : psi m (ring (2 * m + 1 + 1)).one * psi m (ring (2 * m + 1 + 1)).one + psi m g * psi m g + psi m ((ring (2 * m + 1 + 1)).mul g g) * psi m ((ring (2 * m + 1 + 1)).mul g g)
        = 6 * P m := by
      apply cancel_N N hN0
      have : Int.ofNat N * (6 * P m) = 2 * P m * (P m + -1) := by rw [hP]; lib_int
      rw [this, ← M]
      show Int.ofNat N * _ = (0 * 0 : Int) + Int.ofNat N * _
      lib_int
    -- twisted sum, grouped
    have T := twisted m hpr
    rw [show L m = CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1) from rfl,
      sum_split (2 * m + 1) Z hpr g hg, hpw,
      group3 (2 * m + 1) hpr g hg0 (fun a => chi m a * psi m a) (fun a t ht => chi_psi_const m hpr a t ht) N,
      chi_zero, chi_one, chi_g m g hg, chi_gg m hpr g hg0] at T
    have S1 : psi m (ring (2 * m + 1 + 1)).one + -1 * psi m g + psi m ((ring (2 * m + 1 + 1)).mul g g) = 0 := by
      apply cancel_N N hN0
      rw [show Int.ofNat N * 0 = 0 by lib_int, ← T]
      show _ = 0 * psi m (ring (2 * m + 1 + 1)).zero + _
      lib_int
    -- ψ(1) = 2c
    have hE := psi_one_even m hpr w hw1 hw3
    generalize hc : Int.ofNat m + -1 * sumK Z (fun x => nq m ((ring (2 * m + 1 + 1)).add (cube m x) (ring (2 * m + 1 + 1)).one)) (L m) = c at hE
    -- (A₂ + c)² + 3c² = 3p
    have key : (psi m ((ring (2 * m + 1 + 1)).mul g g) + c) * (psi m ((ring (2 * m + 1 + 1)).mul g g) + c) + 3 * (c * c) = 3 * P m := by
      have h1 : psi m g = psi m (ring (2 * m + 1 + 1)).one + psi m ((ring (2 * m + 1 + 1)).mul g g) := by
        have e : psi m (ring (2 * m + 1 + 1)).one + psi m ((ring (2 * m + 1 + 1)).mul g g)
            = (psi m (ring (2 * m + 1 + 1)).one + -1 * psi m g + psi m ((ring (2 * m + 1 + 1)).mul g g)) + psi m g := by lib_int
        rw [S1] at e
        rw [e]; lib_int
      rw [h1, hE] at S2
      apply cancel_N 2 (fun e => Nat.noConfusion e)
      show (2 : Int) * _ = 2 * _
      rw [show (2 : Int) * (3 * P m) = 6 * P m by lib_int, ← S2]
      lib_int
    match CMModular.nat_sq (psi m ((ring (2 * m + 1 + 1)).mul g g) + c), CMModular.nat_sq c with
    | ⟨n, hn, _⟩, ⟨u, hu, hsu⟩ =>
      rw [hn, hu] at key
      have key' : Int.ofNat (n * n + 3 * (u * u)) = Int.ofNat (3 * (2 * m + 1 + 1 + 1)) := key
      have hnat := Int.ofNat.inj key'
      have h3 : 3 ∣ n * n := by
        have a : Dv (2 + 1) (3 * (u * u) + n * n) := ⟨2 * m + 1 + 1 + 1, by rw [Nat.add_comm, hnat]; lib_nat⟩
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

end CubicTrace

#print axioms CubicTrace.psi_zero
#print axioms CubicTrace.chi_g
#print axioms CubicTrace.chi_gg
#print axioms CubicTrace.chi_split
#print axioms CubicTrace.delta_cube_neg
#print axioms CubicTrace.psi_one_even
#print axioms CubicTrace.cancel_N
#print axioms CubicTrace.cubic_trace
