/-
  lang/CMModular — T43, cycle 46: the Frobenius trace of y² = x³ − x at split primes is ±2u, p = u² + v² — in integers.

  p = 4k + 5 (m = 2k + 1, p = 2m + 3), χ, φ as before. Then
    chi_neg_one        χ(−1) = 1                                       (GaussSplit)
    sum4p              φ(1)² + φ(n)² = 4p                               (JacobMoment.moment, JacobClass.grouped, p − 1 ≠ 0)
    nat_sq             every integer s has s² = |s|² with |s| ∈ ℕ
    halves             a² + b² = 4p in ℕ ⇒ a = 2u, b = 2v, u² + v² = p
    phi_neg_one        φ(−1) = ±φ(1)                                    (φ(i² · 1) = χ(i) φ(1))
    cm_trace           ∃ u v, u² + v² = p ∧ (Σ_x χ(x³ − x) = 2u ∨ Σ_x χ(x³ − x) = −2u)
  Since #E(𝔽_p) = p + 1 + Σ_x χ(x³ − x), the trace a_p = −Σ_x χ(x³ − x) is ±2u: on the automorphic side the Hecke
  character of ℚ(i) gives ψ(π) + ψ(π̄) = ±2u for π = u + vi — the trace formula of the CM newform of y² = x³ − x, now as an
  integer identity at every split prime (CMInert: a_p = 0 at every inert prime).

  Lean 4 core only, proofs by hand (lib_int, lib_nat, lib_ring), no axioms.
-/
import W1.lang.JacobClass
import W1.lang.GaussSplit
import W1.QRChain

namespace CMModular

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Jacobsthal JacobMoment JacobClass QRChain

theorem nat_sq (s : Int) : ∃ a : Nat, s * s = Int.ofNat (a * a) ∧ (s = Int.ofNat a ∨ s = -Int.ofNat a) := by
  cases s with
  | ofNat a => exact ⟨a, rfl, Or.inl rfl⟩
  | negSucc a => exact ⟨a + 1, rfl, Or.inr rfl⟩

theorem par_sq' (u : Nat) : par (u * u) = par u := by rw [par_mul]; cases par u <;> rfl

theorem halves (a b p : Nat) (h : a * a + b * b = 4 * p) : ∃ u v, a = 2 * u ∧ b = 2 * v ∧ u * u + v * v = p := by
  have hp : par (a * a + b * b) = false := by rw [h, par_mul]; rfl
  rw [par_add, par_sq', par_sq'] at hp
  cases ha : par a with
  | true =>
    have hb : par b = true := by rw [ha] at hp; revert hp; cases par b <;> intro e <;> first | rfl | exact Bool.noConfusion e
    match (par_split a).2 ha, (par_split b).2 hb with
    | ⟨x, ex⟩, ⟨y, ey⟩ =>
      exfalso
      have e : 2 * (2 * (x * x + x + y * y + y) + 1) = 2 * (2 * p) := by
        have h' := h
        rw [ex, ey] at h'
        rw [show 2 * (2 * p) = 4 * p by lib_nat, ← h']
        lib_nat
      have e2 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) e
      have := congrArg par e2
      rw [par_add, par_mul 2, par_mul 2] at this
      exact Bool.noConfusion this
  | false =>
    have hb : par b = false := by rw [ha] at hp; revert hp; cases par b <;> intro e <;> first | rfl | exact Bool.noConfusion e
    match (par_split a).1 ha, (par_split b).1 hb with
    | ⟨x, ex⟩, ⟨y, ey⟩ =>
      refine ⟨x, y, by rw [ex]; lib_nat, by rw [ey]; lib_nat, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 from Nat.zero_lt_succ 3)
      rw [← h, ex, ey]; lib_nat

variable (k : Nat)

/-- **The Frobenius trace of y² = x³ − x at p = 4k + 5 is ±2u with p = u² + v².** -/
theorem cm_trace (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k + 1) + 1 + 1 + 1) :
    ∃ u v : Nat, u * u + v * v = 2 * (2 * k + 1) + 1 + 1 + 1 ∧
      (sumK Z (fun x => chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (L (2 * k + 1)) = Int.ofNat (2 * u) ∨
       sumK Z (fun x => chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (L (2 * k + 1)) = -Int.ofNat (2 * u)) := by
  match GaussSplit.split_one_mod_four k hpr, exists_nonres (2 * k + 1) hpr with
  | ⟨i, hi⟩, ⟨n, hn0, hn⟩ =>
    have hi0 : i ≠ (ring (2 * (2 * k + 1) + 1 + 1)).zero := fun e => by
      rw [e, DetChain.zero_mul'] at hi
      apply PowerSum.one_ne_zero' (2 * (2 * k + 1) + 1)
      have := congrArg (fun z => (ring (2 * (2 * k + 1) + 1 + 1)).add z (ring (2 * (2 * k + 1) + 1 + 1)).one) hi
      exact (((ring (2 * (2 * k + 1) + 1 + 1)).zero_add (ring (2 * (2 * k + 1) + 1 + 1)).one).symm.trans (this.trans (DetChain.add_neg' (ring (2 * (2 * k + 1) + 1 + 1)) (ring (2 * (2 * k + 1) + 1 + 1)).one)))
    have hchi : chi (2 * k + 1) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) = 1 := by rw [← hi]; exact chi_sq (2 * k + 1) hpr i hi0
    have hM := moment (2 * k + 1) hpr
    have hG := grouped (2 * k + 1) hpr n hn0 hn
    rw [hchi] at hM
    rw [hM] at hG
    -- (P − 1)(A + B − 4P) = 0
    have hz : (P (2 * k + 1) + -1) * (phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one + phi (2 * k + 1) n * phi (2 * k + 1) n + -1 * (4 * P (2 * k + 1))) = 0 := by
      have : (P (2 * k + 1) + -1) * (phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one + phi (2 * k + 1) n * phi (2 * k + 1) n + -1 * (4 * P (2 * k + 1)))
          = (P (2 * k + 1) + -1) * (phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one + phi (2 * k + 1) n * phi (2 * k + 1) n) + -1 * (2 * (P (2 * k + 1) * ((1 + 1) * (P (2 * k + 1) + -1)))) := by
        lib_int
      rw [this, ← hG]; lib_int
    have hP1 : P (2 * k + 1) + -1 ≠ 0 := fun e => by
      have e1 : P (2 * k + 1) = 1 := by
        have : P (2 * k + 1) = (P (2 * k + 1) + -1) + 1 := by lib_int
        rw [this, e]; rfl
      have e2 : Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) = Int.ofNat 1 := e1
      have e3 := Int.ofNat.inj e2
      exact Nat.noConfusion (Nat.succ.inj e3)
    have hAB : phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one + phi (2 * k + 1) n * phi (2 * k + 1) n = 4 * P (2 * k + 1) := by
      cases LibInt.int_noZD _ _ hz with
      | inl h => exact absurd h hP1
      | inr h =>
        have : phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one + phi (2 * k + 1) n * phi (2 * k + 1) n
            = (phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one + phi (2 * k + 1) n * phi (2 * k + 1) n + -1 * (4 * P (2 * k + 1))) + 4 * P (2 * k + 1) := by lib_int
        rw [this, show (phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one + phi (2 * k + 1) n * phi (2 * k + 1) n + -1 * (4 * P (2 * k + 1))) = 0 from h]
        lib_int
    match nat_sq (phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one), nat_sq (phi (2 * k + 1) n) with
    | ⟨a, ha, hsa⟩, ⟨b, hb, _⟩ =>
      rw [ha, hb] at hAB
      have hnat : a * a + b * b = 4 * (2 * (2 * k + 1) + 1 + 1 + 1) := Int.ofNat.inj hAB
      match halves a b _ hnat with
      | ⟨u, v, hau, _, huv⟩ =>
        refine ⟨u, v, huv, ?_⟩
        -- Σ χ(x³ − x) = φ(−1) = χ(i) φ(1)
        have e1 : sumK Z (fun x => chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (L (2 * k + 1)) = phi (2 * k + 1) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) :=
          sumK_ext Z _ _ (fun x => by
            show chi (2 * k + 1) ((ring (2 * (2 * k + 1) + 1 + 1)).add ((ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).mul x x) x) ((ring (2 * (2 * k + 1) + 1 + 1)).neg x)) = chi (2 * k + 1) ((ring (2 * (2 * k + 1) + 1 + 1)).mul x ((ring (2 * (2 * k + 1) + 1 + 1)).add ((ring (2 * (2 * k + 1) + 1 + 1)).mul x x) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one)))
            have : (ring (2 * (2 * k + 1) + 1 + 1)).add ((ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).mul x x) x) ((ring (2 * (2 * k + 1) + 1 + 1)).neg x) = (ring (2 * (2 * k + 1) + 1 + 1)).mul x ((ring (2 * (2 * k + 1) + 1 + 1)).add ((ring (2 * (2 * k + 1) + 1 + 1)).mul x x) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one)) := by lib_ring
            rw [this]) _
        have e2 : phi (2 * k + 1) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) = chi (2 * k + 1) i * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one := by
          rw [← hi, ← phi_scale (2 * k + 1) hpr (ring (2 * (2 * k + 1) + 1 + 1)).one i hi0, (ring (2 * (2 * k + 1) + 1 + 1)).one_mul]
        rw [e1, e2]
        cases chi_cases (2 * k + 1) i with
        | inl h0 => exact absurd h0 (chi_ne_zero (2 * k + 1) i hi0)
        | inr h =>
          cases hsa with
          | inl sa =>
            cases h with
            | inl h1 => left; rw [h1, sa, hau]; lib_int
            | inr h1 => right; rw [h1, sa, hau]; lib_int
          | inr sa =>
            cases h with
            | inl h1 => right; rw [h1, sa, hau]; lib_int
            | inr h1 => left; rw [h1, sa, hau]; lib_int

end CMModular

#print axioms CMModular.nat_sq
#print axioms CMModular.par_sq'
#print axioms CMModular.halves
#print axioms CMModular.cm_trace
