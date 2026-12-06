/-
  lang/SignCM3 — T43, cycle 58: a_p(y² = x³ − x) = 2 Re π for the primary π above p (the exact sign).

  p = 4k + 5. Since i³ − i = −2i = (1 − i)², I(i) = 1, so (SignCM2.sign_mod8)
    S_mod8        Σ_x χ(x³ − x) = 2 − 4k + 8 H₂      (≡ 7 − p mod 8; equivalently 8 | #E(𝔽_p))
  With CMModular (Σ = ±2u, u² + v² = p):
    ap_primary    ∃ a b ∈ ℤ, a² + b² = p, a + b i primary (b even, a + b ≡ 1 mod 4), and −Σ_x χ(x³ − x) = 2a,
  i.e. a_p = ψ(π) + ψ(π̄) for the Hecke character ψ(π) = π on primary π (GaussInt) — the CM newform of y² = x³ − x
  and the Hecke character of ℚ(i) have the same Frobenius traces at every split prime, sign included.

  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.SignCM2
import W1.lang.GaussInt
import W1.lang.CubicTrace

namespace SignCM3

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum JacobMoment SignCM SignCM2
open Pairing (ltI eqI)

variable (m : Nat)

theorem I_i_one (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (i : Zp (2 * m + 1 + 1))
    (hi : (ring (2 * m + 1 + 1)).mul i i = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) : I m i = 1 := by
  have e : f m i = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg i)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg i)) := by
    have id : f m i = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg i)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg i)))
        ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add i ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i i) (ring (2 * m + 1 + 1)).one)) := by
      unfold f; show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i i) i) ((ring (2 * m + 1 + 1)).neg i) = _; lib_ring
    rw [id, hi, DetChain.add_neg' (ring (2 * m + 1 + 1)) (ring (2 * m + 1 + 1)).one, DetChain.mul_zero, DetChain.add_zero']
  have h1 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg i) ≠ (ring (2 * m + 1 + 1)).zero := fun h => by
    have := Eisen.eq_of_sub_zero (2 * m + 1) _ _ h
    rw [← this, (ring (2 * m + 1 + 1)).one_mul] at hi
    exact ne_pm m hi.symm
  unfold I
  rw [e, chi_sq m hpr _ h1, ite_pos' _ _ rfl]

theorem odd_sq (e : Int) : (2 * e + 1) * (2 * e + 1) = 4 * (e * e + e) + 1 := by lib_int

theorem not_odd_mult4 (x y : Int) (h : 4 * x + 1 = 4 * y) : False :=
  GaussInt.int_odd_ne_even (2 * x) (2 * y) (by rw [show 2 * (2 * x) + 1 = 4 * x + 1 by lib_int, h]; lib_int)

theorem cancel4 (x y : Int) (h : 4 * x = 4 * y) : x = y :=
  CubicTrace.cancel_N 4 (fun e => Nat.noConfusion e) x y h

/-- **a_p = 2 Re π for the primary π** (p = 4k + 5). -/
theorem ap_primary (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k + 1) + 1 + 1 + 1) :
    ∃ a b : Int, a * a + b * b = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) ∧ GaussInt.Primary ⟨a, b⟩ ∧
      -sumK Z (fun x => chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (L (2 * k + 1)) = 2 * a := by
  match GaussSplit.split_one_mod_four k hpr, CMModular.cm_trace k hpr with
  | ⟨i, hi⟩, ⟨u, v, huv, hS⟩ =>
    have hM := SignCM2.sign_mod8 (2 * k + 1) hpr i hi
    rw [I_i_one (2 * k + 1) hpr i hi] at hM
    have hP : P (2 * k + 1) = 4 * Int.ofNat k + 5 := by
      show Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) = _
      rw [show 2 * (2 * k + 1) + 1 + 1 + 1 = k + k + k + k + 5 by lib_nat]
      show Int.ofNat k + Int.ofNat k + Int.ofNat k + Int.ofNat k + 5 = _
      lib_int
    rw [hP] at hM
    have hS' : sumK Z (fun x => chi (2 * k + 1) (f (2 * k + 1) x)) (L (2 * k + 1)) = sumK Z (fun x => chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (L (2 * k + 1)) := rfl
    rw [hS'] at hM
    generalize hH : sumK Z (fun x => ltI (2 * (2 * k + 1) + 1) x (rho (2 * k + 1) x) * J (2 * k + 1) x) (L (2 * k + 1)) = H2 at hM
    generalize hSS : sumK Z (fun x => chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (L (2 * k + 1)) = S at hM hS ⊢
    -- s = S/2 = 1 − 2k + 4 H₂, and s = ±u
    have hs : S = 2 * (1 + -2 * Int.ofNat k + 4 * H2) := by rw [hM]; lib_int
    have hu : Int.ofNat u = 1 + -2 * Int.ofNat k + 4 * H2 ∨ Int.ofNat u = -(1 + -2 * Int.ofNat k + 4 * H2) := by
      cases hS with
      | inl e =>
        left; apply CubicTrace.cancel_N 2 (fun e => Nat.noConfusion e)
        show (2 : Int) * Int.ofNat u = 2 * _
        rw [← hs]; exact e.symm
      | inr e =>
        right; apply CubicTrace.cancel_N 2 (fun e => Nat.noConfusion e)
        show (2 : Int) * Int.ofNat u = 2 * _
        rw [show (2 : Int) * -(1 + -2 * Int.ofNat k + 4 * H2) = -(2 * (1 + -2 * Int.ofNat k + 4 * H2)) by lib_int, ← hs, e]
        show (2 : Int) * Int.ofNat u = -(-Int.ofNat (2 * u))
        show (2 : Int) * Int.ofNat u = -(-(2 * Int.ofNat u))
        lib_int
    -- u² = 4(e² + e) + 1 with e = −k + 2H₂ (or its negative's partner)
    have hu2 : Int.ofNat u * Int.ofNat u = 4 * ((-Int.ofNat k + 2 * H2) * (-Int.ofNat k + 2 * H2) + (-Int.ofNat k + 2 * H2)) + 1 := by
      cases hu with
      | inl e => rw [e]; lib_int
      | inr e => rw [e]; lib_int
    have hp : Int.ofNat u * Int.ofNat u + Int.ofNat v * Int.ofNat v = 4 * Int.ofNat k + 5 := by
      show Int.ofNat (u * u + v * v) = _
      rw [huv, show 2 * (2 * k + 1) + 1 + 1 + 1 = k + k + k + k + 5 by lib_nat]
      show Int.ofNat k + Int.ofNat k + Int.ofNat k + Int.ofNat k + 5 = _
      lib_int
    generalize he : -Int.ofNat k + 2 * H2 = e at hu2
    -- v is even
    have hv2 : Int.ofNat v * Int.ofNat v = 4 * (Int.ofNat k + 1 + -1 * (e * e + e)) := by
      have : Int.ofNat v * Int.ofNat v = (Int.ofNat u * Int.ofNat u + Int.ofNat v * Int.ofNat v) + -1 * (Int.ofNat u * Int.ofNat u) := by lib_int
      rw [this, hp, hu2]; lib_int
    match GaussInt.int_even_odd (Int.ofNat v) with
    | Or.inr ⟨c, hc⟩ =>
      exfalso
      rw [hc, odd_sq] at hv2
      exact not_odd_mult4 _ _ hv2
    | Or.inl ⟨c, hc⟩ =>
      rw [hc] at hv2
      have hcc : c * c = Int.ofNat k + 1 + -1 * (e * e + e) := cancel4 _ _ (by rw [← hv2]; lib_int)
      refine ⟨-(1 + -2 * Int.ofNat k + 4 * H2), Int.ofNat v, ?_, ⟨⟨c, hc⟩, ?_⟩, ?_⟩
      · rw [show -(1 + -2 * Int.ofNat k + 4 * H2) * -(1 + -2 * Int.ofNat k + 4 * H2) = Int.ofNat u * Int.ofNat u by
          cases hu with
          | inl e' => rw [e']; lib_int
          | inr e' => rw [e']]
        rw [hp]
        show _ = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1)
        rw [show 2 * (2 * k + 1) + 1 + 1 + 1 = k + k + k + k + 5 by lib_nat]
        show _ = Int.ofNat k + Int.ofNat k + Int.ofNat k + Int.ofNat k + 5
        lib_int
      · -- a + b − 1 = 2(k − 1 + c − 2H₂); parity of c is that of k + 1
        show ∃ q, -(1 + -2 * Int.ofNat k + 4 * H2) + Int.ofNat v - 1 = 4 * q
        rw [hc]
        match GaussInt.int_even_odd e, GaussInt.int_even_odd c with
        | Or.inl ⟨f0, hf⟩, Or.inl ⟨d, hd⟩ =>
          refine ⟨2 * d * d + 2 * f0 * f0 + f0 + d + -1 + -1 * H2, ?_⟩
          have hk : Int.ofNat k = c * c + -1 + (e * e + e) := by rw [hcc]; lib_int
          rw [hk, hf, hd]; lib_int
        | Or.inl ⟨f0, hf⟩, Or.inr ⟨d, hd⟩ =>
          refine ⟨2 * d * d + 2 * d + 2 * f0 * f0 + f0 + d + -1 * H2, ?_⟩
          have hk : Int.ofNat k = c * c + -1 + (e * e + e) := by rw [hcc]; lib_int
          rw [hk, hf, hd]; lib_int
        | Or.inr ⟨f0, hf⟩, Or.inl ⟨d, hd⟩ =>
          refine ⟨2 * d * d + d + 2 * f0 * f0 + 3 * f0 + -1 * H2, ?_⟩
          have hk : Int.ofNat k = c * c + -1 + (e * e + e) := by rw [hcc]; lib_int
          rw [hk, hf, hd]; lib_int
        | Or.inr ⟨f0, hf⟩, Or.inr ⟨d, hd⟩ =>
          refine ⟨2 * d * d + 2 * d + 2 * f0 * f0 + 3 * f0 + 1 + d + -1 * H2, ?_⟩
          have hk : Int.ofNat k = c * c + -1 + (e * e + e) := by rw [hcc]; lib_int
          rw [hk, hf, hd]; lib_int
      · rw [hs]; lib_int

end SignCM3

#print axioms SignCM3.I_i_one
#print axioms SignCM3.odd_sq
#print axioms SignCM3.not_odd_mult4
#print axioms SignCM3.cancel4
#print axioms SignCM3.ap_primary
