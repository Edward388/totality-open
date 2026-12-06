/-
  lang/FermatHecke — T47/T50, cycle 618: **27a (the Fermat cubic x³ + y³ = z³) at every prime p ≡ 1 (mod 3): a_p = c(p)**,
  where c(n) = Σ_{α ∈ ℤ[ω], α ≡ 1 (mod 3), N(α) = n} α is the theta series of the Hecke character α ↦ α of ℚ(√−3) (HeckeMult3).

  p = 6n + 7, χ the cubic character, J = J(χ, χ) (JacobiNorm: N(J) = p; JacobiPrimary: J ≡ −1 mod 3). π := −J is primary of norm p,
  so c(p) = π + π̄ (HeckePrime3.cw3_pk' at k = 1) = J̄-trace with sign: c(p) = −(2a − b) for J = a + bω. FermatCubic.fermat_hasse:
      #{x³ + y³ = 1}(𝔽_p) = p − 2 + (2a − b) = p − 2 − c(p),
  and with the three points at infinity, #{x³ + y³ = z³}(ℙ²(𝔽_p)) = p + 1 − c(p).
    neg_prim, tg_one, cp_eq, fermat_hecke
  With HeckeMult3 (c multiplicative) and HeckePrime3 (Hecke recursion at p^k) this gives the Hecke side of 27a at every split prime.
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.HeckePrime3
import W1.lang.FermatCubic
import W1.lang.CubicTwo

namespace FermatHecke

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar JacobiSum JacobiNorm EisEuclid EisPrim EisPrime3 HeckeMult3
open LibRing (castZ castN)

variable (n : Nat)

theorem tg_one {R : Type} (K : CRing R) (A B : R) : HeckePrime.Tg K A B 1 = K.add A B := by
  rw [HeckePrime.Tg_succ]
  show K.add (K.mul A (K.add (K.mul K.one K.one) K.zero)) (K.mul K.one B) = K.add A B
  lib_ring

/-- −J is primary of norm p. -/
theorem neg_prim (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1))
    (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) :
    Prim3 (-(J n w).1, -(J n w).2) ∧ nrm (-(J n w).1, -(J n w).2) = 6 * n + 5 + 1 + 1 := by
  have hp := JacobiPrimary.jacobi_primary n hpr w hw1 hw3
  have h1 : castZ (ring 2) ((J n w).1 + 1) = (ring 2).zero := by
    rw [IntCast.castZ_add, hp.1, show castZ (ring 2) 1 = (ring 2).one from add_zero' (ring 2) (ring 2).one]; lib_ring
  obtain ⟨u, hu⟩ := CubicTwo.cast_zero_gen 2 _ h1
  obtain ⟨v, hv⟩ := CubicTwo.cast_zero_gen 2 _ hp.2
  refine ⟨⟨-u, -v, ?_, ?_⟩, ?_⟩
  · show -(J n w).1 = 3 * -u + 1
    have e : (J n w).1 + 1 = 3 * u := hu
    calc -(J n w).1 = -((J n w).1 + 1) + 1 := by lib_int
      _ = _ := by rw [e]; lib_int
  · show -(J n w).2 = 3 * -v
    have e : (J n w).2 = 3 * v := hv
    rw [e]; lib_int
  · apply Int.ofNat.inj
    rw [nrm_cast, ← jacobi_norm n hpr w hw1 hw3]
    show -(J n w).1 * -(J n w).1 + -(-(J n w).1 * -(J n w).2) + -(J n w).2 * -(J n w).2 = _
    lib_int

/-- **c(p) = −(2a − b)** for J = a + bω. -/
theorem cp_eq (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1))
    (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) :
    cw3 (fun z => z) (6 * n + 5 + 1 + 1) = (-(2 * (J n w).1 - (J n w).2), 0) := by
  have np := neg_prim n hpr w hw1 hw3
  have h := HeckePrime3.cw3_pk' (6 * n + 5) (fun z => z) (fun _ _ => rfl) rfl hpr _ np.2 np.1 1
  rw [show (6 * n + 5 + 1 + 1) ^ 1 = 6 * n + 5 + 1 + 1 from Nat.one_mul _, tg_one] at h
  rw [h]
  apply Prod.ext
  · show -(J n w).1 + (-(J n w).1 + -(-(J n w).2)) = -(2 * (J n w).1 - (J n w).2); lib_int
  · show -(J n w).2 + -(-(J n w).2) = 0; lib_int

/-- **#{x³ + y³ = 1}(𝔽_p) = p − 2 − c(p)**, i.e. the projective Fermat cubic (27a) has p + 1 − c(p) points. -/
theorem fermat_hecke (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1))
    (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) :
    (FermatCubic.Fc n).1 + 3 = Int.ofNat (6 * n + 5 + 1 + 1) + 1 - (cw3 (fun z => z) (6 * n + 5 + 1 + 1)).1 ∧
      (cw3 (fun z => z) (6 * n + 5 + 1 + 1)).2 = 0 := by
  rw [cp_eq n hpr w hw1 hw3]
  refine ⟨?_, rfl⟩
  rw [(FermatCubic.fermat_hasse n hpr w hw1 hw3).1]
  show _ = Int.ofNat (6 * n + 5 + 1 + 1) + 1 - -(2 * (J n w).1 - (J n w).2)
  lib_int

end FermatHecke

#print axioms FermatHecke.tg_one
#print axioms FermatHecke.neg_prim
#print axioms FermatHecke.cp_eq
#print axioms FermatHecke.fermat_hecke
