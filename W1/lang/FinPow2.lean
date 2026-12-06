/-
  lang/FinPow2 — T43, cycle 173: FinPow with |F| = p^N as hypothesis, and the quadratic step keeps all hypotheses.

    fin_pow'      as FinPow.fin_pow with 2h + 1 = p^(N+1) in place of h = rep (2k+2) (N+1)
    nsm_quadG     n·(a, b) = (n·a, n·b) in F[√n]
    quad_char, quad_cast, quad_size     F[√n] has characteristic p, ker(ℤ → F[√n]) = pℤ, |F[√n]| = |F|²
  So the tower 𝔽_p ⊂ 𝔽_{p²} ⊂ 𝔽_{p⁴} ⊂ … satisfies fin_pow' at every level.

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.FinPow
import W1.lang.FieldTower
import W1.lang.CubeHasse3

namespace FinPow2

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor LucasIter
open LibRing (castZ castN)

theorem ipow_add (P : Int) (a : Nat) : ∀ b, ipow P (a + b) = ipow P a * ipow P b
  | 0 => by show ipow P a = ipow P a * 1; lib_int
  | b + 1 => by
    show ipow P (a + b) * P = ipow P a * (ipow P b * P)
    rw [ipow_add P a b]; lib_int

variable {R : Type} [DecidableEq R]

theorem fin_pow' (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * k + 1) + 1 + 1 + 1)) (F : FinField.FF R)
    (hchar : nsm F.K (2 * (2 * k + 1) + 1 + 1 + 1) F.K.one = F.K.zero)
    (hcast : ∀ z : Int, castZ F.K z = F.K.zero → ∃ w, z = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) * w)
    (N : Nat) (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1)) (N + 1))
    (key : R → Nat) (hkey : ∀ x y, key x = key y → x = y) (i : R) (hi : F.K.mul i i = F.K.neg F.K.one) :
    ∃ a b : Int, a * a + b * b = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) ∧ Primary ⟨a, b⟩ ∧ -(sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1))) = 2 * a ∧
      -(sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els) = 2 * (gpow ⟨a, b⟩ (N + 1)).re := by
  have hh : F.h = rep (2 * (2 * k + 1) + 1 + 1 + 1) (2 * k + 2) (N + 1) := by
    apply CubeHasse3.two_cancel
    apply Int.ofNat.inj
    rw [hq, FinPow.P_eq k, ← FinPow.rep_pow k (N + 1)]
  exact FinPow.fin_pow k hpr F hchar hcast N hh key hkey i hi

section Step
variable {S : Type} (K : DetChain.CRing S) (n : S)

theorem nsm_quadG (a b : S) : ∀ m, nsm (Quad.quad K n) m (a, b) = (nsm K m a, nsm K m b)
  | 0 => rfl
  | m + 1 => by
    show (Quad.quad K n).add (nsm (Quad.quad K n) m (a, b)) (a, b) = _
    rw [nsm_quadG a b m]; rfl

theorem nsm_zeroG : ∀ m, nsm K m K.zero = K.zero
  | 0 => rfl
  | m + 1 => by show K.add (nsm K m K.zero) K.zero = K.zero; rw [nsm_zeroG m]; exact K.zero_add _

end Step

theorem quad_char (F : FinField.FF R) (n : R) (j : Nat) (hj : F.h = j + 1) (hn0 : n ≠ F.K.zero)
    (hnr : Frobenius.pw F.K n F.h ≠ F.K.one) (P : Nat) (hchar : nsm F.K P F.K.one = F.K.zero) :
    nsm (QuadExt.quadExt F n j hj hn0 hnr).K P (QuadExt.quadExt F n j hj hn0 hnr).K.one = (QuadExt.quadExt F n j hj hn0 hnr).K.zero := by
  show nsm (Quad.quad F.K n) P (F.K.one, F.K.zero) = (F.K.zero, F.K.zero)
  rw [nsm_quadG, hchar, nsm_zeroG]

theorem quad_cast (F : FinField.FF R) (n : R) (j : Nat) (hj : F.h = j + 1) (hn0 : n ≠ F.K.zero)
    (hnr : Frobenius.pw F.K n F.h ≠ F.K.one) (P : Nat)
    (hcast : ∀ z : Int, castZ F.K z = F.K.zero → ∃ w, z = Int.ofNat P * w) :
    ∀ z : Int, castZ (QuadExt.quadExt F n j hj hn0 hnr).K z = (QuadExt.quadExt F n j hj hn0 hnr).K.zero → ∃ w, z = Int.ofNat P * w :=
  fun z h => hcast z (by
    have h1 := congrArg Prod.fst h
    rw [show castZ (QuadExt.quadExt F n j hj hn0 hnr).K z = castZ (Quad.quad F.K n) z from rfl, FinCast.castZ_quad] at h1
    exact h1)

theorem quad_size (F : FinField.FF R) (n : R) (j : Nat) (hj : F.h = j + 1) (hn0 : n ≠ F.K.zero)
    (hnr : Frobenius.pw F.K n F.h ≠ F.K.one) (P : Int) (N : Nat) (hq : Int.ofNat (2 * F.h + 1) = ipow P N) :
    Int.ofNat (2 * (QuadExt.quadExt F n j hj hn0 hnr).h + 1) = ipow P (N + N) := by
  rw [ipow_add, ← hq, hj]
  show Int.ofNat (2 * ((2 * j * j + 6 * j + 3) + 1) + 1) = Int.ofNat ((2 * (j + 1) + 1) * (2 * (j + 1) + 1))
  rw [FieldTower.order_sq]

end FinPow2

#print axioms FinPow2.ipow_add
#print axioms FinPow2.fin_pow'
#print axioms FinPow2.nsm_quadG
#print axioms FinPow2.nsm_zeroG
#print axioms FinPow2.quad_char
#print axioms FinPow2.quad_cast
#print axioms FinPow2.quad_size
