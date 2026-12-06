/-
  lang/FinCast — T43, cycle 99: integer character sums reduced into the field, over every finite field.

    cast_chi_ff     castZ(χ(z)) = z^h                                     (Euler's criterion in FF)
    cast_sum_ff     castZ(Σ_x χ(g(x))) = Σ_x g(x)^h
    castN_quad      in 𝔽_p[√n], m·1 = (m·1, 0)                             (the prime field sits in the first coordinate)
    castZ_quad      castZ z = (castZ z, 0)
  So the Frobenius trace over 𝔽_q reduces mod p to the Hasse sum (FinHasse) — over 𝔽_{p²} as well, whose prime field is 𝔽_p.

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.FinCyclic
import W1.lang.IntCast
import W1.lang.Fq2

namespace FinCast

open FTAChain YMChain FiniteRecChain FinField LibRing LibInt

variable {R : Type} [DecidableEq R] (F : FF R)

theorem cast_chi_ff (z : R) : castZ F.K (chi F z) = Frobenius.pw F.K z F.h := by
  have hpos := FinCyclic.h_pos F
  by_cases hz : z = F.K.zero
  · rw [hz, chi_zero]
    cases hh : F.h with
    | zero => rw [hh] at hpos; exact absurd hpos (Nat.not_succ_le_zero 0)
    | succ r => exact (HasseCM.pw_zero_succ F.K r).symm
  · cases F.euler_pm z hz with
    | inl h =>
      rw [chi_one_of F z hz h, h]
      show F.K.add F.K.one F.K.zero = F.K.one
      exact DetChain.add_zero' F.K _
    | inr h =>
      have h' : Frobenius.pw F.K z F.h ≠ F.K.one := fun e => F.ne_pm (h.symm.trans e)
      rw [chi_neg_of F z hz h', h]
      exact IntCast.castZ_neg_nat F.K 1 |>.trans (by show F.K.neg (F.K.add F.K.one F.K.zero) = _; rw [DetChain.add_zero'])

theorem cast_sum_ff (g : R → R) :
    castZ F.K (sumK intR (fun x => chi F (g x)) F.els) = sumK F.K (fun x => Frobenius.pw F.K (g x) F.h) F.els := by
  rw [IntCast.castZ_sum]
  exact sumK_ext F.K _ _ (fun x => cast_chi_ff F (g x)) _

section Quad
variable {S : Type} (K : DetChain.CRing S) (n : S)

theorem castN_quad : ∀ m, castN (Quad.quad K n) m = (castN K m, K.zero)
  | 0 => rfl
  | m + 1 => by
    show (Quad.quad K n).add (Quad.quad K n).one (castN (Quad.quad K n) m) = (K.add K.one (castN K m), K.zero)
    rw [castN_quad m]
    apply Prod.ext
    · rfl
    · show K.add K.zero K.zero = K.zero; exact K.zero_add _

theorem castZ_quad (z : Int) : castZ (Quad.quad K n) z = (castZ K z, K.zero) := by
  rw [IntCast.castZ_repr, IntCast.castZ_repr K z, castN_quad, castN_quad]
  apply Prod.ext
  · rfl
  · show K.add K.zero (K.neg K.zero) = K.zero; lib_ring

end Quad

end FinCast

#print axioms FinCast.cast_chi_ff
#print axioms FinCast.cast_sum_ff
#print axioms FinCast.castN_quad
#print axioms FinCast.castZ_quad
