/-
  lang/CubicFrob — T43, cycle 144: Frobenius on 𝔽_p[t]/(t³ − c), p = J + 2 = 3m + 1: x^p = a + ω b t + ω² d t², ω = c^m.

    nsm_cubic, char_cubic     p · 1 = 0 in the cubic ring
    pw_embed3, scal_mul       scalars embedded as (a, 0, 0)
    t_pow                     t^(3m) = c^m, t^(3m+1) = c^m t
    frob3                     (a + bt + dt²)^p = a + ωbt + ω²dt²       (Frobenius.frob_add twice, Fermat on 𝔽_p)
  The automorphism σ that the norm and the inverse of the next cycle are built from.

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.Cubic
import W1.lang.QuadFrob

namespace CubicFrob

open FTAChain ZMod Frobenius

variable (J : Nat) (c : Zp (J + 1))

theorem nsm_cubic (x : Zp (J + 1) × Zp (J + 1) × Zp (J + 1)) : ∀ k,
    nsm (Cubic.cubic (ring (J + 1)) c) k x = (nsm (ring (J + 1)) k x.1, nsm (ring (J + 1)) k x.2.1, nsm (ring (J + 1)) k x.2.2)
  | 0 => rfl
  | k + 1 => by
    show (Cubic.cubic (ring (J + 1)) c).add (nsm (Cubic.cubic (ring (J + 1)) c) k x) x = _
    rw [nsm_cubic x k]; rfl

theorem char_cubic : nsm (Cubic.cubic (ring (J + 1)) c) (J + 1 + 1) (Cubic.cubic (ring (J + 1)) c).one = (Cubic.cubic (ring (J + 1)) c).zero := by
  show nsm (Cubic.cubic (ring (J + 1)) c) (J + 1 + 1) ((ring (J + 1)).one, (ring (J + 1)).zero, (ring (J + 1)).zero) = ((ring (J + 1)).zero, (ring (J + 1)).zero, (ring (J + 1)).zero)
  rw [nsm_cubic]
  show (nsm (ring (J + 1)) (J + 1 + 1) (ring (J + 1)).one, nsm (ring (J + 1)) (J + 1 + 1) (ring (J + 1)).zero, nsm (ring (J + 1)) (J + 1 + 1) (ring (J + 1)).zero) = _
  rw [char_p, QuadFrob.nsm_zero']

theorem scal_mul (s : Zp (J + 1)) (x : Zp (J + 1) × Zp (J + 1) × Zp (J + 1)) :
    (Cubic.cubic (ring (J + 1)) c).mul (s, (ring (J + 1)).zero, (ring (J + 1)).zero) x = ((ring (J + 1)).mul s x.1, (ring (J + 1)).mul s x.2.1, (ring (J + 1)).mul s x.2.2) := by
  apply Prod.ext
  · show (ring (J + 1)).add ((ring (J + 1)).mul s x.1) ((ring (J + 1)).mul c ((ring (J + 1)).add ((ring (J + 1)).mul (ring (J + 1)).zero x.2.2) ((ring (J + 1)).mul (ring (J + 1)).zero x.2.1))) = (ring (J + 1)).mul s x.1; lib_ring
  · apply Prod.ext
    · show (ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul s x.2.1) ((ring (J + 1)).mul (ring (J + 1)).zero x.1)) ((ring (J + 1)).mul c ((ring (J + 1)).mul (ring (J + 1)).zero x.2.2)) = (ring (J + 1)).mul s x.2.1; lib_ring
    · show (ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul s x.2.2) ((ring (J + 1)).mul (ring (J + 1)).zero x.2.1)) ((ring (J + 1)).mul (ring (J + 1)).zero x.1) = (ring (J + 1)).mul s x.2.2; lib_ring

theorem pw_embed3 (a : Zp (J + 1)) : ∀ k, pw (Cubic.cubic (ring (J + 1)) c) (a, (ring (J + 1)).zero, (ring (J + 1)).zero) k = (pw (ring (J + 1)) a k, (ring (J + 1)).zero, (ring (J + 1)).zero)
  | 0 => rfl
  | k + 1 => by
    show (Cubic.cubic (ring (J + 1)) c).mul (pw (Cubic.cubic (ring (J + 1)) c) (a, (ring (J + 1)).zero, (ring (J + 1)).zero) k) (a, (ring (J + 1)).zero, (ring (J + 1)).zero) = _
    rw [pw_embed3 a k, scal_mul]
    show (((ring (J + 1)).mul (pw (ring (J + 1)) a k) a), (ring (J + 1)).mul (pw (ring (J + 1)) a k) (ring (J + 1)).zero, (ring (J + 1)).mul (pw (ring (J + 1)) a k) (ring (J + 1)).zero) = _
    rw [DetChain.mul_zero]; rfl

def tt : Zp (J + 1) × Zp (J + 1) × Zp (J + 1) := ((ring (J + 1)).zero, (ring (J + 1)).one, (ring (J + 1)).zero)

theorem tmul (x : Zp (J + 1) × Zp (J + 1) × Zp (J + 1)) :
    (Cubic.cubic (ring (J + 1)) c).mul (tt J) x = ((ring (J + 1)).mul c x.2.2, x.1, x.2.1) := by
  apply Prod.ext
  · show (ring (J + 1)).add ((ring (J + 1)).mul (ring (J + 1)).zero x.1) ((ring (J + 1)).mul c ((ring (J + 1)).add ((ring (J + 1)).mul (ring (J + 1)).one x.2.2) ((ring (J + 1)).mul (ring (J + 1)).zero x.2.1))) = (ring (J + 1)).mul c x.2.2; lib_ring
  · apply Prod.ext
    · show (ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul (ring (J + 1)).zero x.2.1) ((ring (J + 1)).mul (ring (J + 1)).one x.1)) ((ring (J + 1)).mul c ((ring (J + 1)).mul (ring (J + 1)).zero x.2.2)) = x.1; lib_ring
    · show (ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul (ring (J + 1)).zero x.2.2) ((ring (J + 1)).mul (ring (J + 1)).one x.2.1)) ((ring (J + 1)).mul (ring (J + 1)).zero x.1) = x.2.1; lib_ring

theorem pw_t_succ (k : Nat) : pw (Cubic.cubic (ring (J + 1)) c) (tt J) (k + 1) = (Cubic.cubic (ring (J + 1)) c).mul (tt J) (pw (Cubic.cubic (ring (J + 1)) c) (tt J) k) := (Cubic.cubic (ring (J + 1)) c).mul_comm _ _

theorem t_cube : pw (Cubic.cubic (ring (J + 1)) c) (tt J) 3 = (c, (ring (J + 1)).zero, (ring (J + 1)).zero) := by
  rw [pw_t_succ, pw_t_succ, pw_t_succ, show pw (Cubic.cubic (ring (J + 1)) c) (tt J) 0 = ((ring (J + 1)).one, (ring (J + 1)).zero, (ring (J + 1)).zero) from rfl, tmul, tmul, tmul]
  apply Prod.ext
  · show (ring (J + 1)).mul c (ring (J + 1)).one = c; rw [(ring (J + 1)).mul_comm, (ring (J + 1)).one_mul]
  · apply Prod.ext
    · show (ring (J + 1)).mul c (ring (J + 1)).zero = (ring (J + 1)).zero; exact DetChain.mul_zero (ring (J + 1)) c
    · show (ring (J + 1)).mul c (ring (J + 1)).zero = (ring (J + 1)).zero; exact DetChain.mul_zero (ring (J + 1)) c


theorem t_pow (m : Nat) : Frobenius.pw (Cubic.cubic (ring (J + 1)) c) (tt J) (3 * m) = (Frobenius.pw (ring (J + 1)) c m, (ring (J + 1)).zero, (ring (J + 1)).zero) := by
  rw [← TwoPower.pwpow, t_cube, pw_embed3]

theorem t_pow1 (m : Nat) : Frobenius.pw (Cubic.cubic (ring (J + 1)) c) (tt J) (3 * m + 1) = ((ring (J + 1)).zero, Frobenius.pw (ring (J + 1)) c m, (ring (J + 1)).zero) := by
  rw [pw_t_succ, t_pow, tmul]
  apply Prod.ext
  · show (ring (J + 1)).mul c (ring (J + 1)).zero = (ring (J + 1)).zero; exact DetChain.mul_zero (ring (J + 1)) c
  · rfl

/-- x = a + b t + d t². -/
theorem decomp (x : Zp (J + 1) × Zp (J + 1) × Zp (J + 1)) :
    x = (Cubic.cubic (ring (J + 1)) c).add (x.1, (ring (J + 1)).zero, (ring (J + 1)).zero) ((Cubic.cubic (ring (J + 1)) c).add ((Cubic.cubic (ring (J + 1)) c).mul (x.2.1, (ring (J + 1)).zero, (ring (J + 1)).zero) (tt J))
      ((Cubic.cubic (ring (J + 1)) c).mul (x.2.2, (ring (J + 1)).zero, (ring (J + 1)).zero) ((Cubic.cubic (ring (J + 1)) c).mul (tt J) (tt J)))) := by
  apply Prod.ext
  · show x.1 = (ring (J + 1)).add (x.1) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul (x.2.1) ((ring (J + 1)).zero)) ((ring (J + 1)).mul c ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).one))))) ((ring (J + 1)).add ((ring (J + 1)).mul (x.2.2) ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)) ((ring (J + 1)).mul c ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).one) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).one)))))) ((ring (J + 1)).mul c ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((ring (J + 1)).one) ((ring (J + 1)).one))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).one)) ((ring (J + 1)).mul ((ring (J + 1)).one) ((ring (J + 1)).zero))) ((ring (J + 1)).mul c ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero))))))))); lib_ring
  · apply Prod.ext
    · show x.2.1 = (ring (J + 1)).add ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul (x.2.1) ((ring (J + 1)).one)) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero))) ((ring (J + 1)).mul c ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)))) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul (x.2.2) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).one)) ((ring (J + 1)).mul ((ring (J + 1)).one) ((ring (J + 1)).zero))) ((ring (J + 1)).mul c ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero))))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)) ((ring (J + 1)).mul c ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).one) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).one))))))) ((ring (J + 1)).mul c ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((ring (J + 1)).one) ((ring (J + 1)).one))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero))))))); lib_ring
    · show x.2.2 = (ring (J + 1)).add ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul (x.2.1) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).one))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero))) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul (x.2.2) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((ring (J + 1)).one) ((ring (J + 1)).one))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).one)) ((ring (J + 1)).mul ((ring (J + 1)).one) ((ring (J + 1)).zero))) ((ring (J + 1)).mul c ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)))))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)) ((ring (J + 1)).mul c ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).one) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).one)))))))); lib_ring

/-- **Frobenius: (a + bt + dt²)^p = a + ωbt + ω²dt², ω = c^m, p = 3m + 1.** -/
theorem frob3 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (m : Nat) (hJ : J + 1 = 3 * m)
    (x : Zp (J + 1) × Zp (J + 1) × Zp (J + 1)) :
    Frobenius.pw (Cubic.cubic (ring (J + 1)) c) x (J + 1 + 1) = (x.1, (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) x.2.1, (ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m)) x.2.2) := by
  have hc := char_cubic J c
  conv => lhs; rw [decomp J c x]
  rw [Frobenius.frob_add (Cubic.cubic (ring (J + 1)) c) J hpr hc, Frobenius.frob_add (Cubic.cubic (ring (J + 1)) c) J hpr hc, Frobenius.pw_mul, Frobenius.pw_mul, Frobenius.pw_mul,
    pw_embed3, pw_embed3, pw_embed3, ZMod.fermat J hpr, ZMod.fermat J hpr, ZMod.fermat J hpr,
    show J + 1 + 1 = 3 * m + 1 by rw [hJ], t_pow1]
  apply Prod.ext
  · show (ring (J + 1)).add (x.1) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul (x.2.1) ((ring (J + 1)).zero)) ((ring (J + 1)).mul c ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((Frobenius.pw (ring (J + 1)) c m)))))) ((ring (J + 1)).add ((ring (J + 1)).mul (x.2.2) ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)) ((ring (J + 1)).mul c ((ring (J + 1)).add ((ring (J + 1)).mul ((Frobenius.pw (ring (J + 1)) c m)) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((Frobenius.pw (ring (J + 1)) c m))))))) ((ring (J + 1)).mul c ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((Frobenius.pw (ring (J + 1)) c m)) ((Frobenius.pw (ring (J + 1)) c m)))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((Frobenius.pw (ring (J + 1)) c m))) ((ring (J + 1)).mul ((Frobenius.pw (ring (J + 1)) c m)) ((ring (J + 1)).zero))) ((ring (J + 1)).mul c ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero))))))))) = x.1; lib_ring
  · apply Prod.ext
    · show (ring (J + 1)).add ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul (x.2.1) ((Frobenius.pw (ring (J + 1)) c m))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero))) ((ring (J + 1)).mul c ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)))) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul (x.2.2) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((Frobenius.pw (ring (J + 1)) c m))) ((ring (J + 1)).mul ((Frobenius.pw (ring (J + 1)) c m)) ((ring (J + 1)).zero))) ((ring (J + 1)).mul c ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero))))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)) ((ring (J + 1)).mul c ((ring (J + 1)).add ((ring (J + 1)).mul ((Frobenius.pw (ring (J + 1)) c m)) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((Frobenius.pw (ring (J + 1)) c m)))))))) ((ring (J + 1)).mul c ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((Frobenius.pw (ring (J + 1)) c m)) ((Frobenius.pw (ring (J + 1)) c m)))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero))))))) = (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) x.2.1; lib_ring
    · show (ring (J + 1)).add ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul (x.2.1) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((Frobenius.pw (ring (J + 1)) c m)))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero))) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul (x.2.2) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((Frobenius.pw (ring (J + 1)) c m)) ((Frobenius.pw (ring (J + 1)) c m)))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((Frobenius.pw (ring (J + 1)) c m))) ((ring (J + 1)).mul ((Frobenius.pw (ring (J + 1)) c m)) ((ring (J + 1)).zero))) ((ring (J + 1)).mul c ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)))))) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).zero) ((ring (J + 1)).zero)) ((ring (J + 1)).mul c ((ring (J + 1)).add ((ring (J + 1)).mul ((Frobenius.pw (ring (J + 1)) c m)) ((ring (J + 1)).zero)) ((ring (J + 1)).mul ((ring (J + 1)).zero) ((Frobenius.pw (ring (J + 1)) c m))))))))) = (ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) c m) (Frobenius.pw (ring (J + 1)) c m)) x.2.2; lib_ring

end CubicFrob

#print axioms CubicFrob.nsm_cubic
#print axioms CubicFrob.char_cubic
#print axioms CubicFrob.scal_mul
#print axioms CubicFrob.pw_embed3
#print axioms CubicFrob.tt
#print axioms CubicFrob.tmul
#print axioms CubicFrob.pw_t_succ
#print axioms CubicFrob.t_cube
#print axioms CubicFrob.t_pow
#print axioms CubicFrob.t_pow1
#print axioms CubicFrob.decomp
#print axioms CubicFrob.frob3
