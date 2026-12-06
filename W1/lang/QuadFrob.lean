/-
  lang/QuadFrob — T43, cycle 64: Frobenius of 𝔽_{p²} = 𝔽_p[√n] is conjugation, and 𝔽_p[√n] is a field.

  p = J + 2, K = ℤ/p, n a non-residue (n^((p−1)/2) = −1), F = quad K n.
    nsm_quad, char_quad   p · 1 = 0 in F
    pw_embed              (a, 0)^k = (a^k, 0)
    frob_conj             (a + b√n)^p = a − b√n                      (Frobenius.frob_add, Fermat, Quad.frob_sqrt)
    norm_ne_zero          (a, b) ≠ 0 ⇒ a² − n b² ≠ 0                 (n not a square)
    quad_inv              (a, b) ≠ 0 ⇒ (a, b) · (ā / N) = 1
  So 𝔽_p[√n] is a field with p² elements whose Frobenius is the conjugation — the unramified quadratic extension.

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.Quad
import W1.lang.ZMod
import W1.lang.EulerHard
import W1.lang.HasseCM
import W1.lib.Semi

namespace QuadFrob

open FTAChain ZMod Quad

variable (J : Nat) (n : Zp (J + 1))

theorem nsm_quad (a b : Zp (J + 1)) : ∀ k, Frobenius.nsm (quad (ring (J + 1)) n) k (a, b) = (Frobenius.nsm (ring (J + 1)) k a, Frobenius.nsm (ring (J + 1)) k b)
  | 0 => rfl
  | k + 1 => by
    show (quad (ring (J + 1)) n).add (Frobenius.nsm (quad (ring (J + 1)) n) k (a, b)) (a, b) = _
    rw [nsm_quad a b k]; rfl

theorem nsm_zero' : ∀ k, Frobenius.nsm (ring (J + 1)) k (ring (J + 1)).zero = (ring (J + 1)).zero
  | 0 => rfl
  | k + 1 => by show (ring (J + 1)).add (Frobenius.nsm (ring (J + 1)) k (ring (J + 1)).zero) (ring (J + 1)).zero = _; rw [nsm_zero' k, (ring (J + 1)).zero_add]

theorem char_quad : Frobenius.nsm (quad (ring (J + 1)) n) (J + 1 + 1) (quad (ring (J + 1)) n).one = (quad (ring (J + 1)) n).zero := by
  show Frobenius.nsm (quad (ring (J + 1)) n) (J + 1 + 1) ((ring (J + 1)).one, (ring (J + 1)).zero) = ((ring (J + 1)).zero, (ring (J + 1)).zero)
  rw [nsm_quad, char_p, nsm_zero']

theorem pw_embed (a : Zp (J + 1)) : ∀ k, Frobenius.pw (quad (ring (J + 1)) n) (a, (ring (J + 1)).zero) k = (Frobenius.pw (ring (J + 1)) a k, (ring (J + 1)).zero)
  | 0 => rfl
  | k + 1 => by
    show qmul (ring (J + 1)) n (Frobenius.pw (quad (ring (J + 1)) n) (a, (ring (J + 1)).zero) k) (a, (ring (J + 1)).zero) = _
    rw [pw_embed a k]
    apply Prod.ext
    · show (ring (J + 1)).add ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) a k) a) ((ring (J + 1)).mul n ((ring (J + 1)).mul (ring (J + 1)).zero (ring (J + 1)).zero)) = (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) a k) a
      lib_ring
    · show (ring (J + 1)).add ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) a k) (ring (J + 1)).zero) ((ring (J + 1)).mul (ring (J + 1)).zero a) = (ring (J + 1)).zero
      lib_ring

/-- **Frobenius is conjugation**: `(a + b√n)^p = a − b√n`. -/
theorem frob_conj (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (m : Nat) (hJ : J + 1 + 1 = 2 * m + 1)
    (hn : Frobenius.pw (ring (J + 1)) n m = (ring (J + 1)).neg (ring (J + 1)).one) (a b : Zp (J + 1)) :
    Frobenius.pw (quad (ring (J + 1)) n) (a, b) (J + 1 + 1) = (a, (ring (J + 1)).neg b) := by
  have split : (a, b) = (quad (ring (J + 1)) n).add (a, (ring (J + 1)).zero) ((quad (ring (J + 1)) n).mul (b, (ring (J + 1)).zero) ((ring (J + 1)).zero, (ring (J + 1)).one)) := by
    apply Prod.ext
    · show a = (ring (J + 1)).add a ((ring (J + 1)).add ((ring (J + 1)).mul b (ring (J + 1)).zero) ((ring (J + 1)).mul n ((ring (J + 1)).mul (ring (J + 1)).zero (ring (J + 1)).one)))
      lib_ring
    · show b = (ring (J + 1)).add (ring (J + 1)).zero ((ring (J + 1)).add ((ring (J + 1)).mul b (ring (J + 1)).one) ((ring (J + 1)).mul (ring (J + 1)).zero (ring (J + 1)).zero))
      lib_ring
  rw [split, Frobenius.frob_add (quad (ring (J + 1)) n) J hpr (char_quad J n), Frobenius.pw_mul, pw_embed, pw_embed,
    fermat J hpr a, fermat J hpr b, hJ, frob_sqrt (ring (J + 1)) n m hn]
  apply Prod.ext
  · show (ring (J + 1)).add a ((ring (J + 1)).add ((ring (J + 1)).mul b ((ring (J + 1)).neg (ring (J + 1)).zero)) ((ring (J + 1)).mul n ((ring (J + 1)).mul (ring (J + 1)).zero ((ring (J + 1)).neg (ring (J + 1)).one)))) = a
    lib_ring
  · show (ring (J + 1)).add (ring (J + 1)).zero ((ring (J + 1)).add ((ring (J + 1)).mul b ((ring (J + 1)).neg (ring (J + 1)).one)) ((ring (J + 1)).mul (ring (J + 1)).zero ((ring (J + 1)).neg (ring (J + 1)).zero))) = (ring (J + 1)).neg b
    lib_ring

theorem norm_ne_zero (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (m : Nat) (hJ : J + 1 = 2 * m) (h1 : 1 ≤ J)
    (hn : Frobenius.pw (ring (J + 1)) n m = (ring (J + 1)).neg (ring (J + 1)).one) (a b : Zp (J + 1)) (hab : (a, b) ≠ ((ring (J + 1)).zero, (ring (J + 1)).zero)) :
    qnorm (ring (J + 1)) n (a, b) ≠ (ring (J + 1)).zero := fun hN => by
  have hNe : (ring (J + 1)).mul a a = (ring (J + 1)).mul n ((ring (J + 1)).mul b b) := by
    have := congrArg (fun z => (ring (J + 1)).add z ((ring (J + 1)).mul n ((ring (J + 1)).mul b b))) hN
    have e : (ring (J + 1)).add (qnorm (ring (J + 1)) n (a, b)) ((ring (J + 1)).mul n ((ring (J + 1)).mul b b)) = (ring (J + 1)).mul a a := by
      show (ring (J + 1)).add ((ring (J + 1)).add ((ring (J + 1)).mul a a) ((ring (J + 1)).neg ((ring (J + 1)).mul n ((ring (J + 1)).mul b b)))) ((ring (J + 1)).mul n ((ring (J + 1)).mul b b)) = _
      lib_ring
    rw [e] at this
    exact this.trans ((ring (J + 1)).zero_add _)
  by_cases hb : b = (ring (J + 1)).zero
  · apply hab
    have ha : a = (ring (J + 1)).zero := by
      rw [hb, DetChain.zero_mul', DetChain.mul_zero] at hNe
      cases nozd J hpr _ _ hNe with
      | inl h => exact h
      | inr h => exact h
    rw [ha, hb]
  · -- c = a b⁻¹ has c² = n, so n^m = c^(p−1) = 1
    have hbb := inv_exists J hpr b hb
    let c := (ring (J + 1)).mul a (Frobenius.pw (ring (J + 1)) b J)
    have hc2 : (ring (J + 1)).mul c c = n := by
      have e : (ring (J + 1)).mul c c = (ring (J + 1)).mul ((ring (J + 1)).mul a a) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) b J) (Frobenius.pw (ring (J + 1)) b J)) := by
        show (ring (J + 1)).mul ((ring (J + 1)).mul a (Frobenius.pw (ring (J + 1)) b J)) ((ring (J + 1)).mul a (Frobenius.pw (ring (J + 1)) b J)) = _; lib_ring
      rw [e, hNe]
      have e2 : (ring (J + 1)).mul ((ring (J + 1)).mul n ((ring (J + 1)).mul b b)) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) b J) (Frobenius.pw (ring (J + 1)) b J))
          = (ring (J + 1)).mul n ((ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) b J) b) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) b J) b)) := by lib_ring
      rw [e2, hbb, (ring (J + 1)).one_mul, (ring (J + 1)).mul_comm, (ring (J + 1)).one_mul]
    have hm : m = (m - 1) + 1 := by
      cases m with
      | zero => exact absurd hJ (fun e' => Nat.noConfusion e')
      | succ m' => rfl
    have hn0 : n ≠ (ring (J + 1)).zero := fun e => by
      rw [e, hm, HasseCM.pw_zero_succ] at hn
      apply PowerSum.one_ne_zero' J
      have := congrArg (fun z => (ring (J + 1)).add z (ring (J + 1)).one) hn
      exact ((ring (J + 1)).zero_add (ring (J + 1)).one).symm.trans (this.trans (DetChain.add_neg' (ring (J + 1)) (ring (J + 1)).one))
    have hc0 : c ≠ (ring (J + 1)).zero := fun e => hn0 (by rw [← hc2, e, DetChain.zero_mul'])
    have hpc : Frobenius.pw (ring (J + 1)) n m = (ring (J + 1)).one := by
      rw [← hc2, Frobenius.pw_mul, ← HasseCM.pw_add', show m + m = J + 1 by rw [hJ]; lib_nat]
      exact unit_pow J hpr c hc0
    exact TwoPower.neg_one_ne_one J h1 (hn.symm.trans hpc)

/-- **𝔽_p[√n] is a field**: every nonzero element has an inverse. -/
theorem quad_inv (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (m : Nat) (hJ : J + 1 = 2 * m) (h1 : 1 ≤ J)
    (hn : Frobenius.pw (ring (J + 1)) n m = (ring (J + 1)).neg (ring (J + 1)).one) (x : Zp (J + 1) × Zp (J + 1)) (hx : x ≠ ((ring (J + 1)).zero, (ring (J + 1)).zero)) :
    (quad (ring (J + 1)) n).mul x ((quad (ring (J + 1)) n).mul (qconj (ring (J + 1)) x) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) n x) J, (ring (J + 1)).zero)) = (quad (ring (J + 1)) n).one := by
  have hN := norm_ne_zero J n hpr m hJ h1 hn x.1 x.2 hx
  rw [← (quad (ring (J + 1)) n).mul_assoc, mul_self_norm]
  apply Prod.ext
  · show (ring (J + 1)).add ((ring (J + 1)).mul (qnorm (ring (J + 1)) n x) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) n x) J)) ((ring (J + 1)).mul n ((ring (J + 1)).mul (ring (J + 1)).zero (ring (J + 1)).zero)) = (ring (J + 1)).one
    rw [(ring (J + 1)).mul_comm (qnorm (ring (J + 1)) n x), inv_exists J hpr _ hN]
    lib_ring
  · show (ring (J + 1)).add ((ring (J + 1)).mul (qnorm (ring (J + 1)) n x) (ring (J + 1)).zero) ((ring (J + 1)).mul (ring (J + 1)).zero (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) n x) J)) = (ring (J + 1)).zero
    lib_ring

end QuadFrob

#print axioms QuadFrob.nsm_quad
#print axioms QuadFrob.nsm_zero'
#print axioms QuadFrob.char_quad
#print axioms QuadFrob.pw_embed
#print axioms QuadFrob.frob_conj
#print axioms QuadFrob.norm_ne_zero
#print axioms QuadFrob.quad_inv
