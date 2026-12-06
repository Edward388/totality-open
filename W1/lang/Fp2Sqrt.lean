/-
  lang/Fp2Sqrt — T43, cycle 71: square roots in 𝔽_{p²} = 𝔽_p[i] (Euler's criterion, hard half).

  p = 2k + 3, −1 a non-residue. If x = a + bi has x^((p²−1)/2) = 1 then N(x) = a² + b² = s² in 𝔽_p and
    b = 0:  x = a = c² or x = a = (d i)² with −a = d²
    b ≠ 0:  u± = (a ± s)/2 have u₊u₋ = −b²/4, a non-residue, so one of them is u = c²; then y = c + (b/(2c)) i
            satisfies y² = (c² − b²/(4u)) + b i = a + b i  (u² − a u − b²/4 = 0)
    euler_hard2   ∃ y, y² = x
  Completes Euler's criterion in 𝔽_{p²} (with Fp2Euler); next the FF instance and the point count of y² = x³ − x.

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.Fp2Roots

namespace Fp2Sqrt

open FTAChain ZMod YMChain Quad QuadFrob Fp2 Fp2Euler

variable (k : Nat)

theorem two_ne : (ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one (ring (2 * k + 1 + 1)).one ≠ (ring (2 * k + 1 + 1)).zero := fun e =>
  QChar.ne_pm k (DetChain.neg_unique (ring (2 * k + 1 + 1)) _ _ e).symm

theorem sq_embed (c : Zp (2 * k + 1 + 1)) : (F2 (2 * k + 1)).mul (c, (ring (2 * k + 1 + 1)).zero) (c, (ring (2 * k + 1 + 1)).zero) = ((ring (2 * k + 1 + 1)).mul c c, (ring (2 * k + 1 + 1)).zero) :=
  embed_mul (2 * k + 1) c c

theorem sq_imag (d : Zp (2 * k + 1 + 1)) :
    (F2 (2 * k + 1)).mul ((ring (2 * k + 1 + 1)).zero, d) ((ring (2 * k + 1 + 1)).zero, d) = ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul d d), (ring (2 * k + 1 + 1)).zero) := by
  apply Prod.ext
  · show (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul (ring (2 * k + 1 + 1)).zero (ring (2 * k + 1 + 1)).zero) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).mul d d)) = (ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul d d)
    lib_ring
  · show (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul (ring (2 * k + 1 + 1)).zero d) ((ring (2 * k + 1 + 1)).mul d (ring (2 * k + 1 + 1)).zero) = (ring (2 * k + 1 + 1)).zero
    lib_ring

theorem sq_gen (c d : Zp (2 * k + 1 + 1)) :
    (F2 (2 * k + 1)).mul (c, d) (c, d) = ((ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul c c) ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul d d)), (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).mul c d)) := by
  apply Prod.ext
  · show (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul c c) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).mul d d)) = (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul c c) ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul d d))
    lib_ring
  · show (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul c d) ((ring (2 * k + 1 + 1)).mul d c) = (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).mul c d)
    lib_ring

/-- the key quadratic: with 2t = 1 and s² = a² + b², u = (a + s)t satisfies u² − a u − b² t² = 0. -/
theorem quad_rel (a b s t : Zp (2 * k + 1 + 1)) (ht : (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one (ring (2 * k + 1 + 1)).one) t = (ring (2 * k + 1 + 1)).one)
    (hs : (ring (2 * k + 1 + 1)).mul s s = (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul a a) ((ring (2 * k + 1 + 1)).mul b b)) :
    (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a s) t) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a s) t)) ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul a ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a s) t))))
      ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul b b) ((ring (2 * k + 1 + 1)).mul t t))) = (ring (2 * k + 1 + 1)).zero := by
  have e : (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a s) t) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a s) t)) ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul a ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a s) t))))
      ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul b b) ((ring (2 * k + 1 + 1)).mul t t)))
      = (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul t t) ((ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul s s) ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul a a) ((ring (2 * k + 1 + 1)).mul b b)))))
          ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul a ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a s) t)) ((ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one (ring (2 * k + 1 + 1)).one) t) ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one))) := by
    lib_ring
  rw [e, hs, ht, (ring (2 * k + 1 + 1)).add_neg, (ring (2 * k + 1 + 1)).add_neg, DetChain.mul_zero, DetChain.mul_zero, (ring (2 * k + 1 + 1)).zero_add]

theorem neg_neg_one_pw (hn : Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (a : Zp (2 * k + 1 + 1))
    (ha : Frobenius.pw (ring (2 * k + 1 + 1)) a (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) : Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).neg a) (k + 1) = (ring (2 * k + 1 + 1)).one := by
  rw [show (ring (2 * k + 1 + 1)).neg a = (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) a by lib_ring, Frobenius.pw_mul, hn, ha]
  lib_ring

/-- **Square roots in 𝔽_p[i].** -/
theorem euler_hard2 (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1)
    (hn : Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (x : Zp (2 * k + 1 + 1) × Zp (2 * k + 1 + 1))
    (hx : Frobenius.pw (F2 (2 * k + 1)) x ((2 * k + 1 + 1 + 1 + 1) * (k + 1)) = (F2 (2 * k + 1)).one) :
    ∃ y, (F2 (2 * k + 1)).mul y y = x := by
  match x with
  | (a, b) =>
  rw [pw_h2 (2 * k + 1) (k + 1) hpr (by lib_nat) hn] at hx
  have hN : Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul a a) ((ring (2 * k + 1 + 1)).mul b b)) (k + 1) = (ring (2 * k + 1 + 1)).one := by
    have := congrArg Prod.fst hx
    have e : qnorm (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (a, b) = (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul a a) ((ring (2 * k + 1 + 1)).mul b b) := by
      show (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul a a) ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).mul b b))) = _; lib_ring
    rw [e] at this; exact this
  by_cases hb : b = (ring (2 * k + 1 + 1)).zero
  · by_cases ha : a = (ring (2 * k + 1 + 1)).zero
    · exact ⟨((ring (2 * k + 1 + 1)).zero, (ring (2 * k + 1 + 1)).zero), by rw [ha, hb]; exact DetChain.mul_zero (F2 (2 * k + 1)) _⟩
    · cases Euler.euler_pm k hpr a ha with
      | inl h =>
        match EulerHard.euler_hard k hpr a h with
        | ⟨c, hc⟩ => exact ⟨(c, (ring (2 * k + 1 + 1)).zero), by rw [sq_embed, hc, hb]⟩
      | inr h =>
        match EulerHard.euler_hard k hpr _ (neg_neg_one_pw k hn a h) with
        | ⟨d, hd⟩ => exact ⟨((ring (2 * k + 1 + 1)).zero, d), by rw [sq_imag, hd, DetChain.neg_neg', hb]⟩
  · match EulerHard.euler_hard k hpr _ hN with
    | ⟨s, hs⟩ =>
      have h2 := two_ne k
      let t := ConicSum.iv k ((ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one (ring (2 * k + 1 + 1)).one)
      have ht : (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one (ring (2 * k + 1 + 1)).one) t = (ring (2 * k + 1 + 1)).one := by
        rw [(ring (2 * k + 1 + 1)).mul_comm]; exact ConicSum.iv_mul_self k hpr _ h2
      have ht0 : t ≠ (ring (2 * k + 1 + 1)).zero := fun e => by rw [e, DetChain.mul_zero] at ht; exact PowerSum.one_ne_zero' _ ht.symm
      -- choose s' = ±s with ((a + s') t)^(k+1) = 1
      have choose : ∃ s', (ring (2 * k + 1 + 1)).mul s' s' = (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul a a) ((ring (2 * k + 1 + 1)).mul b b) ∧
          Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a s') t) (k + 1) = (ring (2 * k + 1 + 1)).one := by
        have hprod : (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a s) t) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a ((ring (2 * k + 1 + 1)).neg s)) t)
            = (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul b t) ((ring (2 * k + 1 + 1)).mul b t)) := by
          have e : (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a s) t) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a ((ring (2 * k + 1 + 1)).neg s)) t)
              = (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul b t) ((ring (2 * k + 1 + 1)).mul b t)))
                  ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul t t) ((ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul a a) ((ring (2 * k + 1 + 1)).mul b b)) ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul s s)))) := by lib_ring
          rw [e, hs, (ring (2 * k + 1 + 1)).add_neg, DetChain.mul_zero, DetChain.add_zero']
        have hbt : (ring (2 * k + 1 + 1)).mul b t ≠ (ring (2 * k + 1 + 1)).zero := fun e => by
          cases nozd (2 * k + 1) hpr _ _ e with
          | inl h => exact hb h
          | inr h => exact ht0 h
        have hp : Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a s) t) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a ((ring (2 * k + 1 + 1)).neg s)) t)) (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one := by
          rw [hprod, Frobenius.pw_mul, hn, Euler.euler_square k hpr _ hbt]; lib_ring
        rw [Frobenius.pw_mul] at hp
        have hu1 : (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a s) t ≠ (ring (2 * k + 1 + 1)).zero := fun e => by
          rw [e, HasseCM.pw_zero_succ, DetChain.zero_mul'] at hp
          apply PowerSum.one_ne_zero' (2 * k + 1)
          have := congrArg (fun z => (ring (2 * k + 1 + 1)).add z (ring (2 * k + 1 + 1)).one) hp
          exact ((ring (2 * k + 1 + 1)).zero_add (ring (2 * k + 1 + 1)).one).symm.trans (this.trans (DetChain.add_neg' (ring (2 * k + 1 + 1)) (ring (2 * k + 1 + 1)).one))
        cases Euler.euler_pm k hpr _ hu1 with
        | inl h1 => exact ⟨s, hs, h1⟩
        | inr h1 =>
          refine ⟨(ring (2 * k + 1 + 1)).neg s, by rw [Thue.negsq (ring (2 * k + 1 + 1))]; exact hs, ?_⟩
          rw [h1] at hp
          have : Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a ((ring (2 * k + 1 + 1)).neg s)) t) (k + 1)
              = (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a ((ring (2 * k + 1 + 1)).neg s)) t) (k + 1))) := by lib_ring
          rw [this, hp]; lib_ring
      match choose with
      | ⟨s', hs', hu⟩ =>
        match EulerHard.euler_hard k hpr _ hu with
        | ⟨c, hc⟩ =>
          have hu0 : (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a s') t ≠ (ring (2 * k + 1 + 1)).zero := fun e => by
            rw [e, HasseCM.pw_zero_succ] at hu; exact PowerSum.one_ne_zero' _ hu.symm
          have hc0 : c ≠ (ring (2 * k + 1 + 1)).zero := fun e => hu0 (by rw [← hc, e]; exact DetChain.mul_zero (ring (2 * k + 1 + 1)) _)
          have hci := ConicSum.iv_mul_self k hpr c hc0
          refine ⟨(c, (ring (2 * k + 1 + 1)).mul b ((ring (2 * k + 1 + 1)).mul t (ConicSum.iv k c))), ?_⟩
          rw [sq_gen]
          apply Prod.ext
          · show (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul c c) ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul b ((ring (2 * k + 1 + 1)).mul t (ConicSum.iv k c))) ((ring (2 * k + 1 + 1)).mul b ((ring (2 * k + 1 + 1)).mul t (ConicSum.iv k c))))) = a
            have hq := quad_rel k a b s' t ht hs'
            generalize hU : (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add a s') t = U at hq hc
            have hiu : (ring (2 * k + 1 + 1)).mul (ConicSum.iv k c) (ConicSum.iv k c) = ConicSum.iv k U := by
              rw [← hc, ConicSum.inv_mul]
            have hUi : (ring (2 * k + 1 + 1)).mul U (ConicSum.iv k U) = (ring (2 * k + 1 + 1)).one := by
              rw [← hiu, ← hc]
              rw [show (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul c c) ((ring (2 * k + 1 + 1)).mul (ConicSum.iv k c) (ConicSum.iv k c))
                  = (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul (ConicSum.iv k c) c) ((ring (2 * k + 1 + 1)).mul (ConicSum.iv k c) c) by lib_ring, hci, (ring (2 * k + 1 + 1)).one_mul]
            rw [hc]
            have e : (ring (2 * k + 1 + 1)).add U ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul b ((ring (2 * k + 1 + 1)).mul t (ConicSum.iv k c))) ((ring (2 * k + 1 + 1)).mul b ((ring (2 * k + 1 + 1)).mul t (ConicSum.iv k c)))))
                = (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul U U) ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul a U))) ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul b b) ((ring (2 * k + 1 + 1)).mul t t)))) (ConicSum.iv k U))
                    ((ring (2 * k + 1 + 1)).mul a ((ring (2 * k + 1 + 1)).mul U (ConicSum.iv k U))))
                    ((ring (2 * k + 1 + 1)).mul U ((ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul U (ConicSum.iv k U))))) := by
              rw [show (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul b ((ring (2 * k + 1 + 1)).mul t (ConicSum.iv k c))) ((ring (2 * k + 1 + 1)).mul b ((ring (2 * k + 1 + 1)).mul t (ConicSum.iv k c)))
                  = (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul b b) ((ring (2 * k + 1 + 1)).mul t t)) ((ring (2 * k + 1 + 1)).mul (ConicSum.iv k c) (ConicSum.iv k c)) by lib_ring, hiu]
              lib_ring
            rw [e, show (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul U U) ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul a U))) ((ring (2 * k + 1 + 1)).neg ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul b b) ((ring (2 * k + 1 + 1)).mul t t))) = (ring (2 * k + 1 + 1)).zero by
                  rw [← hq], hUi, (ring (2 * k + 1 + 1)).add_neg]
            lib_ring
          · show (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).mul c ((ring (2 * k + 1 + 1)).mul b ((ring (2 * k + 1 + 1)).mul t (ConicSum.iv k c)))) = b
            have e : (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).mul c ((ring (2 * k + 1 + 1)).mul b ((ring (2 * k + 1 + 1)).mul t (ConicSum.iv k c))))
                = (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul b ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).add (ring (2 * k + 1 + 1)).one (ring (2 * k + 1 + 1)).one) t)) ((ring (2 * k + 1 + 1)).mul (ConicSum.iv k c) c) := by lib_ring
            rw [e, ht, hci]; lib_ring

end Fp2Sqrt

#print axioms Fp2Sqrt.two_ne
#print axioms Fp2Sqrt.sq_embed
#print axioms Fp2Sqrt.sq_imag
#print axioms Fp2Sqrt.sq_gen
#print axioms Fp2Sqrt.quad_rel
#print axioms Fp2Sqrt.neg_neg_one_pw
#print axioms Fp2Sqrt.euler_hard2
