/-
  lang/EisInert3 — T50, cycle 620: **Hecke characters of ℚ(√−3) at inert primes**. p = 3t + 2 prime:
    inert_div      p | xy in ℤ[ω] ⇒ p | x ∨ p | y          (gcd(p, x) has norm 1, p or p²; norm p ≡ 2 mod 3 is impossible, en_mod3)
    pow_odd        p^(2k+1) ≡ 2 (mod 3)
    factor_inert   N(α) = p^(2k) ⇒ α = u p^k, N(u) = 1
    prim_inert     α ≡ 1 (mod 3), N(α) = p^(2k) ⇒ α = (−p)^k
    cw3_even       c_W(p^(2k)) = W((−p)^k)
    cw3_odd        c_W(p^(2k+1)) = 0
  (for W(α) = α: c(p²) = −p, so the p-part of L(c, s) is 1/(1 + p^(2−2s)) = 1/(1 − a_p p^(−s) + p^(1−2s)) with a_p = 0.)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.FermatInert3

namespace EisInert3

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius EisEuclid EisPrim EisUnique3 EisPrime3 HeckeMult3

variable (t : Nat)

def Pi : Int × Int := (Int.ofNat (3 * t + 1 + 1), 0)

theorem en_Pi : en (Pi t) = Int.ofNat ((3 * t + 1 + 1) * (3 * t + 1 + 1)) := by
  show Int.ofNat (3 * t + 1 + 1) * Int.ofNat (3 * t + 1 + 1) + -(Int.ofNat (3 * t + 1 + 1) * 0) + 0 * 0 = Int.ofNat (3 * t + 1 + 1) * Int.ofNat (3 * t + 1 + 1)
  lib_int

theorem nrm_Pi : nrm (Pi t) = (3 * t + 1 + 1) * (3 * t + 1 + 1) := Int.ofNat.inj (by rw [nrm_cast, en_Pi])

theorem cj_Pi : cj (Pi t) = Pi t := Prod.ext (by show Int.ofNat (3 * t + 1 + 1) + -0 = Int.ofNat (3 * t + 1 + 1); lib_int) (by show -(0 : Int) = 0; rfl)

theorem not_p (z : Int × Int) (h : nrm z = 3 * t + 1 + 1) : False :=
  FermatInert3.en_mod3 z (Int.ofNat t) (by rw [← nrm_cast, h]; rfl)

theorem dvd_conv (hpr : ∀ d, Dv d (3 * t + 1 + 1) → d = 1 ∨ d = 3 * t + 1 + 1) : ∀ d, d ∣ (3 * t + 1 + 1) → d = 1 ∨ d = 3 * t + 1 + 1 :=
  fun d ⟨c, hc⟩ => hpr d ⟨c, by rw [hc]; lib_nat⟩

/-- the two factor case: a b = p², p ∤ … ⇒ a = 1 or b = 1 (a = p is excluded separately). -/
theorem split_sq (hpr : ∀ d, Dv d (3 * t + 1 + 1) → d = 1 ∨ d = 3 * t + 1 + 1) (a b : Nat) (h : a * b = (3 * t + 1 + 1) * (3 * t + 1 + 1)) :
    a = 1 ∨ b = 1 ∨ a = 3 * t + 1 + 1 := by
  cases euclid_prime (dvd_conv t hpr) (show (3 * t + 1 + 1) ∣ a * b from ⟨3 * t + 1 + 1, h⟩) with
  | inl ha =>
    obtain ⟨s, hs⟩ := ha
    have e : s * b = 3 * t + 1 + 1 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (3 * t + 1)) (by rw [show (3 * t + 1 + 1) * (s * b) = (3 * t + 1 + 1) * s * b by lib_nat, ← hs, h])
    cases hpr s ⟨b, by rw [← e]; lib_nat⟩ with
    | inl s1 => exact Or.inr (Or.inr (by rw [hs, s1]; lib_nat))
    | inr sp =>
      refine Or.inr (Or.inl ?_)
      rw [sp] at e
      exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (3 * t + 1)) (e.trans (Nat.mul_one _).symm)
  | inr hb =>
    obtain ⟨s, hs⟩ := hb
    have e : a * s = 3 * t + 1 + 1 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (3 * t + 1)) (by
      rw [show (3 * t + 1 + 1) * (a * s) = a * ((3 * t + 1 + 1) * s) by lib_nat, ← hs, h])
    cases hpr a ⟨s, by rw [← e]; lib_nat⟩ with
    | inl a1 => exact Or.inl a1
    | inr ap => exact Or.inr (Or.inr ap)

/-- **p ≡ 2 (mod 3) stays prime in ℤ[ω].** -/
theorem inert_div (hpr : ∀ d, Dv d (3 * t + 1 + 1) → d = 1 ∨ d = 3 * t + 1 + 1) (x y : Int × Int)
    (h : Dvd' (Pi t) ((Cyclo3.cyc3 LibInt.intR).mul x y)) : Dvd' (Pi t) x ∨ Dvd' (Pi t) y := by
  match egcd_exists _ (Pi t) x (Nat.le_refl _) with
  | ⟨d, X, Y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
    have hdc : nrm d * nrm c1 = (3 * t + 1 + 1) * (3 * t + 1 + 1) := by rw [← nrm_mul, ← hc1, nrm_Pi]
    rcases split_sq t hpr _ _ hdc with h1 | h1 | h1
    · refine Or.inr (eeuclid (Pi t) x y ((Cyclo3.cyc3 LibInt.intR).mul (cj d) X) ((Cyclo3.cyc3 LibInt.intR).mul (cj d) Y) ?_ h)
      rw [show (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cj d) X) (Pi t)) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cj d) Y) x)
          = (Cyclo3.cyc3 LibInt.intR).mul (cj d) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul X (Pi t)) ((Cyclo3.cyc3 LibInt.intR).mul Y x)) by lib_ring,
        ← hd, (Cyclo3.cyc3 LibInt.intR).mul_comm, unit_inv d h1]
    · refine Or.inl ⟨(Cyclo3.cyc3 LibInt.intR).mul (cj c1) c2, ?_⟩
      have hd' : d = (Cyclo3.cyc3 LibInt.intR).mul (Pi t) (cj c1) := by
        rw [hc1]
        calc d = (Cyclo3.cyc3 LibInt.intR).mul d (Cyclo3.cyc3 LibInt.intR).one := by lib_ring
          _ = _ := by rw [← unit_inv c1 h1]; lib_ring
      rw [hc2, hd']; lib_ring
    · exact (not_p t d h1).elim

theorem nat_pow2 (k : Nat) : (3 * t + 1 + 1) ^ (2 * (k + 1)) = (3 * t + 1 + 1) * (3 * t + 1 + 1) * (3 * t + 1 + 1) ^ (2 * k) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by lib_nat]
  show (3 * t + 1 + 1) ^ (2 * k) * (3 * t + 1 + 1) * (3 * t + 1 + 1) = _
  lib_nat

/-- **Factorisation above an inert prime.** -/
theorem factor_inert (hpr : ∀ d, Dv d (3 * t + 1 + 1) → d = 1 ∨ d = 3 * t + 1 + 1) : ∀ k (α : Int × Int),
    nrm α = (3 * t + 1 + 1) ^ (2 * k) → ∃ u, nrm u = 1 ∧ α = (Cyclo3.cyc3 LibInt.intR).mul u (pw (Cyclo3.cyc3 LibInt.intR) (Pi t) k)
  | 0, α, h => ⟨α, h, by show α = (Cyclo3.cyc3 LibInt.intR).mul α (Cyclo3.cyc3 LibInt.intR).one; lib_ring⟩
  | k + 1, α, h => by
    have hdiv : Dvd' (Pi t) ((Cyclo3.cyc3 LibInt.intR).mul α (cj α)) := by
      refine ⟨(Int.ofNat ((3 * t + 1 + 1) * (3 * t + 1 + 1) ^ (2 * k)), 0), ?_⟩
      rw [mul_cj, ← nrm_cast, h, nat_pow2]
      apply Prod.ext
      · show Int.ofNat ((3 * t + 1 + 1) * (3 * t + 1 + 1) * (3 * t + 1 + 1) ^ (2 * k)) = Int.ofNat (3 * t + 1 + 1) * Int.ofNat ((3 * t + 1 + 1) * (3 * t + 1 + 1) ^ (2 * k)) + -(0 * 0)
        show Int.ofNat (3 * t + 1 + 1) * Int.ofNat (3 * t + 1 + 1) * Int.ofNat ((3 * t + 1 + 1) ^ (2 * k)) = _
        show _ = Int.ofNat (3 * t + 1 + 1) * (Int.ofNat (3 * t + 1 + 1) * Int.ofNat ((3 * t + 1 + 1) ^ (2 * k))) + -(0 * 0)
        lib_int
      · show (0 : Int) = Int.ofNat (3 * t + 1 + 1) * 0 + 0 * Int.ofNat ((3 * t + 1 + 1) * (3 * t + 1 + 1) ^ (2 * k)) + -(0 * 0); lib_int
    have cancel : ∀ β : Int × Int, nrm ((Cyclo3.cyc3 LibInt.intR).mul (Pi t) β) = (3 * t + 1 + 1) ^ (2 * (k + 1)) → nrm β = (3 * t + 1 + 1) ^ (2 * k) := fun β hb => by
      rw [nrm_mul, nrm_Pi, nat_pow2] at hb
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) hb
    have hβ : ∃ β, α = (Cyclo3.cyc3 LibInt.intR).mul (Pi t) β := by
      cases inert_div t hpr α (cj α) hdiv with
      | inl hα => exact hα
      | inr hα =>
        obtain ⟨β, hβ⟩ := hα
        exact ⟨cj β, by rw [← cj_Pi t, ← cj_mul, ← hβ, cj_cj]⟩
    obtain ⟨β, hβ⟩ := hβ
    obtain ⟨u, hu, he⟩ := factor_inert hpr k β (cancel β (by rw [← hβ]; exact h))
    refine ⟨u, hu, ?_⟩
    rw [hβ, he]; show _ = (Cyclo3.cyc3 LibInt.intR).mul u ((Cyclo3.cyc3 LibInt.intR).mul (pw (Cyclo3.cyc3 LibInt.intR) (Pi t) k) (Pi t)); lib_ring

def nPi : Int × Int := (-Int.ofNat (3 * t + 1 + 1), 0)

theorem prim_nPi : Prim3 (nPi t) := ⟨-Int.ofNat t + -1, 0, by show -Int.ofNat (3 * t + 1 + 1) = _; show -(3 * Int.ofNat t + 1 + 1) = _; lib_int, rfl⟩

theorem pw_neg (k : Nat) : pw (Cyclo3.cyc3 LibInt.intR) (Pi t) k =
    (Cyclo3.cyc3 LibInt.intR).mul (pw (Cyclo3.cyc3 LibInt.intR) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) k) (pw (Cyclo3.cyc3 LibInt.intR) (nPi t) k) := by
  rw [← Frobenius.pw_mul]
  congr 1
  apply Prod.ext
  · show Int.ofNat (3 * t + 1 + 1) = -1 * -Int.ofNat (3 * t + 1 + 1) + -(-0 * 0); lib_int
  · show (0 : Int) = -1 * 0 + -0 * -Int.ofNat (3 * t + 1 + 1) + -(-0 * 0); lib_int

theorem nrm_neg_one_pw : ∀ k, nrm (pw (Cyclo3.cyc3 LibInt.intR) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) k) = 1
  | 0 => rfl
  | k + 1 => by
    show nrm ((Cyclo3.cyc3 LibInt.intR).mul _ _) = 1
    rw [nrm_mul, nrm_neg_one_pw k]; rfl

/-- **The primary elements of norm p^(2k) are (−p)^k.** -/
theorem prim_inert (hpr : ∀ d, Dv d (3 * t + 1 + 1) → d = 1 ∨ d = 3 * t + 1 + 1) (k : Nat) (α : Int × Int)
    (hα : nrm α = (3 * t + 1 + 1) ^ (2 * k)) (pα : Prim3 α) : α = pw (Cyclo3.cyc3 LibInt.intR) (nPi t) k := by
  obtain ⟨u, hu, he⟩ := factor_inert t hpr k α hα
  rw [pw_neg] at he
  generalize hv : (Cyclo3.cyc3 LibInt.intR).mul u (pw (Cyclo3.cyc3 LibInt.intR) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) k) = v
  have he' : α = (Cyclo3.cyc3 LibInt.intR).mul v (pw (Cyclo3.cyc3 LibInt.intR) (nPi t) k) := by
    rw [he, ← hv]; lib_ring
  have hv1 : nrm v = 1 := by rw [← hv, nrm_mul, hu, nrm_neg_one_pw]
  have v1 := unit_one3 v _ (nrm_one_eq v hv1) (prim3_pow _ (prim_nPi t) k) (by rw [← he']; exact pα)
  rw [he', v1]; lib_ring

theorem nrm_nPi : nrm (nPi t) = (3 * t + 1 + 1) * (3 * t + 1 + 1) := by
  apply Int.ofNat.inj; rw [nrm_cast]
  show -Int.ofNat (3 * t + 1 + 1) * -Int.ofNat (3 * t + 1 + 1) + -(-Int.ofNat (3 * t + 1 + 1) * 0) + 0 * 0 = Int.ofNat (3 * t + 1 + 1) * Int.ofNat (3 * t + 1 + 1)
  lib_int

theorem nrm_nPi_pw (k : Nat) : nrm (pw (Cyclo3.cyc3 LibInt.intR) (nPi t) k) = (3 * t + 1 + 1) ^ (2 * k) := by
  rw [HeckePrime3.nrm_pw, nrm_nPi]
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((3 * t + 1 + 1) * (3 * t + 1 + 1)) ^ k * ((3 * t + 1 + 1) * (3 * t + 1 + 1)) = _
    rw [ih, nat_pow2]; lib_nat

/-- **c_W(p^(2k)) = W((−p)^k)** at an inert prime. -/
theorem cw3_even (W : Int × Int → Int × Int) (hpr : ∀ d, Dv d (3 * t + 1 + 1) → d = 1 ∨ d = 3 * t + 1 + 1) (k : Nat) :
    cw3 W ((3 * t + 1 + 1) ^ (2 * k)) = W (pw (Cyclo3.cyc3 LibInt.intR) (nPi t) k) := by
  have hPD : PD3 ((3 * t + 1 + 1) ^ (2 * k)) (pw (Cyclo3.cyc3 LibInt.intR) (nPi t) k) :=
    ⟨by rw [← nrm_cast, nrm_nPi_pw], prim3_pow _ (prim_nPi t) k⟩
  unfold cw3
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun z => (Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) z (pw (Cyclo3.cyc3 LibInt.intR) (nPi t) k)) (W z)) (fun z => by
    by_cases hz : PD3 ((3 * t + 1 + 1) ^ (2 * k)) z
    · have e := prim_inert t hpr k z (by unfold nrm; rw [hz.1]; rfl) hz.2
      rw [I3_pos _ _ hz]; unfold delta; rw [ite_pos' _ _ e]
    · rw [I3_neg _ _ hz]; unfold delta
      rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact hPD))])]
  have hb := abs_le3 _ _ hPD.1
  exact HeckeMult.pick_box (Cyclo3.cyc3 LibInt.intR) W _ _ hb.1 hb.2

theorem pow_odd : ∀ k, ∃ K : Int, Int.ofNat ((3 * t + 1 + 1) ^ (2 * k + 1)) = 3 * K + 2
  | 0 => ⟨Int.ofNat t, by show Int.ofNat (1 * (3 * t + 1 + 1)) = _; rw [Nat.one_mul]; show 3 * Int.ofNat t + 1 + 1 = _; lib_int⟩
  | k + 1 => by
    obtain ⟨K, hK⟩ := pow_odd k
    refine ⟨3 * K * (3 * Int.ofNat t * Int.ofNat t + 4 * Int.ofNat t + 1) + K + 2 * (3 * Int.ofNat t * Int.ofNat t + 4 * Int.ofNat t + 1), ?_⟩
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by lib_nat]
    show Int.ofNat ((3 * t + 1 + 1) ^ (2 * k + 1)) * Int.ofNat (3 * t + 1 + 1) * Int.ofNat (3 * t + 1 + 1) = _
    rw [hK]; show (3 * K + 2) * (3 * Int.ofNat t + 1 + 1) * (3 * Int.ofNat t + 1 + 1) = _; lib_int

/-- **c_W(p^(2k+1)) = 0** at an inert prime. -/
theorem cw3_odd (W : Int × Int → Int × Int) (k : Nat) : cw3 W ((3 * t + 1 + 1) ^ (2 * k + 1)) = (Cyclo3.cyc3 LibInt.intR).zero := by
  obtain ⟨K, hK⟩ := pow_odd t k
  exact FermatInert3.cw3_zero W _ K hK

end EisInert3

#print axioms EisInert3.en_Pi
#print axioms EisInert3.nrm_Pi
#print axioms EisInert3.cj_Pi
#print axioms EisInert3.not_p
#print axioms EisInert3.dvd_conv
#print axioms EisInert3.split_sq
#print axioms EisInert3.inert_div
#print axioms EisInert3.nat_pow2
#print axioms EisInert3.factor_inert
#print axioms EisInert3.prim_nPi
#print axioms EisInert3.pw_neg
#print axioms EisInert3.nrm_neg_one_pw
#print axioms EisInert3.prim_inert
#print axioms EisInert3.nrm_nPi
#print axioms EisInert3.nrm_nPi_pw
#print axioms EisInert3.cw3_even
#print axioms EisInert3.pow_odd
#print axioms EisInert3.cw3_odd
