/-
  lang/HeckeMultW — T50, cycle 594: **the theta series of every multiplicative weight on primary Gaussian integers is multiplicative**:
  for w : ℤ[i] → ℤ[i] with w(αβ) = w(α)w(β) (e.g. w(α) = α^k, the Hecke characters of ℚ(i) of ∞-type k),
    c_w(n) = Σ_{α primary, N(α) = n} w(α)   satisfies   c_w(mn) = c_w(m) c_w(n)  for coprime odd m, n.
  (HeckeMult.hecke_mult is w = id; the proof is the same bijection (β, γ) ↦ βγ of primaries, GaussUnique.prim_split/uniq_split.)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.HeckeMult

namespace HeckeMult

open FTAChain DetChain LibInt GaussEuclid GaussCoprime GaussInt GaussFactor GaussUnique LibGcd YMChain FiniteRecChain

def cw (w : Int × Int → Int × Int) (n : Nat) : Int × Int := sumK (Cyclo4.cyc4 LibInt.intR) (fun z => (Cyclo4.cyc4 LibInt.intR).mul (I n z) (w z)) (box n)

/-- **c_w(mn) = c_w(m) c_w(n)** for coprime odd m, n and multiplicative w. -/
theorem hecke_mult_w (w : Int × Int → Int × Int) (hw : ∀ α β, w ((Cyclo4.cyc4 LibInt.intR).mul α β) = (Cyclo4.cyc4 LibInt.intR).mul (w α) (w β)) (m n : Nat) (s t km kn : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : Int.ofNat (m + 1) = 2 * km + 1) (hn : Int.ofNat (n + 1) = 2 * kn + 1) :
    cw w ((m + 1) * (n + 1)) = (Cyclo4.cyc4 LibInt.intR).mul (cw w (m + 1)) (cw w (n + 1)) := by
  have hM0 : Int.ofNat (m + 1) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)
  -- product of primaries of norms m, n is primary of norm mn
  have hprod : ∀ α β, PD (m + 1) α → PD (n + 1) β → PD ((m + 1) * (n + 1)) ((Cyclo4.cyc4 LibInt.intR).mul α β) := fun α β ⟨h1, p1⟩ ⟨h2, p2⟩ =>
    ⟨by rw [GaussEuclid.norm_mul, h1, h2]; rfl, prim_mulP _ _ p1 p2⟩
  -- Step A: expand c_m c_n with a δ over γ
  have stepA : (Cyclo4.cyc4 LibInt.intR).mul (cw w (m + 1)) (cw w (n + 1))
      = sumK (Cyclo4.cyc4 LibInt.intR) (fun α => sumK (Cyclo4.cyc4 LibInt.intR) (fun β => sumK (Cyclo4.cyc4 LibInt.intR) (fun γ => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (I (m + 1) α) (I (n + 1) β)) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β))) (w γ)) (box ((m + 1) * (n + 1)))) (box (n + 1))) (box (m + 1)) := by
    unfold cw; rw [sumK_mul]
    refine sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => ?_) _
    rw [mul_sumK]
    refine sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun β => ?_) _
    by_cases hα : PD (m + 1) α
    · by_cases hβ : PD (n + 1) β
      · rw [I_pos _ _ hα, I_pos _ _ hβ]
        have hb := abs_le _ _ (hprod α β hα hβ).1
        have e := pick_box (Cyclo4.cyc4 LibInt.intR) (fun γ => w γ) ((Cyclo4.cyc4 LibInt.intR).mul α β) _ hb.1 hb.2
        rw [show sumK (Cyclo4.cyc4 LibInt.intR) (fun γ => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).one (Cyclo4.cyc4 LibInt.intR).one) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β))) (w γ)) (box ((m + 1) * (n + 1)))
            = sumK (Cyclo4.cyc4 LibInt.intR) (fun γ => (Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β)) (w γ)) (box ((m + 1) * (n + 1))) from sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun γ => by lib_ring) _, e, hw]
        lib_ring
      · rw [I_neg _ _ hβ]
        rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun γ => show (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (I (m + 1) α) (Cyclo4.cyc4 LibInt.intR).zero) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β))) (w γ) = (Cyclo4.cyc4 LibInt.intR).zero by lib_ring)]
        rw [zsum]; lib_ring
    · rw [I_neg _ _ hα]
      rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun γ => show (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).zero (I (n + 1) β)) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β))) (w γ) = (Cyclo4.cyc4 LibInt.intR).zero by lib_ring)]
      rw [zsum]; lib_ring

  rw [stepA]
  -- swap to Σ_γ Σ_α Σ_β
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => sumK_swap (Cyclo4.cyc4 LibInt.intR) _ _ _)]
  rw [sumK_swap (Cyclo4.cyc4 LibInt.intR)]
  unfold cw
  refine sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun γ => ?_) _
  have e1 : sumK (Cyclo4.cyc4 LibInt.intR) (fun α => sumK (Cyclo4.cyc4 LibInt.intR) (fun β => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (I (m + 1) α) (I (n + 1) β)) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β))) (w γ)) (box (n + 1))) (box (m + 1))
      = (Cyclo4.cyc4 LibInt.intR).mul (sumK (Cyclo4.cyc4 LibInt.intR) (fun α => sumK (Cyclo4.cyc4 LibInt.intR) (fun β => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (I (m + 1) α) (I (n + 1) β)) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β))) (box (n + 1))) (box (m + 1))) (w γ) := by
    rw [sumK_mul]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => by rw [sumK_mul]) _
  rw [e1]
  by_cases hγ : PD ((m + 1) * (n + 1)) γ
  · rw [I_pos _ _ hγ]
    match prim_split γ m n s t km kn hγ.1 hst hm hn hγ.2 with
    | ⟨α0, β0, h0, pα0, pβ0, nα0, nβ0⟩ =>
      have pt : ∀ α β, (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (I (m + 1) α) (I (n + 1) β)) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β)) = (Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) α α0) (delta (Cyclo4.cyc4 LibInt.intR) β β0) := by
        intro α β
        by_cases hαβ : PD (m + 1) α ∧ PD (n + 1) β ∧ γ = (Cyclo4.cyc4 LibInt.intR).mul α β
        · match hαβ with
          | ⟨hα, hβ, hg⟩ =>
            have u := uniq_split α β α0 β0 _ _ s t hα.1 nα0 nβ0 hst hM0 hα.2 pα0 (hg.symm.trans h0)
            rw [I_pos _ _ hα, I_pos _ _ hβ, ← u.1, ← u.2]
            unfold delta; rw [ite_pos' _ _ hg, ite_pos' _ _ rfl, ite_pos' _ _ rfl]; lib_ring
        · by_cases he : α = α0 ∧ β = β0
          · exfalso; apply hαβ
            rw [he.1, he.2]; exact ⟨⟨nα0, pα0⟩, ⟨nβ0, pβ0⟩, h0⟩
          · have rhs : (Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) α α0) (delta (Cyclo4.cyc4 LibInt.intR) β β0) = (Cyclo4.cyc4 LibInt.intR).zero := by
              unfold delta
              by_cases h1 : α = α0
              · rw [ite_neg' _ _ (fun h2 => he ⟨h1, h2⟩), ite_pos' _ _ h1]; lib_ring
              · rw [ite_neg' _ _ h1]; lib_ring
            rw [rhs]
            by_cases hα : PD (m + 1) α
            · by_cases hβ : PD (n + 1) β
              · have hg : ¬ γ = (Cyclo4.cyc4 LibInt.intR).mul α β := fun hg => hαβ ⟨hα, hβ, hg⟩
                unfold delta; rw [ite_neg' _ _ hg]; lib_ring
              · rw [I_neg _ _ hβ]; lib_ring
            · rw [I_neg _ _ hα]; lib_ring
      rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun β => pt α β) _)]
      have ba := abs_le α0 _ nα0
      have bb := abs_le β0 _ nβ0
      rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => by rw [← mul_sumK, count_box (Cyclo4.cyc4 LibInt.intR) β0 _ bb.1 bb.2])]
      rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => show (Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) α α0) (Cyclo4.cyc4 LibInt.intR).one = (Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) α α0) (Cyclo4.cyc4 LibInt.intR).one from rfl), ← sumK_mul,
        count_box (Cyclo4.cyc4 LibInt.intR) α0 _ ba.1 ba.2]
      lib_ring
  · rw [I_neg _ _ hγ]
    have pt : ∀ α β, (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (I (m + 1) α) (I (n + 1) β)) (delta (Cyclo4.cyc4 LibInt.intR) γ ((Cyclo4.cyc4 LibInt.intR).mul α β)) = (Cyclo4.cyc4 LibInt.intR).zero := by
      intro α β
      by_cases hα : PD (m + 1) α
      · by_cases hβ : PD (n + 1) β
        · have hg : ¬ γ = (Cyclo4.cyc4 LibInt.intR).mul α β := fun hg => hγ (by rw [hg]; exact hprod α β hα hβ)
          unfold delta; rw [ite_neg' _ _ hg]; lib_ring
        · rw [I_neg _ _ hβ]; lib_ring
      · rw [I_neg _ _ hα]; lib_ring
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun β => pt α β) _)]
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun α => zsum _), zsum]

/-- **The Hecke characters α ↦ α^k (∞-type k)**: c_k(mn) = c_k(m) c_k(n). -/
theorem hecke_mult_pow (k : Nat) (m n : Nat) (s t km kn : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : Int.ofNat (m + 1) = 2 * km + 1) (hn : Int.ofNat (n + 1) = 2 * kn + 1) :
    cw (fun z => Frobenius.pw (Cyclo4.cyc4 LibInt.intR) z k) ((m + 1) * (n + 1)) =
      (Cyclo4.cyc4 LibInt.intR).mul (cw (fun z => Frobenius.pw (Cyclo4.cyc4 LibInt.intR) z k) (m + 1)) (cw (fun z => Frobenius.pw (Cyclo4.cyc4 LibInt.intR) z k) (n + 1)) :=
  hecke_mult_w _ (fun α β => Frobenius.pw_mul _ α β k) m n s t km kn hst hm hn

end HeckeMult

#print axioms HeckeMult.hecke_mult_w
#print axioms HeckeMult.hecke_mult_pow
