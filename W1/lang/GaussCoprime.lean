/-
  lang/GaussCoprime — G3 (T43): splitting by coprime norms in ℤ[i].

  If N(γ) = mn with sm + tn = 1 (m, n ≥ 1), then γ = αβ with N(α) = m, N(β) = n:
  α = gcd(γ, m), e = gcd(γ, n) (GaussEuclid.gcd_exists); αe | γ (Euclid's lemma, α and e coprime since sm + tn = 1);
  γ | αe (αe = γ(…) + yy'mn and mn = γγ̄); so γ = αe v with v a unit; N(α) | m (N(α) | m² and N(α) | mn, Bezout), N(e) | n,
  N(α)N(e) = mn, hence N(α) = m.
    nrm_div, unit_of, int_unit, coprime_split
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.GaussEuclid

namespace GaussCoprime

open FTAChain DetChain LibInt GaussEuclid

def emb (m : Int) : Int × Int := (m, 0)

theorem gn_emb (m : Int) : gn (emb m) = m * m := by show m * m + 0 * 0 = m * m; lib_int

theorem emb_mul (a b : Int) : (Cyclo4.cyc4 LibInt.intR).mul (emb a) (emb b) = emb (a * b) := by
  apply Prod.ext
  · show a * b + -(0 * 0) = a * b; lib_int
  · show a * 0 + 0 * b = 0; lib_int

theorem gn_dvd (d γ : Int × Int) (h : Dvd' d γ) : ∃ k, gn γ = gn d * k :=
  match h with
  | ⟨c, hc⟩ => ⟨gn c, by rw [hc, norm_mul]⟩

/-- a b = 1 in ℤ ⇒ a = 1 ∨ a = −1. -/
theorem int_unit (a b : Int) (h : a * b = 1) : a = 1 ∨ a = -1 := by
  have hn : Int.natAbs a * Int.natAbs b = 1 := by
    apply Int.ofNat.inj
    show Int.ofNat (Int.natAbs a * Int.natAbs b) = 1
    have e1 : Int.ofNat (Int.natAbs a * Int.natAbs b) * Int.ofNat (Int.natAbs a * Int.natAbs b) = (a * b) * (a * b) := by
      rw [show Int.ofNat (Int.natAbs a * Int.natAbs b) * Int.ofNat (Int.natAbs a * Int.natAbs b)
          = Int.ofNat (Int.natAbs a * Int.natAbs a) * Int.ofNat (Int.natAbs b * Int.natAbs b) by
            show Int.ofNat (Int.natAbs a * Int.natAbs b * (Int.natAbs a * Int.natAbs b)) = Int.ofNat (Int.natAbs a * Int.natAbs a * (Int.natAbs b * Int.natAbs b))
            exact congrArg Int.ofNat (by lib_nat), nas, nas]; lib_int
    rw [h] at e1
    have e2 : Int.natAbs a * Int.natAbs b * (Int.natAbs a * Int.natAbs b) = 1 * 1 := Int.ofNat.inj e1
    cases Nat.lt_or_ge (Int.natAbs a * Int.natAbs b) 1 with
    | inl hl =>
      have : Int.natAbs a * Int.natAbs b = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hl) (Nat.zero_le _)
      rw [this] at e2; exact absurd e2 (fun e => Nat.noConfusion e)
    | inr hg =>
      cases Nat.lt_or_ge 1 (Int.natAbs a * Int.natAbs b) with
      | inl hl2 =>
        exfalso
        have : 2 * 2 ≤ Int.natAbs a * Int.natAbs b * (Int.natAbs a * Int.natAbs b) := Nat.mul_le_mul hl2 hl2
        rw [e2] at this
        exact absurd this (Nat.not_succ_le_self 1 |> fun h' => fun h2 => h' (Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ 2)) h2))
      | inr hg2 => exact congrArg Int.ofNat (Nat.le_antisymm hg2 hg)
  have ha : Int.natAbs a = 1 := by
    cases Nat.lt_or_ge (Int.natAbs a) 1 with
    | inl hl => rw [Nat.le_antisymm (Nat.le_of_lt_succ hl) (Nat.zero_le _), Nat.zero_mul] at hn; exact absurd hn (fun e => Nat.noConfusion e)
    | inr hg =>
      cases Nat.lt_or_ge 1 (Int.natAbs a) with
      | inl hl2 =>
        exfalso
        cases Nat.lt_or_ge (Int.natAbs b) 1 with
        | inl hb => rw [Nat.le_antisymm (Nat.le_of_lt_succ hb) (Nat.zero_le _), Nat.mul_zero] at hn; exact absurd hn (fun e => Nat.noConfusion e)
        | inr hb =>
          have : 2 * 1 ≤ Int.natAbs a * Int.natAbs b := Nat.mul_le_mul hl2 hb
          rw [hn] at this; exact absurd this (fun h' => Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h'))
      | inr hg2 => exact Nat.le_antisymm hg2 hg
  cases a with
  | ofNat t => exact Or.inl (congrArg Int.ofNat ha)
  | negSucc t =>
    have : t = 0 := Nat.succ.inj ha
    rw [this]; exact Or.inr rfl

theorem emb_add (a b : Int) : emb (a + b) = (Cyclo4.cyc4 LibInt.intR).add (emb a) (emb b) := by
  apply Prod.ext
  · rfl
  · show (0 : Int) = 0 + 0; rfl

theorem gn_zero_imp (z : Int × Int) (h : gn z = 0) : z = (Cyclo4.cyc4 LibInt.intR).zero := by
  apply nrm_zero
  apply Int.ofNat.inj
  rw [nrm_cast]; exact h

theorem cancel_left (γ z : Int × Int) (hγ : gn γ ≠ 0) (h : (Cyclo4.cyc4 LibInt.intR).mul γ z = (Cyclo4.cyc4 LibInt.intR).zero) : z = (Cyclo4.cyc4 LibInt.intR).zero := by
  have : gn γ * gn z = 0 := by rw [← norm_mul, h]; rfl
  cases int_noZD _ _ this with
  | inl e => exact absurd e hγ
  | inr e => exact gn_zero_imp z e

theorem gn_nonneg_one (z : Int × Int) (h : gn z = -1) : False := by
  rw [← nrm_cast] at h
  exact Int.noConfusion h

/-- **Coprime splitting**: N(γ) = mn, sm + tn = 1 ⇒ γ = αβ with N(α) = m, N(β) = n. -/
theorem coprime_split (γ : Int × Int) (m n : Nat) (s t : Int) (hγ : gn γ = Int.ofNat ((m + 1) * (n + 1)))
    (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1) :
    ∃ α β, γ = (Cyclo4.cyc4 LibInt.intR).mul α β ∧ gn α = Int.ofNat (m + 1) ∧ gn β = Int.ofNat (n + 1) := by
  match gcd_exists _ γ (emb (Int.ofNat (m + 1))) (Nat.le_refl _), gcd_exists _ γ (emb (Int.ofNat (n + 1))) (Nat.le_refl _) with
  | ⟨d, x, y, hd, ⟨u, hu⟩, ⟨c1, hc1⟩⟩, ⟨e, x', y', he, ⟨u', hu'⟩, ⟨c2, hc2⟩⟩ =>
    have hco : (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (emb t) c2) e) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (emb s) c1) d) = (Cyclo4.cyc4 LibInt.intR).one := by
      have h1 : (Cyclo4.cyc4 LibInt.intR).one = emb (s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1)) := by rw [hst]; rfl
      rw [h1, emb_add, ← emb_mul, ← emb_mul, hc1, hc2]; lib_ring
    -- e | u, so γ = d e v
    match euclid_coprime e d u _ _ hco ⟨u', by rw [← hu, hu']⟩ with
    | ⟨v, hv⟩ =>
    have hγdev : γ = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul d e) v := by rw [hu, hv]; lib_ring
    -- γ | d e
    have hmn : (Cyclo4.cyc4 LibInt.intR).mul γ (cj γ) = emb (Int.ofNat (m + 1) * Int.ofNat (n + 1)) := by
      rw [mul_cj, hγ]; rfl
    have hW : (Cyclo4.cyc4 LibInt.intR).mul d e = (Cyclo4.cyc4 LibInt.intR).mul γ ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul x x') γ) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul x y') (emb (Int.ofNat (n + 1))))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul y x') (emb (Int.ofNat (m + 1)))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul y y') (cj γ)))) := by
      rw [hd, he]
      have : (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul y y') ((Cyclo4.cyc4 LibInt.intR).mul γ (cj γ)) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul y y') ((Cyclo4.cyc4 LibInt.intR).mul (emb (Int.ofNat (m + 1))) (emb (Int.ofNat (n + 1)))) := by rw [hmn, emb_mul]
      calc (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul x γ) ((Cyclo4.cyc4 LibInt.intR).mul y (emb (Int.ofNat (m + 1))))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul x' γ) ((Cyclo4.cyc4 LibInt.intR).mul y' (emb (Int.ofNat (n + 1)))))
          = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul γ ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul x x') γ) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul x y') (emb (Int.ofNat (n + 1))))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul y x') (emb (Int.ofNat (m + 1))))))
              ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul y y') ((Cyclo4.cyc4 LibInt.intR).mul (emb (Int.ofNat (m + 1))) (emb (Int.ofNat (n + 1))))) := by lib_ring
        _ = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul γ ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul x x') γ) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul x y') (emb (Int.ofNat (n + 1))))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul y x') (emb (Int.ofNat (m + 1))))))
              ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul y y') ((Cyclo4.cyc4 LibInt.intR).mul γ (cj γ))) := by rw [this]
        _ = _ := by lib_ring
    generalize (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul x x') γ) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul x y') (emb (Int.ofNat (n + 1))))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul y x') (emb (Int.ofNat (m + 1)))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul y y') (cj γ))) = W at hW
    have hγ0 : gn γ ≠ 0 := by rw [hγ]; exact fun e => Nat.noConfusion (Int.ofNat.inj e)
    have hWv : (Cyclo4.cyc4 LibInt.intR).mul W v = (Cyclo4.cyc4 LibInt.intR).one := by
      have h0 : (Cyclo4.cyc4 LibInt.intR).mul γ ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul W v) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) = (Cyclo4.cyc4 LibInt.intR).zero := by
        rw [show (Cyclo4.cyc4 LibInt.intR).mul γ ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul W v) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul γ W) v) ((Cyclo4.cyc4 LibInt.intR).neg γ) by lib_ring, ← hW, ← hγdev]; lib_ring
      have := cancel_left γ _ hγ0 h0
      calc (Cyclo4.cyc4 LibInt.intR).mul W v = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul W v) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) (Cyclo4.cyc4 LibInt.intR).one := by lib_ring
        _ = (Cyclo4.cyc4 LibInt.intR).one := by rw [this]; lib_ring
    have hv1 : gn v = 1 := by
      have : gn W * gn v = 1 := by rw [← norm_mul, hWv]; rfl
      cases int_unit _ _ (by rw [show gn v * gn W = gn W * gn v by lib_int]; exact this) with
      | inl h => exact h
      | inr h => exact absurd h (gn_nonneg_one v)
    -- norms
    have hN : gn d * gn e = Int.ofNat (m + 1) * Int.ofNat (n + 1) := by
      have := congrArg gn hγdev
      rw [norm_mul, norm_mul, hv1, hγ] at this
      rw [show gn d * gn e = gn d * gn e * 1 by lib_int, ← this]; rfl
    have hdm : ∃ a, Int.ofNat (m + 1) = gn d * a := by
      have k1 : Int.ofNat (m + 1) * Int.ofNat (m + 1) = gn d * gn c1 := by rw [← gn_emb, hc1, norm_mul]
      have k2 : Int.ofNat (m + 1) * Int.ofNat (n + 1) = gn d * gn u := by show Int.ofNat ((m + 1) * (n + 1)) = _; rw [← hγ, hu, norm_mul]
      exact ⟨s * gn c1 + t * gn u, by
        calc Int.ofNat (m + 1) = Int.ofNat (m + 1) * (s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1)) := by rw [hst]; lib_int
          _ = s * (Int.ofNat (m + 1) * Int.ofNat (m + 1)) + t * (Int.ofNat (m + 1) * Int.ofNat (n + 1)) := by lib_int
          _ = gn d * (s * gn c1 + t * gn u) := by rw [k1, k2]; lib_int⟩
    have hen' : ∃ b, Int.ofNat (n + 1) = gn e * b := by
      have k1 : Int.ofNat (n + 1) * Int.ofNat (n + 1) = gn e * gn c2 := by rw [← gn_emb, hc2, norm_mul]
      have k2 : Int.ofNat (m + 1) * Int.ofNat (n + 1) = gn e * gn u' := by show Int.ofNat ((m + 1) * (n + 1)) = _; rw [← hγ, hu', norm_mul]
      exact ⟨t * gn c2 + s * gn u', by
        calc Int.ofNat (n + 1) = Int.ofNat (n + 1) * (s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1)) := by rw [hst]; lib_int
          _ = t * (Int.ofNat (n + 1) * Int.ofNat (n + 1)) + s * (Int.ofNat (m + 1) * Int.ofNat (n + 1)) := by lib_int
          _ = gn e * (t * gn c2 + s * gn u') := by rw [k1, k2]; lib_int⟩
    match hdm, hen' with
    | ⟨a, ha⟩, ⟨b, hb⟩ =>
      have hab : a * b = 1 := by
        have h0 : (gn d * gn e) * (a * b + -1) = 0 := by
          rw [show (gn d * gn e) * (a * b + -1) = (gn d * a) * (gn e * b) + -(gn d * gn e) by lib_int, ← ha, ← hb, hN]; lib_int
        cases int_noZD _ _ h0 with
        | inl e0 => exact absurd (by rw [hN] at e0; exact e0) (fun e1 : Int.ofNat (m + 1) * Int.ofNat (n + 1) = 0 => Nat.noConfusion (Int.ofNat.inj e1))
        | inr e0 => calc a * b = (a * b + -1) + 1 := by lib_int
            _ = 1 := by rw [e0]; rfl
      have pos : ∀ (k : Nat) (z : Int × Int) (c : Int), Int.ofNat (k + 1) = gn z * c → c = 1 ∨ c = -1 → c = 1 := fun k z c h hc => by
        cases hc with
        | inl h1 => exact h1
        | inr h1 =>
          exfalso
          rw [h1, ← nrm_cast] at h
          have : Int.ofNat (k + 1) + Int.ofNat (nrm z) = 0 := by rw [h]; lib_int
          have h2 : k + nrm z + 1 = 0 := by rw [show k + nrm z + 1 = k + 1 + nrm z by lib_nat]; exact Int.ofNat.inj (show Int.ofNat (k + 1 + nrm z) = Int.ofNat 0 from this)
          exact Nat.noConfusion h2
      have a1 := pos m d a ha (int_unit a b hab)
      have b1 := pos n e b hb (int_unit b a (by rw [show b * a = a * b by lib_int]; exact hab))
      refine ⟨d, (Cyclo4.cyc4 LibInt.intR).mul e v, by rw [hγdev]; lib_ring, by rw [ha, a1]; lib_int, by rw [norm_mul, hv1, hb, b1]⟩

end GaussCoprime

#print axioms GaussCoprime.gn_emb
#print axioms GaussCoprime.emb_mul
#print axioms GaussCoprime.gn_dvd
#print axioms GaussCoprime.int_unit
#print axioms GaussCoprime.emb_add
#print axioms GaussCoprime.gn_zero_imp
#print axioms GaussCoprime.cancel_left
#print axioms GaussCoprime.coprime_split
