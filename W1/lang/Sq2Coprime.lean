/-
  lang/Sq2Coprime — T48/T50, cycle 627: splitting by coprime norms in ℤ[√−2].

  If N(γ) = mn with sm + tn = 1 (m, n ≥ 1), then γ = αβ with N(α) = m, N(β) = n (N(a + b√−2) = a² + 2b²):
  α = gcd(γ, m), e = gcd(γ, n) (Sq2Euclid.egcd_exists), αe | γ by Euclid's lemma, γ | αe since mn = γγ̄, so γ = αe·v with v a unit;
  then N(α) | m, N(e) | n and N(α)N(e) = mn give N(α) = m. (Port of GaussCoprime.coprime_split.)
    en_emb, emb_mul, en_dvd, emb_add, en_zero_imp, cancel_left, en_nonneg_one, ecoprime_split
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Sq2Euclid
import W1.lang.GaussCoprime

namespace Sq2Coprime

open FTAChain DetChain LibInt Sq2Euclid

def emb (m : Int) : Int × Int := (m, 0)

theorem en_emb (m : Int) : en (emb m) = m * m := by show m * m + 2 * (0 * 0) = m * m; lib_int

theorem emb_mul (a b : Int) : (Quad.quad LibInt.intR (-2)).mul (emb a) (emb b) = emb (a * b) := by
  apply Prod.ext
  · show a * b + -2 * (0 * 0) = a * b; lib_int
  · show a * 0 + 0 * b = 0; lib_int

theorem en_dvd (d γ : Int × Int) (h : Dvd' d γ) : ∃ k, en γ = en d * k :=
  match h with
  | ⟨c, hc⟩ => ⟨en c, by rw [hc, en_mul]⟩

theorem emb_add (a b : Int) : emb (a + b) = (Quad.quad LibInt.intR (-2)).add (emb a) (emb b) := by
  apply Prod.ext
  · rfl
  · show (0 : Int) = 0 + 0; rfl

theorem en_zero_imp (z : Int × Int) (h : en z = 0) : z = (Quad.quad LibInt.intR (-2)).zero := by
  apply nrm_zero
  apply Int.ofNat.inj
  rw [nrm_cast]; exact h

theorem cancel_left (γ z : Int × Int) (hγ : en γ ≠ 0) (h : (Quad.quad LibInt.intR (-2)).mul γ z = (Quad.quad LibInt.intR (-2)).zero) : z = (Quad.quad LibInt.intR (-2)).zero := by
  have : en γ * en z = 0 := by rw [← en_mul, h]; rfl
  cases int_noZD _ _ this with
  | inl e => exact absurd e hγ
  | inr e => exact en_zero_imp z e

theorem en_nonneg_one (z : Int × Int) (h : en z = -1) : False := by
  rw [← nrm_cast] at h
  exact Int.noConfusion h

/-- **Coprime splitting**: N(γ) = mn, sm + tn = 1 ⇒ γ = αβ with N(α) = m, N(β) = n. -/
theorem ecoprime_split (γ : Int × Int) (m n : Nat) (s t : Int) (hγ : en γ = Int.ofNat ((m + 1) * (n + 1)))
    (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1) :
    ∃ α β, γ = (Quad.quad LibInt.intR (-2)).mul α β ∧ en α = Int.ofNat (m + 1) ∧ en β = Int.ofNat (n + 1) := by
  match egcd_exists _ γ (emb (Int.ofNat (m + 1))) (Nat.le_refl _), egcd_exists _ γ (emb (Int.ofNat (n + 1))) (Nat.le_refl _) with
  | ⟨d, x, y, hd, ⟨u, hu⟩, ⟨c1, hc1⟩⟩, ⟨e, x', y', he, ⟨u', hu'⟩, ⟨c2, hc2⟩⟩ =>
    have hco : (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (emb t) c2) e) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (emb s) c1) d) = (Quad.quad LibInt.intR (-2)).one := by
      have h1 : (Quad.quad LibInt.intR (-2)).one = emb (s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1)) := by rw [hst]; rfl
      rw [h1, emb_add, ← emb_mul, ← emb_mul, hc1, hc2]; lib_ring
    -- e | u, so γ = d e v
    match eeuclid e d u _ _ hco ⟨u', by rw [← hu, hu']⟩ with
    | ⟨v, hv⟩ =>
    have hγdev : γ = (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul d e) v := by rw [hu, hv]; lib_ring
    -- γ | d e
    have hmn : (Quad.quad LibInt.intR (-2)).mul γ (cj γ) = emb (Int.ofNat (m + 1) * Int.ofNat (n + 1)) := by
      rw [mul_cj, hγ]; rfl
    have hW : (Quad.quad LibInt.intR (-2)).mul d e = (Quad.quad LibInt.intR (-2)).mul γ ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul x x') γ) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul x y') (emb (Int.ofNat (n + 1))))) ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul y x') (emb (Int.ofNat (m + 1)))) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul y y') (cj γ)))) := by
      rw [hd, he]
      have : (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul y y') ((Quad.quad LibInt.intR (-2)).mul γ (cj γ)) = (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul y y') ((Quad.quad LibInt.intR (-2)).mul (emb (Int.ofNat (m + 1))) (emb (Int.ofNat (n + 1)))) := by rw [hmn, emb_mul]
      calc (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul x γ) ((Quad.quad LibInt.intR (-2)).mul y (emb (Int.ofNat (m + 1))))) ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul x' γ) ((Quad.quad LibInt.intR (-2)).mul y' (emb (Int.ofNat (n + 1)))))
          = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul γ ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul x x') γ) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul x y') (emb (Int.ofNat (n + 1))))) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul y x') (emb (Int.ofNat (m + 1))))))
              ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul y y') ((Quad.quad LibInt.intR (-2)).mul (emb (Int.ofNat (m + 1))) (emb (Int.ofNat (n + 1))))) := by lib_ring
        _ = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul γ ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul x x') γ) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul x y') (emb (Int.ofNat (n + 1))))) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul y x') (emb (Int.ofNat (m + 1))))))
              ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul y y') ((Quad.quad LibInt.intR (-2)).mul γ (cj γ))) := by rw [this]
        _ = _ := by lib_ring
    generalize (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul x x') γ) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul x y') (emb (Int.ofNat (n + 1))))) ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul y x') (emb (Int.ofNat (m + 1)))) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul y y') (cj γ))) = W at hW
    have hγ0 : en γ ≠ 0 := by rw [hγ]; exact fun e => Nat.noConfusion (Int.ofNat.inj e)
    have hWv : (Quad.quad LibInt.intR (-2)).mul W v = (Quad.quad LibInt.intR (-2)).one := by
      have h0 : (Quad.quad LibInt.intR (-2)).mul γ ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul W v) ((Quad.quad LibInt.intR (-2)).neg (Quad.quad LibInt.intR (-2)).one)) = (Quad.quad LibInt.intR (-2)).zero := by
        rw [show (Quad.quad LibInt.intR (-2)).mul γ ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul W v) ((Quad.quad LibInt.intR (-2)).neg (Quad.quad LibInt.intR (-2)).one)) = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul γ W) v) ((Quad.quad LibInt.intR (-2)).neg γ) by lib_ring, ← hW, ← hγdev]; lib_ring
      have := cancel_left γ _ hγ0 h0
      calc (Quad.quad LibInt.intR (-2)).mul W v = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul W v) ((Quad.quad LibInt.intR (-2)).neg (Quad.quad LibInt.intR (-2)).one)) (Quad.quad LibInt.intR (-2)).one := by lib_ring
        _ = (Quad.quad LibInt.intR (-2)).one := by rw [this]; lib_ring
    have hv1 : en v = 1 := by
      have : en W * en v = 1 := by rw [← en_mul, hWv]; rfl
      cases GaussCoprime.int_unit _ _ (by rw [show en v * en W = en W * en v by lib_int]; exact this) with
      | inl h => exact h
      | inr h => exact absurd h (en_nonneg_one v)
    -- norms
    have hN : en d * en e = Int.ofNat (m + 1) * Int.ofNat (n + 1) := by
      have := congrArg en hγdev
      rw [en_mul, en_mul, hv1, hγ] at this
      rw [show en d * en e = en d * en e * 1 by lib_int, ← this]; rfl
    have hdm : ∃ a, Int.ofNat (m + 1) = en d * a := by
      have k1 : Int.ofNat (m + 1) * Int.ofNat (m + 1) = en d * en c1 := by rw [← en_emb, hc1, en_mul]
      have k2 : Int.ofNat (m + 1) * Int.ofNat (n + 1) = en d * en u := by show Int.ofNat ((m + 1) * (n + 1)) = _; rw [← hγ, hu, en_mul]
      exact ⟨s * en c1 + t * en u, by
        calc Int.ofNat (m + 1) = Int.ofNat (m + 1) * (s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1)) := by rw [hst]; lib_int
          _ = s * (Int.ofNat (m + 1) * Int.ofNat (m + 1)) + t * (Int.ofNat (m + 1) * Int.ofNat (n + 1)) := by lib_int
          _ = en d * (s * en c1 + t * en u) := by rw [k1, k2]; lib_int⟩
    have hen' : ∃ b, Int.ofNat (n + 1) = en e * b := by
      have k1 : Int.ofNat (n + 1) * Int.ofNat (n + 1) = en e * en c2 := by rw [← en_emb, hc2, en_mul]
      have k2 : Int.ofNat (m + 1) * Int.ofNat (n + 1) = en e * en u' := by show Int.ofNat ((m + 1) * (n + 1)) = _; rw [← hγ, hu', en_mul]
      exact ⟨t * en c2 + s * en u', by
        calc Int.ofNat (n + 1) = Int.ofNat (n + 1) * (s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1)) := by rw [hst]; lib_int
          _ = t * (Int.ofNat (n + 1) * Int.ofNat (n + 1)) + s * (Int.ofNat (m + 1) * Int.ofNat (n + 1)) := by lib_int
          _ = en e * (t * en c2 + s * en u') := by rw [k1, k2]; lib_int⟩
    match hdm, hen' with
    | ⟨a, ha⟩, ⟨b, hb⟩ =>
      have hab : a * b = 1 := by
        have h0 : (en d * en e) * (a * b + -1) = 0 := by
          rw [show (en d * en e) * (a * b + -1) = (en d * a) * (en e * b) + -(en d * en e) by lib_int, ← ha, ← hb, hN]; lib_int
        cases int_noZD _ _ h0 with
        | inl e0 => exact absurd (by rw [hN] at e0; exact e0) (fun e1 : Int.ofNat (m + 1) * Int.ofNat (n + 1) = 0 => Nat.noConfusion (Int.ofNat.inj e1))
        | inr e0 => calc a * b = (a * b + -1) + 1 := by lib_int
            _ = 1 := by rw [e0]; rfl
      have pos : ∀ (k : Nat) (z : Int × Int) (c : Int), Int.ofNat (k + 1) = en z * c → c = 1 ∨ c = -1 → c = 1 := fun k z c h hc => by
        cases hc with
        | inl h1 => exact h1
        | inr h1 =>
          exfalso
          rw [h1, ← nrm_cast] at h
          have : Int.ofNat (k + 1) + Int.ofNat (nrm z) = 0 := by rw [h]; lib_int
          have h2 : k + nrm z + 1 = 0 := by rw [show k + nrm z + 1 = k + 1 + nrm z by lib_nat]; exact Int.ofNat.inj (show Int.ofNat (k + 1 + nrm z) = Int.ofNat 0 from this)
          exact Nat.noConfusion h2
      have a1 := pos m d a ha (GaussCoprime.int_unit a b hab)
      have b1 := pos n e b hb (GaussCoprime.int_unit b a (by rw [show b * a = a * b by lib_int]; exact hab))
      refine ⟨d, (Quad.quad LibInt.intR (-2)).mul e v, by rw [hγdev]; lib_ring, by rw [ha, a1]; lib_int, by rw [en_mul, hv1, hb, b1]⟩

end Sq2Coprime

#print axioms Sq2Coprime.en_emb
#print axioms Sq2Coprime.emb_mul
#print axioms Sq2Coprime.en_dvd
#print axioms Sq2Coprime.emb_add
#print axioms Sq2Coprime.en_zero_imp
#print axioms Sq2Coprime.cancel_left
#print axioms Sq2Coprime.en_nonneg_one
#print axioms Sq2Coprime.ecoprime_split
