/-
  lang/FermatInert3 — T47/T50, cycle 619: **27a at the primes p ≡ 2 (mod 3)**: a_p = 0 = c(p).

    en_mod3        N(a + bω) = a² − ab + b² is never ≡ 2 (mod 3)                      (residues of a, b mod 3)
    cw3_zero       c_W(n) = 0 for every n ≡ 2 (mod 3) and every weight W               (no α of norm n)
    ones_allZ      Σ_{x ∈ 𝔽_p} 1 = p
    fermat_inert   p = 3t + 2 prime: #{x³ + y³ = 1}(𝔽_p) = p        (x ↦ x³ is a bijection, CMEisen.cube_inv/inv_cube)
    fermat27_inert #{x³ + y³ = z³}(ℙ²(𝔽_p)) = p + 1 = p + 1 − c(p)    (one point at infinity: x = −y)
  With FermatHecke (p ≡ 1 mod 3) this gives a_p(27a) = c(p) at every prime p ≠ 3.
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.FermatHecke
import W1.lang.CMEisen

namespace FermatInert3

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius EisEuclid EisPrim HeckeMult3

/-- N(z) ≢ 2 (mod 3). -/
theorem en_mod3 (z : Int × Int) (k : Int) (h : en z = 3 * k + 2) : False := by
  obtain ⟨a, b⟩ := z
  have hn : a * a + -(a * b) + b * b = 3 * k + 2 := h
  obtain ⟨e, he⟩ := res3 a
  obtain ⟨f, hf⟩ := res3 b
  have r0 : ∀ K : Int, a * a + -(a * b) + b * b = 3 * K → False := fun K hK =>
    (no3 (K + -k)).2 (by
      calc 3 * (K + -k) = 3 * K + -(3 * k + 2) + 2 := by lib_int
        _ = 2 := by rw [← hK, ← hn]; lib_int)
  have r1 : ∀ K : Int, a * a + -(a * b) + b * b = 3 * K + 1 → False := fun K hK =>
    (no3 (K + -k)).1 (by
      calc 3 * (K + -k) = (3 * K + 1) + -(3 * k + 2) + 1 := by lib_int
        _ = 1 := by rw [← hK, ← hn]; lib_int)
  rcases he with ha | ha | ha <;> rcases hf with hb | hb | hb
  · exact r0 (3 * (e * e + -(e * f) + f * f)) (by rw [ha, hb]; lib_int)
  · exact r1 (3 * (e * e + -(e * f) + f * f) + -e + 2 * f) (by rw [ha, hb]; lib_int)
  · exact r1 (3 * (e * e + -(e * f) + f * f) + e + -(2 * f)) (by rw [ha, hb]; lib_int)
  · exact r1 (3 * (e * e + -(e * f) + f * f) + 2 * e + -f) (by rw [ha, hb]; lib_int)
  · exact r1 (3 * (e * e + -(e * f) + f * f) + e + f) (by rw [ha, hb]; lib_int)
  · exact r0 (3 * (e * e + -(e * f) + f * f) + 3 * e + -(3 * f) + 1) (by rw [ha, hb]; lib_int)
  · exact r1 (3 * (e * e + -(e * f) + f * f) + -(2 * e) + f) (by rw [ha, hb]; lib_int)
  · exact r0 (3 * (e * e + -(e * f) + f * f) + -(3 * e) + 3 * f + 1) (by rw [ha, hb]; lib_int)
  · exact r1 (3 * (e * e + -(e * f) + f * f) + -e + -f) (by rw [ha, hb]; lib_int)

/-- **c_W(n) = 0 for n ≡ 2 (mod 3).** -/
theorem cw3_zero (W : Int × Int → Int × Int) (n : Nat) (k : Int) (hn : Int.ofNat n = 3 * k + 2) : cw3 W n = (Cyclo3.cyc3 LibInt.intR).zero := by
  unfold cw3
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun _ => (Cyclo3.cyc3 LibInt.intR).zero) (fun z => by
    rw [I3_neg _ _ (fun h => en_mod3 z k (h.1.trans hn))]; lib_ring)]
  exact zsum3 _

variable (t : Nat)

theorem ones_allZ (m : Nat) : ∀ k, sumK LibInt.intR (fun _ => (1 : Int)) (CMInert.allZ m k) = Int.ofNat k
  | 0 => rfl
  | k + 1 => by
    show sumK LibInt.intR (fun _ => (1 : Int)) (CMInert.allZ m k ++ [mk m k]) = _
    rw [sumK_append, ones_allZ m k]
    show Int.ofNat k + (1 + 0) = Int.ofNat k + 1; lib_int

/-- **#{x³ + y³ = 1}(𝔽_p) = p for p = 3t + 2.** -/
theorem fermat_inert (hpr : ∀ d, Dv d (3 * t + 1 + 1) → d = 1 ∨ d = 3 * t + 1 + 1) :
    sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (3 * t + 1)).add (pw (ring (3 * t + 1)) x 3) (pw (ring (3 * t + 1)) y 3)) (ring (3 * t + 1)).one)
      (CMInert.allZ (3 * t + 1) (3 * t + 1 + 1))) (CMInert.allZ (3 * t + 1) (3 * t + 1 + 1)) = Int.ofNat (3 * t + 1 + 1) := by
  have he : 3 * (2 * t + 1) = 2 * (3 * t + 1) + 1 := by lib_nat
  have cube : ∀ G : Zp (3 * t + 1) → Int, sumK LibInt.intR (fun x => G (pw (ring (3 * t + 1)) x 3)) (CMInert.allZ (3 * t + 1) (3 * t + 1 + 1)) =
      sumK LibInt.intR G (CMInert.allZ (3 * t + 1) (3 * t + 1 + 1)) := fun G =>
    reindex LibInt.intR _ (CMInert.complete_allZ (3 * t + 1) LibInt.intR) (fun x => pw (ring (3 * t + 1)) x 3) (fun x => pw (ring (3 * t + 1)) x (2 * t + 1))
      (CMEisen.cube_inv (3 * t) hpr _ he) (CMEisen.inv_cube (3 * t) hpr _ he) G
  rw [sumK_ext LibInt.intR _ _ (fun x => cube (fun y => delta LibInt.intR ((ring (3 * t + 1)).add (pw (ring (3 * t + 1)) x 3) y) (ring (3 * t + 1)).one))]
  rw [cube (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (3 * t + 1)).add x y) (ring (3 * t + 1)).one) (CMInert.allZ (3 * t + 1) (3 * t + 1 + 1)))]
  rw [sumK_ext LibInt.intR _ (fun _ => (1 : Int)) (fun x => by
    rw [sumK_ext LibInt.intR _ (fun y => delta LibInt.intR y ((ring (3 * t + 1)).add (ring (3 * t + 1)).one ((ring (3 * t + 1)).neg x))) (fun y => by
      unfold delta
      by_cases hy : (ring (3 * t + 1)).add x y = (ring (3 * t + 1)).one
      · rw [ite_pos' _ _ hy, ite_pos' _ _ (by rw [← hy]; lib_ring)]
      · rw [ite_neg' _ _ hy, ite_neg' _ _ (fun e => hy (by rw [e]; lib_ring))])]
    exact CMInert.complete_allZ (3 * t + 1) LibInt.intR _)]
  exact ones_allZ (3 * t + 1) _

/-- **27a at p ≡ 2 (mod 3)**: #E(𝔽_p) = (affine count) + 1 = p + 1 − c(p), c(p) = 0. -/
theorem fermat27_inert (hpr : ∀ d, Dv d (3 * t + 1 + 1) → d = 1 ∨ d = 3 * t + 1 + 1) :
    sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (3 * t + 1)).add (pw (ring (3 * t + 1)) x 3) (pw (ring (3 * t + 1)) y 3)) (ring (3 * t + 1)).one)
      (CMInert.allZ (3 * t + 1) (3 * t + 1 + 1))) (CMInert.allZ (3 * t + 1) (3 * t + 1 + 1)) + 1 =
      Int.ofNat (3 * t + 1 + 1) + 1 - (cw3 (fun z => z) (3 * t + 1 + 1)).1 := by
  rw [fermat_inert t hpr, cw3_zero _ _ (Int.ofNat t) rfl]
  show _ = Int.ofNat (3 * t + 1 + 1) + 1 - 0; lib_int

end FermatInert3

#print axioms FermatInert3.en_mod3
#print axioms FermatInert3.cw3_zero
#print axioms FermatInert3.ones_allZ
#print axioms FermatInert3.fermat_inert
#print axioms FermatInert3.fermat27_inert
