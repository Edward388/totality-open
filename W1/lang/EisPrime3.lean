/-
  lang/EisPrime3 — T50, cycle 616: elements of prime norm are prime in ℤ[ω], and the factorisation above a split prime.

  π ∈ ℤ[ω] with N(π) = p prime:
    eprime_div    π | xy ⇒ π | x ∨ π | y                  (gcd(π, x) has norm 1 or p; EisEuclid.eeuclid)
    cj_mul, cj_cj conjugation is a ring involution
    factor3       N(α) = p^k ⇒ α = u π^j π̄^l, N(u) = 1, j + l = k      (p = ππ̄ | αᾱ, induction on k)
    primary_only3 π, α ≡ 1 (mod 3), N(α) = p^k ⇒ α = π^j π̄^l, j + l = k     (EisUnique3.unit_one3)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.HeckeMult3

namespace EisPrime3

open FTAChain DetChain LibInt EisEuclid EisPrim EisUnique3 Frobenius

variable (P : Nat)

theorem nrm_mul (x y : Int × Int) : nrm ((Cyclo3.cyc3 LibInt.intR).mul x y) = nrm x * nrm y :=
  Int.ofNat.inj (by show Int.ofNat _ = Int.ofNat (nrm x) * Int.ofNat (nrm y); rw [nrm_cast, nrm_cast, nrm_cast, en_mul])

theorem unit_inv (u : Int × Int) (h : nrm u = 1) : (Cyclo3.cyc3 LibInt.intR).mul u (cj u) = (Cyclo3.cyc3 LibInt.intR).one := by
  rw [mul_cj, ← nrm_cast, h]; rfl

/-- **An element of prime norm is prime.** -/
theorem eprime_div (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (x y : Int × Int)
    (h : Dvd' π ((Cyclo3.cyc3 LibInt.intR).mul x y)) : Dvd' π x ∨ Dvd' π y := by
  match egcd_exists _ π x (Nat.le_refl _) with
  | ⟨d, X, Y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
    have hdc : nrm d * nrm c1 = P + 1 + 1 := by rw [← nrm_mul, ← hc1, hπ]
    cases hp (nrm d) ⟨nrm c1, by rw [← hdc]; lib_nat⟩ with
    | inl h1 =>
      refine Or.inr (eeuclid π x y ((Cyclo3.cyc3 LibInt.intR).mul (cj d) X) ((Cyclo3.cyc3 LibInt.intR).mul (cj d) Y) ?_ h)
      rw [show (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cj d) X) π) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cj d) Y) x)
          = (Cyclo3.cyc3 LibInt.intR).mul (cj d) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul X π) ((Cyclo3.cyc3 LibInt.intR).mul Y x)) by lib_ring,
        ← hd, (Cyclo3.cyc3 LibInt.intR).mul_comm, unit_inv d h1]
    | inr h1 =>
      have nc : nrm c1 = 1 := by
        have e : (P + 1 + 1) * nrm c1 = (P + 1 + 1) * 1 := by rw [← h1, hdc, h1]; lib_nat
        exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) e
      refine Or.inl ⟨(Cyclo3.cyc3 LibInt.intR).mul (cj c1) c2, ?_⟩
      have hd' : d = (Cyclo3.cyc3 LibInt.intR).mul π (cj c1) := by
        rw [hc1]
        calc d = (Cyclo3.cyc3 LibInt.intR).mul d (Cyclo3.cyc3 LibInt.intR).one := by lib_ring
          _ = _ := by rw [← unit_inv c1 nc]; lib_ring
      rw [hc2, hd']; lib_ring

theorem cj_mul (x y : Int × Int) : cj ((Cyclo3.cyc3 LibInt.intR).mul x y) = (Cyclo3.cyc3 LibInt.intR).mul (cj x) (cj y) := by
  apply Prod.ext
  · show (x.1 * y.1 + -(x.2 * y.2)) + -(x.1 * y.2 + x.2 * y.1 + -(x.2 * y.2)) = (x.1 + -x.2) * (y.1 + -y.2) + -(-x.2 * -y.2)
    lib_int
  · show -(x.1 * y.2 + x.2 * y.1 + -(x.2 * y.2)) = (x.1 + -x.2) * -y.2 + -x.2 * (y.1 + -y.2) + -(-x.2 * -y.2)
    lib_int

theorem cj_cj (z : Int × Int) : cj (cj z) = z := by
  apply Prod.ext
  · show (z.1 + -z.2) + - -z.2 = z.1; lib_int
  · show - -z.2 = z.2; lib_int

theorem nrm_cj (z : Int × Int) : nrm (cj z) = nrm z := by unfold nrm; rw [en_cj]

theorem nrm_one_eq (z : Int × Int) (h : nrm z = 1) : en z = 1 := by rw [← nrm_cast, h]; rfl

/-- **Factorisation above a split prime.** -/
theorem factor3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) : ∀ k (α : Int × Int),
    nrm α = (P + 1 + 1) ^ k → ∃ u j l, nrm u = 1 ∧ j + l = k ∧
      α = (Cyclo3.cyc3 LibInt.intR).mul u ((Cyclo3.cyc3 LibInt.intR).mul (pw (Cyclo3.cyc3 LibInt.intR) π j) (pw (Cyclo3.cyc3 LibInt.intR) (cj π) l))
  | 0, α, h => ⟨α, 0, 0, h, rfl, by show α = (Cyclo3.cyc3 LibInt.intR).mul α ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).one); lib_ring⟩
  | k + 1, α, h => by
    -- π | α ᾱ
    have hdiv : Dvd' π ((Cyclo3.cyc3 LibInt.intR).mul α (cj α)) := by
      refine ⟨(Cyclo3.cyc3 LibInt.intR).mul (cj π) (Int.ofNat ((P + 1 + 1) ^ k), 0), ?_⟩
      rw [mul_cj, ← nrm_cast, h]
      rw [show (Cyclo3.cyc3 LibInt.intR).mul π ((Cyclo3.cyc3 LibInt.intR).mul (cj π) (Int.ofNat ((P + 1 + 1) ^ k), 0)) =
        (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul π (cj π)) (Int.ofNat ((P + 1 + 1) ^ k), 0) by lib_ring, mul_cj, ← nrm_cast, hπ]
      apply Prod.ext
      · show Int.ofNat ((P + 1 + 1) ^ k * (P + 1 + 1)) = Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) ^ k) + -(0 * 0)
        show Int.ofNat ((P + 1 + 1) ^ k) * Int.ofNat (P + 1 + 1) = _; lib_int
      · show (0 : Int) = Int.ofNat (P + 1 + 1) * 0 + 0 * Int.ofNat ((P + 1 + 1) ^ k) + -(0 * 0); lib_int
    have cancel : ∀ β : Int × Int, nrm ((Cyclo3.cyc3 LibInt.intR).mul π β) = (P + 1 + 1) ^ (k + 1) → nrm β = (P + 1 + 1) ^ k := fun β hb => by
      rw [nrm_mul, hπ] at hb
      exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) (hb.trans (Nat.mul_comm ((P + 1 + 1) ^ k) (P + 1 + 1)))
    cases eprime_div P hp π hπ α (cj α) hdiv with
    | inl hα =>
      obtain ⟨β, hβ⟩ := hα
      obtain ⟨u, j, l, hu, hjl, he⟩ := factor3 hp π hπ k β (cancel β (by rw [← hβ]; exact h))
      refine ⟨u, j + 1, l, hu, by rw [← hjl]; lib_nat, ?_⟩
      rw [hβ, he]; show _ = (Cyclo3.cyc3 LibInt.intR).mul u ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (pw (Cyclo3.cyc3 LibInt.intR) π j) π) _); lib_ring
    | inr hα =>
      obtain ⟨β, hβ⟩ := hα
      have hα' : α = (Cyclo3.cyc3 LibInt.intR).mul (cj π) (cj β) := by rw [← cj_mul, ← hβ, cj_cj]
      have hb : nrm (cj β) = (P + 1 + 1) ^ k := by
        rw [nrm_cj]; apply cancel
        rw [← hβ, nrm_cj]; exact h
      obtain ⟨u, j, l, hu, hjl, he⟩ := factor3 hp π hπ k (cj β) hb
      refine ⟨u, j, l + 1, hu, by rw [← hjl]; lib_nat, ?_⟩
      rw [hα', he]; show _ = (Cyclo3.cyc3 LibInt.intR).mul u ((Cyclo3.cyc3 LibInt.intR).mul _ ((Cyclo3.cyc3 LibInt.intR).mul (pw (Cyclo3.cyc3 LibInt.intR) (cj π) l) (cj π))); lib_ring

theorem prim3_cj (z : Int × Int) (h : Prim3 z) : Prim3 (cj z) := by
  obtain ⟨e, f, h1, h2⟩ := h
  exact ⟨e + -f, -f, by show z.1 + -z.2 = _; rw [h1, h2]; lib_int, by show -z.2 = _; rw [h2]; lib_int⟩

theorem prim3_one : Prim3 (Cyclo3.cyc3 LibInt.intR).one := ⟨0, 0, rfl, rfl⟩

theorem prim3_pow (z : Int × Int) (h : Prim3 z) : ∀ j, Prim3 (pw (Cyclo3.cyc3 LibInt.intR) z j)
  | 0 => prim3_one
  | j + 1 => prim3_mul _ _ (prim3_pow z h j) h

/-- **The primary elements of norm p^k are the π^j π̄^l.** -/
theorem primary_only3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim3 π)
    (k : Nat) (α : Int × Int) (hα : nrm α = (P + 1 + 1) ^ k) (pα : Prim3 α) :
    ∃ j l, j + l = k ∧ α = (Cyclo3.cyc3 LibInt.intR).mul (pw (Cyclo3.cyc3 LibInt.intR) π j) (pw (Cyclo3.cyc3 LibInt.intR) (cj π) l) := by
  obtain ⟨u, j, l, hu, hjl, he⟩ := factor3 P hp π hπ k α hα
  have pw' := prim3_mul _ _ (prim3_pow π pπ j) (prim3_pow (cj π) (prim3_cj π pπ) l)
  have u1 := unit_one3 u _ (nrm_one_eq u hu) pw' (by rw [← he]; exact pα)
  exact ⟨j, l, hjl, by rw [he, u1]; lib_ring⟩

end EisPrime3

#print axioms EisPrime3.nrm_mul
#print axioms EisPrime3.unit_inv
#print axioms EisPrime3.eprime_div
#print axioms EisPrime3.cj_mul
#print axioms EisPrime3.cj_cj
#print axioms EisPrime3.nrm_cj
#print axioms EisPrime3.nrm_one_eq
#print axioms EisPrime3.factor3
#print axioms EisPrime3.prim3_cj
#print axioms EisPrime3.prim3_one
#print axioms EisPrime3.prim3_pow
#print axioms EisPrime3.primary_only3
