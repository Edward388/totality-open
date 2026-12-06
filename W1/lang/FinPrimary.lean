/-
  lang/FinPrimary — T43, cycle 86: the exact sign for y² = x³ − x over every finite field 𝔽_q containing i.

    primary_of_mod8   a² + v² = 7 + 2a + 8X  ⇒  v even and a + v ≡ 1 (mod 4)   (pure integer lemma)
    fin_ap_primary    ∃ a b ∈ ℤ, a² + b² = q, a + b i primary, −Σ_x χ(x³ − x) = 2a
  With FinTrace (Σ = ±2u, q = u² + v², Σ ≡ 7 − q mod 8): the Frobenius trace of y² = x³ − x over 𝔽_q is ψ(π) + ψ(π̄) = 2 Re π
  for the primary Gaussian integer π of norm q — the Hecke character of ℚ(i) at every prime power q ≡ 1 (mod 4)
  (q = p, p², …), generalising SignCM3.ap_primary from 𝔽_p.

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.FinTrace
import W1.lang.SignCM3

namespace FinPrimary

open YMChain FiniteRecChain FinField FinConic FinMoment

theorem two_cancel (x y : Int) (h : 2 * x = 2 * y) : x = y := CubicTrace.cancel_N 2 (fun e => Nat.noConfusion e) x y h

theorem primary_of_mod8 (a v X : Int) (h : a * a + v * v = 7 + 2 * a + 8 * X) :
    (∃ c, v = 2 * c) ∧ ∃ t, a + v - 1 = 4 * t := by
  match GaussInt.int_even_odd a, GaussInt.int_even_odd v with
  | Or.inl ⟨d, hd⟩, Or.inl ⟨c, hc⟩ =>
    exfalso; rw [hd, hc] at h
    exact GaussInt.int_odd_ne_even (3 + 2 * d + 4 * X) (2 * d * d + 2 * c * c) (by rw [show 2 * (2 * d * d + 2 * c * c) = 2 * d * (2 * d) + 2 * c * (2 * c) by lib_int, h]; lib_int)
  | Or.inl ⟨d, hd⟩, Or.inr ⟨c, hc⟩ =>
    exfalso; rw [hd, hc] at h
    -- 4(d² + c² + c − d − 2X) = 6
    have h2 : 2 * (2 * (d * d + c * c + c + -1 * d + -2 * X)) = 2 * (2 * 1 + 1) := by
      rw [show 2 * (2 * (d * d + c * c + c + -1 * d + -2 * X)) = 2 * d * (2 * d) + (2 * c + 1) * (2 * c + 1) + -1 * (7 + 2 * (2 * d) + 8 * X) + 6 by lib_int, h]
      lib_int
    exact GaussInt.int_odd_ne_even 1 _ (two_cancel _ _ h2).symm
  | Or.inr ⟨d, hd⟩, Or.inr ⟨c, hc⟩ =>
    exfalso; rw [hd, hc] at h
    exact GaussInt.int_odd_ne_even (4 * X + 4 + 2 * d) (2 * d * d + 2 * d + 2 * c * c + 2 * c + 1)
      (by rw [show 2 * (2 * d * d + 2 * d + 2 * c * c + 2 * c + 1) = (2 * d + 1) * (2 * d + 1) + (2 * c + 1) * (2 * c + 1) by lib_int, h]; lib_int)
  | Or.inr ⟨d, hd⟩, Or.inl ⟨c, hc⟩ =>
    refine ⟨⟨c, hc⟩, ?_⟩
    rw [hd, hc] at h
    -- d² + c² = 2 + 2X
    have hdc : 2 * (d * d + c * c) = 2 * (2 + 2 * X) := by
      apply two_cancel
      rw [show 2 * (2 * (d * d + c * c)) = (2 * d + 1) * (2 * d + 1) + 2 * c * (2 * c) + -1 * (4 * d + 1) by lib_int, h]
      lib_int
    have hdc' := two_cancel _ _ hdc
    rw [hd, hc]
    match GaussInt.int_even_odd d, GaussInt.int_even_odd c with
    | Or.inl ⟨e, he⟩, Or.inl ⟨f, hf⟩ => exact ⟨e + f, by rw [he, hf]; lib_int⟩
    | Or.inr ⟨e, he⟩, Or.inr ⟨f, hf⟩ => exact ⟨e + f + 1, by rw [he, hf]; lib_int⟩
    | Or.inl ⟨e, he⟩, Or.inr ⟨f, hf⟩ =>
      exfalso; rw [he, hf] at hdc'
      exact GaussInt.int_odd_ne_even (2 * e * e + 2 * f * f + 2 * f) (1 + X)
        (by rw [show 2 * (2 * e * e + 2 * f * f + 2 * f) + 1 = 2 * e * (2 * e) + (2 * f + 1) * (2 * f + 1) by lib_int, hdc']; lib_int)
    | Or.inr ⟨e, he⟩, Or.inl ⟨f, hf⟩ =>
      exfalso; rw [he, hf] at hdc'
      exact GaussInt.int_odd_ne_even (2 * e * e + 2 * e + 2 * f * f) (1 + X)
        (by rw [show 2 * (2 * e * e + 2 * e + 2 * f * f) + 1 = (2 * e + 1) * (2 * e + 1) + 2 * f * (2 * f) by lib_int, hdc']; lib_int)

variable {R : Type} [DecidableEq R] (F : FF R)

/-- **a = 2 Re π for the primary π of norm q** (y² = x³ − x over every 𝔽_q ∋ i). -/
theorem fin_ap_primary (key : R → Nat) (hkey : ∀ x y, key x = key y → x = y) (i : R) (hi : F.K.mul i i = F.K.neg F.K.one) :
    ∃ a b : Int, a * a + b * b = Int.ofNat (2 * F.h + 1) ∧ GaussInt.Primary ⟨a, b⟩ ∧
      -sumK Z (fun x => chi F (FinSign.f F x)) F.els = 2 * a := by
  match FinTrace.fin_trace F key hkey i hi with
  | ⟨u, v, huv, hs, X, hX⟩ =>
    generalize hS : sumK Z (fun x => chi F (FinSign.f F x)) F.els = S at hs hX ⊢
    have hq : Int.ofNat u * Int.ofNat u + Int.ofNat v * Int.ofNat v = Int.ofNat (2 * F.h + 1) := congrArg Int.ofNat huv
    -- a = −S/2 = ∓u
    have ha : ∃ a : Int, S = -(2 * a) ∧ a * a = Int.ofNat u * Int.ofNat u := by
      cases hs with
      | inl e => exact ⟨-Int.ofNat u, by rw [e]; show 2 * Int.ofNat u = _; lib_int, by lib_int⟩
      | inr e => exact ⟨Int.ofNat u, by rw [e]; rfl, rfl⟩
    match ha with
    | ⟨a, hSa, haa⟩ =>
      have hab : a * a + Int.ofNat v * Int.ofNat v = Int.ofNat (2 * F.h + 1) := by rw [haa]; exact hq
      have h8 : a * a + Int.ofNat v * Int.ofNat v = 7 + 2 * a + 8 * X := by
        rw [hab]
        have : -(2 * a) = 7 + -1 * Int.ofNat (2 * F.h + 1) + 8 * X := hSa.symm.trans hX
        calc Int.ofNat (2 * F.h + 1) = -1 * (7 + -1 * Int.ofNat (2 * F.h + 1) + 8 * X) + 7 + 8 * X := by lib_int
          _ = 7 + 2 * a + 8 * X := by rw [← this]; lib_int
      match primary_of_mod8 a (Int.ofNat v) X h8 with
      | ⟨⟨c, hc⟩, ⟨t, ht⟩⟩ =>
        exact ⟨a, Int.ofNat v, hab, ⟨⟨c, hc⟩, ⟨t, ht⟩⟩, by rw [hSa]; lib_int⟩

end FinPrimary

#print axioms FinPrimary.two_cancel
#print axioms FinPrimary.primary_of_mod8
#print axioms FinPrimary.fin_ap_primary
