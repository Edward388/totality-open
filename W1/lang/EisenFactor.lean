/-
  lang/EisenFactor — T43, cycle 166: factorisation in ℤ[√−3] above a split prime p ≠ 3.

  π = x + y√−3 with x² + 3y² = p prime. Every α ∈ ℤ[√−3] with N(α) = p^k is ±π^j π̄^l, j + l = k:
    emul, enorm, epow, e_ext, emul_comm, emul_assoc, enorm_mul     ℤ[√−3] on pairs (re, im)
    enorm_one                                                        N(α) = 1 ⇒ α = ±1
    efactor                                                          induction on k with EisenDiv.eisen_div
  The input for listing the elements of norm p³ (y² = x³ + 1 over 𝔽_{p³}).

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.EisenDiv
import W1.lang.GaussFactor

namespace EisenFactor

open FTAChain LibInt FermatUnique GaussInt GaussFactor

def emul (x y : GI) : GI := ⟨x.re * y.re - 3 * (x.im * y.im), x.re * y.im + x.im * y.re⟩
def enorm (x : GI) : Int := x.re * x.re + 3 * (x.im * x.im)

def epow (x : GI) : Nat → GI
  | 0 => gone
  | n + 1 => emul (epow x n) x

theorem emul_comm (x y : GI) : emul x y = emul y x :=
  gi_ext _ _ (by show x.re * y.re - 3 * (x.im * y.im) = y.re * x.re - 3 * (y.im * x.im); lib_int)
    (by show x.re * y.im + x.im * y.re = y.re * x.im + y.im * x.re; lib_int)

theorem emul_assoc (x y z : GI) : emul (emul x y) z = emul x (emul y z) :=
  gi_ext _ _ (by show (x.re * y.re - 3 * (x.im * y.im)) * z.re - 3 * ((x.re * y.im + x.im * y.re) * z.im)
      = x.re * (y.re * z.re - 3 * (y.im * z.im)) - 3 * (x.im * (y.re * z.im + y.im * z.re)); lib_int)
    (by show (x.re * y.re - 3 * (x.im * y.im)) * z.im + (x.re * y.im + x.im * y.re) * z.re
      = x.re * (y.re * z.im + y.im * z.re) + x.im * (y.re * z.re - 3 * (y.im * z.im)); lib_int)

theorem enorm_mul (x y : GI) : enorm (emul x y) = enorm x * enorm y := by
  show (x.re * y.re - 3 * (x.im * y.im)) * (x.re * y.re - 3 * (x.im * y.im)) + 3 * ((x.re * y.im + x.im * y.re) * (x.re * y.im + x.im * y.re))
    = (x.re * x.re + 3 * (x.im * x.im)) * (y.re * y.re + 3 * (y.im * y.im))
  lib_int

theorem gone_emul (x : GI) : emul gone x = x :=
  gi_ext _ _ (by show 1 * x.re - 3 * (0 * x.im) = x.re; lib_int) (by show 1 * x.im + 0 * x.re = x.im; lib_int)

def IsUnit3 (u : GI) : Prop := u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩

theorem enorm_one (x : GI) (h : enorm x = 1) : IsUnit3 x := by
  match StrictHasse.sq_nat x.re, StrictHasse.sq_nat x.im with
  | ⟨n, hn⟩, ⟨m, hm⟩ =>
    have e : n * n + 3 * (m * m) = 1 := Int.ofNat.inj (show Int.ofNat (n * n) + 3 * Int.ofNat (m * m) = 1 by rw [← hn, ← hm]; exact h)
    have hm0 : m * m = 0 := by
      cases hmm : m * m with
      | zero => rfl
      | succ t =>
        rw [hmm] at e
        exact Nat.noConfusion (Nat.succ.inj ((show n * n + 3 * (t + 1) = (n * n + 3 * t + 1) + 1 + 1 by lib_nat).symm.trans e))
    have hi : x.im = 0 := HasseDavenport.sq_zero _ (by rw [hm, hm0]; rfl)
    have hn1 : n * n = 1 := (show n * n = n * n + 3 * (m * m) by rw [hm0]; rfl).trans e
    cases QuarticFamily.sq_eq x.re 1 (by rw [hn, hn1]; rfl) with
    | inl q => exact Or.inl (gi_ext _ _ q hi)
    | inr q => exact Or.inr (gi_ext _ _ q hi)

/-- **Factorisation above p in ℤ[√−3].** -/
theorem efactor (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (h3 : p + 1 + 1 ≠ 3) (a b : Int)
    (hab : a * a + 3 * (b * b) = Int.ofNat (p + 1 + 1)) : ∀ (k : Nat) (x : GI), enorm x = ipow (Int.ofNat (p + 1 + 1)) k →
    ∃ u j l, IsUnit3 u ∧ j + l = k ∧ x = emul u (emul (epow ⟨a, b⟩ j) (epow ⟨a, -b⟩ l))
  | 0, x, h => ⟨x, 0, 0, enorm_one x h, rfl, by
      show x = emul x (emul gone gone)
      rw [gone_emul, emul_comm, gone_emul]⟩
  | k + 1, x, h => by
    have hn : x.re * x.re + 3 * (x.im * x.im) = Int.ofNat (p + 1 + 1) * ipow (Int.ofNat (p + 1 + 1)) k := by
      rw [show Int.ofNat (p + 1 + 1) * ipow (Int.ofNat (p + 1 + 1)) k = ipow (Int.ofNat (p + 1 + 1)) (k + 1) by
        show _ = ipow _ k * _; lib_int]; exact h
    have normq : ∀ (q : GI) (x' y' : Int), enorm q = Int.ofNat (p + 1 + 1) → x = emul q ⟨x', y'⟩ →
        enorm ⟨x', y'⟩ = ipow (Int.ofNat (p + 1 + 1)) k := fun q x' y' hq e => by
      apply cancelP p
      rw [← hn, ← hq, ← enorm_mul, ← e]; rfl
    cases EisenDiv.eisen_div p hp h3 a b x.re x.im _ hab hn with
    | inl h1 =>
      match h1 with
      | ⟨x', y', e1, e2⟩ =>
        have ex : x = emul ⟨a, b⟩ ⟨x', y'⟩ := gi_ext _ _ e1 e2
        match efactor p hp h3 a b hab k ⟨x', y'⟩ (normq ⟨a, b⟩ x' y' hab ex) with
        | ⟨u, j, l, hu, hjl, hg⟩ =>
          refine ⟨u, j + 1, l, hu, by rw [← hjl]; lib_nat, ?_⟩
          rw [ex, hg]
          show emul ⟨a, b⟩ (emul u (emul (epow ⟨a, b⟩ j) (epow ⟨a, -b⟩ l))) = emul u (emul (emul (epow ⟨a, b⟩ j) ⟨a, b⟩) (epow ⟨a, -b⟩ l))
          rw [← emul_assoc, emul_comm ⟨a, b⟩ u, emul_assoc, emul_assoc, ← emul_assoc ⟨a, b⟩, emul_comm ⟨a, b⟩ (epow ⟨a, b⟩ j), emul_assoc]
    | inr h1 =>
      match h1 with
      | ⟨x', y', e1, e2⟩ =>
        have ex : x = emul ⟨a, -b⟩ ⟨x', y'⟩ :=
          gi_ext _ _ (by rw [e1]; show _ = a * x' - 3 * (-b * y'); lib_int) (by rw [e2]; show _ = a * y' + -b * x'; lib_int)
        match efactor p hp h3 a b hab k ⟨x', y'⟩ (normq ⟨a, -b⟩ x' y' (by rw [← hab]; show a * a + 3 * (-b * -b) = _; lib_int) ex) with
        | ⟨u, j, l, hu, hjl, hg⟩ =>
          refine ⟨u, j, l + 1, hu, by rw [← hjl]; lib_nat, ?_⟩
          rw [ex, hg]
          show emul ⟨a, -b⟩ (emul u (emul (epow ⟨a, b⟩ j) (epow ⟨a, -b⟩ l))) = emul u (emul (epow ⟨a, b⟩ j) (emul (epow ⟨a, -b⟩ l) ⟨a, -b⟩))
          rw [← emul_assoc, emul_comm ⟨a, -b⟩ u, emul_assoc, ← emul_assoc ⟨a, -b⟩, emul_comm ⟨a, -b⟩ (epow ⟨a, b⟩ j),
            emul_assoc, emul_comm ⟨a, -b⟩ (epow ⟨a, -b⟩ l)]

end EisenFactor

#print axioms EisenFactor.emul
#print axioms EisenFactor.enorm
#print axioms EisenFactor.epow
#print axioms EisenFactor.emul_comm
#print axioms EisenFactor.emul_assoc
#print axioms EisenFactor.enorm_mul
#print axioms EisenFactor.gone_emul
#print axioms EisenFactor.enorm_one
#print axioms EisenFactor.efactor
