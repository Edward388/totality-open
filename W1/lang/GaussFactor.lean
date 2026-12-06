/-
  lang/GaussFactor — T43, cycle 160: unique factorisation in ℤ[i] above a split p.

  π = a + bi with a² + b² = p prime. Every α ∈ ℤ[i] with N(α) = p^k is u · π^j · π̄^l, j + l = k, u ∈ {±1, ±i}:
    gi_ext, gmul_comm, gmul_assoc, gpow     ℤ[i] arithmetic on GaussInt.GI
    norm_one                                N(α) = 1 ⇒ α a unit
    factor                                  the classification, by induction on k with GaussDiv.gauss_div
  The primary elements of norm p^k are therefore among the π^j π̄^(k−j) up to units — the input for a(𝔽_{p^k}).

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.GaussDiv
import W1.lang.StrictHasse

namespace GaussFactor

open FTAChain LibInt FermatUnique GaussInt

theorem gi_ext (x y : GI) (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

theorem gmul_comm (x y : GI) : gmul x y = gmul y x :=
  gi_ext _ _ (by show x.re * y.re - x.im * y.im = y.re * x.re - y.im * x.im; lib_int)
    (by show x.re * y.im + x.im * y.re = y.re * x.im + y.im * x.re; lib_int)

theorem gmul_assoc (x y z : GI) : gmul (gmul x y) z = gmul x (gmul y z) :=
  gi_ext _ _ (by show (x.re * y.re - x.im * y.im) * z.re - (x.re * y.im + x.im * y.re) * z.im
      = x.re * (y.re * z.re - y.im * z.im) - x.im * (y.re * z.im + y.im * z.re); lib_int)
    (by show (x.re * y.re - x.im * y.im) * z.im + (x.re * y.im + x.im * y.re) * z.re
      = x.re * (y.re * z.im + y.im * z.re) + x.im * (y.re * z.re - y.im * z.im); lib_int)

def gone : GI := ⟨1, 0⟩

def gpow (x : GI) : Nat → GI
  | 0 => gone
  | n + 1 => gmul (gpow x n) x

def ipow (P : Int) : Nat → Int
  | 0 => 1
  | n + 1 => ipow P n * P

def IsUnit (u : GI) : Prop := u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩

theorem nat_sq_one (n m : Nat) (h : n * n + m * m = 1) : (n = 1 ∧ m = 0) ∨ (n = 0 ∧ m = 1) := by
  match n, m with
  | 0, 0 => exact Nat.noConfusion h
  | 1, 0 => exact Or.inl ⟨rfl, rfl⟩
  | 0, 1 => exact Or.inr ⟨rfl, rfl⟩
  | 0, k + 2 => exact Nat.noConfusion (Nat.succ.inj ((show 0 * 0 + (k + 2) * (k + 2) = (k * k + 4 * k + 2) + 1 + 1 by lib_nat).symm.trans h))
  | k + 2, m => exact Nat.noConfusion (Nat.succ.inj ((show (k + 2) * (k + 2) + m * m = (k * k + 4 * k + 2 + m * m) + 1 + 1 by lib_nat).symm.trans h))
  | 1, k + 1 => exact Nat.noConfusion (Nat.succ.inj ((show 1 * 1 + (k + 1) * (k + 1) = (k * k + 2 * k) + 1 + 1 by lib_nat).symm.trans h))

theorem norm_one (x : GI) (h : gnorm x = 1) : IsUnit x := by
  match StrictHasse.sq_nat x.re, StrictHasse.sq_nat x.im with
  | ⟨n, hn⟩, ⟨m, hm⟩ =>
    have e : n * n + m * m = 1 := Int.ofNat.inj (show Int.ofNat (n * n) + Int.ofNat (m * m) = 1 by rw [← hn, ← hm]; exact h)
    cases nat_sq_one n m e with
    | inl h1 =>
      have hi : x.im = 0 := HasseDavenport.sq_zero _ (by rw [hm, h1.2]; rfl)
      cases QuarticFamily.sq_eq x.re 1 (by rw [hn, h1.1]; rfl) with
      | inl q => exact Or.inl (gi_ext _ _ q hi)
      | inr q => exact Or.inr (Or.inl (gi_ext _ _ q hi))
    | inr h1 =>
      have hr : x.re = 0 := HasseDavenport.sq_zero _ (by rw [hn, h1.1]; rfl)
      cases QuarticFamily.sq_eq x.im 1 (by rw [hm, h1.2]; rfl) with
      | inl q => exact Or.inr (Or.inr (Or.inl (gi_ext _ _ hr q)))
      | inr q => exact Or.inr (Or.inr (Or.inr (gi_ext _ _ hr q)))

theorem gone_mul (x : GI) : gmul gone x = x :=
  gi_ext _ _ (by show 1 * x.re - 0 * x.im = x.re; lib_int) (by show 1 * x.im + 0 * x.re = x.im; lib_int)

/-- **Factorisation above p.** -/
theorem factor (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (a b : Int)
    (hab : a * a + b * b = Int.ofNat (p + 1 + 1)) : ∀ (k : Nat) (x : GI), gnorm x = ipow (Int.ofNat (p + 1 + 1)) k →
    ∃ u j l, IsUnit u ∧ j + l = k ∧ x = gmul u (gmul (gpow ⟨a, b⟩ j) (gpow ⟨a, -b⟩ l))
  | 0, x, h => ⟨x, 0, 0, norm_one x h, rfl, by
      show x = gmul x (gmul gone gone)
      rw [gone_mul, gmul_comm, gone_mul]⟩
  | k + 1, x, h => by
    have hn : x.re * x.re + x.im * x.im = Int.ofNat (p + 1 + 1) * ipow (Int.ofNat (p + 1 + 1)) k := by
      rw [show Int.ofNat (p + 1 + 1) * ipow (Int.ofNat (p + 1 + 1)) k = ipow (Int.ofNat (p + 1 + 1)) (k + 1) by
        show _ = ipow _ k * _; lib_int]; exact h
    have normq : ∀ (q : GI) (x' y' : Int), gnorm q = Int.ofNat (p + 1 + 1) → x = gmul q ⟨x', y'⟩ →
        gnorm ⟨x', y'⟩ = ipow (Int.ofNat (p + 1 + 1)) k := fun q x' y' hq e => by
      apply cancelP p
      rw [← hn, ← hq, ← norm_mul, ← e]; rfl
    cases GaussDiv.gauss_div p hp a b x.re x.im _ hab hn with
    | inl h1 =>
      match h1 with
      | ⟨x', y', e1, e2⟩ =>
        have ex : x = gmul ⟨a, b⟩ ⟨x', y'⟩ := gi_ext _ _ e1 e2
        match factor p hp a b hab k ⟨x', y'⟩ (normq ⟨a, b⟩ x' y' hab ex) with
        | ⟨u, j, l, hu, hjl, hg⟩ =>
          refine ⟨u, j + 1, l, hu, by rw [← hjl]; lib_nat, ?_⟩
          rw [ex, hg]
          show gmul ⟨a, b⟩ (gmul u (gmul (gpow ⟨a, b⟩ j) (gpow ⟨a, -b⟩ l))) = gmul u (gmul (gmul (gpow ⟨a, b⟩ j) ⟨a, b⟩) (gpow ⟨a, -b⟩ l))
          rw [← gmul_assoc, gmul_comm ⟨a, b⟩ u, gmul_assoc, gmul_assoc, ← gmul_assoc ⟨a, b⟩, gmul_comm ⟨a, b⟩ (gpow ⟨a, b⟩ j), gmul_assoc]
    | inr h1 =>
      match h1 with
      | ⟨x', y', e1, e2⟩ =>
        have ex : x = gmul ⟨a, -b⟩ ⟨x', y'⟩ :=
          gi_ext _ _ (by rw [e1]; show _ = a * x' - -b * y'; lib_int) (by rw [e2]; show _ = a * y' + -b * x'; lib_int)
        match factor p hp a b hab k ⟨x', y'⟩ (normq _ x' y' (by rw [← hab]; show a * a + -b * -b = _; lib_int) ex) with
        | ⟨u, j, l, hu, hjl, hg⟩ =>
          refine ⟨u, j, l + 1, hu, by rw [← hjl]; lib_nat, ?_⟩
          rw [ex, hg]
          show gmul ⟨a, -b⟩ (gmul u (gmul (gpow ⟨a, b⟩ j) (gpow ⟨a, -b⟩ l))) = gmul u (gmul (gpow ⟨a, b⟩ j) (gmul (gpow ⟨a, -b⟩ l) ⟨a, -b⟩))
          rw [← gmul_assoc, gmul_comm ⟨a, -b⟩ u, gmul_assoc, ← gmul_assoc ⟨a, -b⟩, gmul_comm ⟨a, -b⟩ (gpow ⟨a, b⟩ j),
            gmul_assoc, gmul_comm ⟨a, -b⟩ (gpow ⟨a, -b⟩ l)]

end GaussFactor

#print axioms GaussFactor.gi_ext
#print axioms GaussFactor.gmul_comm
#print axioms GaussFactor.gmul_assoc
#print axioms GaussFactor.gone
#print axioms GaussFactor.gpow
#print axioms GaussFactor.ipow
#print axioms GaussFactor.nat_sq_one
#print axioms GaussFactor.norm_one
#print axioms GaussFactor.gone_mul
#print axioms GaussFactor.factor
