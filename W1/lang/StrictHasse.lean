/-
  lang/StrictHasse — T43, cycle 158: the strict Hasse bound a_p² < 4p for the CM curves at split primes.

    sq_nat, not_square   a prime is not a square
    pos_sq               y ≠ 0 ⇒ y² = k + 1 for some k : ℕ
    strict_gauss         y² = x³ − x, p ≡ 1 (4):  4p = a_p² + 4d², d ≠ 0       ⇒ 4p = a_p² + (n + 1)
    strict_eisen         y² = x³ + 1, p ≡ 1 (3):  4p = a_p² + 12y², y ≠ 0      ⇒ 4p = a_p² + (n + 1)
  So the Frobenius eigenvalues π, π̄ are non-real complex conjugates of absolute value √p (never ±√p): the Ramanujan
  bound for these CM forms holds strictly.

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.EisenAp
import W1.lang.GaussAp

namespace StrictHasse

open FTAChain ZMod YMChain FiniteRecChain

theorem sq_nat (x : Int) : ∃ n : Nat, x * x = Int.ofNat (n * n) := by
  cases x with
  | ofNat n => exact ⟨n, rfl⟩
  | negSucc n => exact ⟨n + 1, rfl⟩

theorem not_square (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (x : Int)
    (h : x * x = Int.ofNat (p + 1 + 1)) : False := by
  match sq_nat x with
  | ⟨n, hn⟩ =>
    have e : p + 1 + 1 = n * n := (Int.ofNat.inj (hn.symm.trans h)).symm
    cases hp n ⟨n, e⟩ with
    | inl h1 => rw [h1] at e; exact Nat.noConfusion (Nat.succ.inj e)
    | inr h1 =>
      rw [h1] at e
      have h0 : 0 = p * (p + 1 + 1) + p + 1 + 1 :=
        FermatUnique.add_cancel (p + 1 + 1) _ _ (e.trans (by lib_nat))
      exact Nat.noConfusion h0

theorem pos_sq (y : Int) (hy : y * y ≠ 0) : ∃ k : Nat, y * y = Int.ofNat (k + 1) := by
  match sq_nat y with
  | ⟨n, hn⟩ =>
    cases hnn : n * n with
    | zero => exact absurd (hn.trans (by rw [hnn]; rfl)) hy
    | succ k => exact ⟨k, by rw [hn, hnn]⟩

/-- **Strict Hasse for y² = x³ − x at p = 4j + 5.** -/
theorem strict_gauss (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * j + 1) + 1 + 1 + 1) :
    ∃ n : Nat, 4 * Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) =
      (-sumK LibInt.intR (fun x => FinField.chi (FinField.ffp (2 * j + 1) hpr) (FinSign.f (FinField.ffp (2 * j + 1) hpr) x)) (FinField.ffp (2 * j + 1) hpr).els)
      * (-sumK LibInt.intR (fun x => FinField.chi (FinField.ffp (2 * j + 1) hpr) (FinSign.f (FinField.ffp (2 * j + 1) hpr) x)) (FinField.ffp (2 * j + 1) hpr).els)
      + Int.ofNat (n + 1) := by
  match GaussAp.exists_i j hpr with
  | ⟨i, hi⟩ =>
    match FinPrimary.fin_ap_primary (FinField.ffp (2 * j + 1) hpr) (fun x => x.val) (GaussAp.val_inj (2 * j + 1)) i hi with
    | ⟨a, b, hab, _, hS⟩ =>
      have hab' : a * a + b * b = Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) := by
        rw [hab]; exact congrArg Int.ofNat (show 2 * (2 * j + 1 + 1) + 1 = 2 * (2 * j + 1) + 1 + 1 + 1 by lib_nat)
      have hb : b * b ≠ 0 := fun e => not_square (2 * (2 * j + 1) + 1) hpr a (by rw [← hab', e]; lib_int)
      match pos_sq b hb with
      | ⟨k, hk⟩ =>
        refine ⟨4 * k + 3, ?_⟩
        rw [hS, ← hab', show Int.ofNat (4 * k + 3 + 1) = 4 * Int.ofNat (k + 1) from rfl, ← hk]; lib_int

/-- **Strict Hasse for y² = x³ + 1 at p ≡ 1 (mod 3).** -/
theorem strict_eisen (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (N : Nat)
    (hN : 2 * (m + 1) = 3 * N) :
    ∃ n : Nat, 4 * Int.ofNat (2 * m + 1 + 1 + 1) =
      FinCubic.psi (FinField.ffp m hpr) (FinField.ffp m hpr).K.one * FinCubic.psi (FinField.ffp m hpr) (FinField.ffp m hpr).K.one
      + Int.ofNat (n + 1) := by
  match EisenAp.eisen_exists m hpr N hN with
  | ⟨x, y, hxy, _, hpsi⟩ =>
    have hy : y * y ≠ 0 := fun e => not_square (2 * m + 1) hpr x (by rw [← hxy, e]; lib_int)
    match pos_sq y hy with
    | ⟨k, hk⟩ =>
      refine ⟨12 * k + 11, ?_⟩
      rw [hpsi, ← hxy, show Int.ofNat (12 * k + 11 + 1) = 12 * Int.ofNat (k + 1) from rfl, ← hk]; lib_int

end StrictHasse

#print axioms StrictHasse.sq_nat
#print axioms StrictHasse.not_square
#print axioms StrictHasse.pos_sq
#print axioms StrictHasse.strict_gauss
#print axioms StrictHasse.strict_eisen
