/-
  lang/FieldTower — T43, cycle 140: the tower 𝔽_p ⊂ 𝔽_{p²} ⊂ 𝔽_{p⁴} ⊂ … ⊂ 𝔽_{p^(2^k)} as finite fields of the interface.

    T k            the carrier: Zp for k = 0, pairs of the previous level
    findNR         a non-residue found by search in the element list (no choice principle)
    tower k        an FF on T k with h = j + 1                     (QuadExt at each step)
    tower_card     the order of level k + 1 is the square of the order of level k
  So for every odd prime p and every k, a field of order p^(2^k) exists, carrying all FF theorems.

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.QuadExt

namespace FieldTower

open FTAChain ZMod YMChain FinField

section Find
variable {R : Type} [DecidableEq R] (F : FF R)

def findNR : List R → Option R
  | [] => none
  | a :: l => if a ≠ F.K.zero ∧ Frobenius.pw F.K a F.h ≠ F.K.one then some a else findNR l

theorem findNR_spec : ∀ (l : List R) (y : R), findNR F l = some y → y ≠ F.K.zero ∧ Frobenius.pw F.K y F.h ≠ F.K.one
  | [], _, h => nomatch h
  | a :: l, y, h => by
    change (if a ≠ F.K.zero ∧ Frobenius.pw F.K a F.h ≠ F.K.one then some a else findNR F l) = some y at h
    by_cases e : a ≠ F.K.zero ∧ Frobenius.pw F.K a F.h ≠ F.K.one
    · rw [FiniteRecChain.ite_pos' _ _ e] at h
      have : a = y := Option.some.inj h
      rw [← this]; exact e
    · rw [FiniteRecChain.ite_neg' _ _ e] at h; exact findNR_spec l y h

theorem findNR_some : ∀ (l : List R) (x : R), memL x l → x ≠ F.K.zero → Frobenius.pw F.K x F.h ≠ F.K.one →
    ∃ y, findNR F l = some y
  | [], _, h, _, _ => False.elim h
  | a :: l, x, hm, h0, h1 => by
    show ∃ y, (if a ≠ F.K.zero ∧ Frobenius.pw F.K a F.h ≠ F.K.one then some a else findNR F l) = some y
    by_cases e : a ≠ F.K.zero ∧ Frobenius.pw F.K a F.h ≠ F.K.one
    · rw [FiniteRecChain.ite_pos' _ _ e]; exact ⟨a, rfl⟩
    · rw [FiniteRecChain.ite_neg' _ _ e]
      cases hm with
      | inl ex => exact absurd ⟨ex ▸ h0, ex ▸ h1⟩ e
      | inr hl => exact findNR_some l x hl h0 h1

end Find

def T (m : Nat) : Nat → Type
  | 0 => Zp (2 * m + 1 + 1)
  | k + 1 => T m k × T m k

instance instDec (m : Nat) : ∀ k, DecidableEq (T m k)
  | 0 => inferInstanceAs (DecidableEq (Zp (2 * m + 1 + 1)))
  | k + 1 => @instDecidableEqProd _ _ (instDec m k) (instDec m k)

structure Level (m k : Nat) where
  F : @FF (T m k) (instDec m k)
  j : Nat
  hj : F.h = j + 1

def step {R : Type} [DecidableEq R] (F : FF R) (j : Nat) (hj : F.h = j + 1) :
    (G : FF (R × R)) ×' (G.h = (2 * j * j + 6 * j + 3) + 1) :=
  match hf : findNR F F.els with
  | some y =>
    have hy := findNR_spec F F.els y hf
    ⟨QuadExt.quadExt F y j hj hy.1 hy.2, rfl⟩
  | none => False.elim (by
      match F.nonres with
      | ⟨x, hx0, hx1⟩ =>
        match findNR_some F F.els x (FinList.mem_els F x) hx0 hx1 with
        | ⟨y, hy⟩ => rw [hf] at hy; exact nomatch hy)

def tower (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : ∀ k, Level m k
  | 0 => ⟨ffp m hpr, m, rfl⟩
  | k + 1 =>
    match tower m hpr k with
    | ⟨F, j, hj⟩ =>
      match @step _ (instDec m k) F j hj with
      | ⟨G, hG⟩ => ⟨G, 2 * j * j + 6 * j + 3, hG⟩

/-- **The order squares at each level**: 2h' + 1 = (2h + 1)². -/
theorem order_sq (j : Nat) : 2 * ((2 * j * j + 6 * j + 3) + 1) + 1 = (2 * (j + 1) + 1) * (2 * (j + 1) + 1) := by lib_nat

end FieldTower

#print axioms FieldTower.findNR_spec
#print axioms FieldTower.findNR_some
#print axioms FieldTower.step
#print axioms FieldTower.tower
#print axioms FieldTower.order_sq
