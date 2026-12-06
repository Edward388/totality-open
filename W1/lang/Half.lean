/-
  lang/Half — T51 / G4 (b2), tool for (E1b-T2): **a computable halving map on ℤ** with half (2w) = w, so that the
  reindexing v = K x / 2 is an honest function (no division lemmas from the core library, which pull propext).
    hlf          Nat halving by structural recursion: hlf (n + 2) = hlf n + 1
    hlf_dbl      hlf (2k) = k,  hlf_dbl1  hlf (2k + 1) = k
    half         ofNat n ↦ ofNat (hlf n),  negSucc n ↦ negSucc (hlf n)
    half_dbl     half (2w) = w,  half_abs  |half r| ≤ |r|
  Lean 4 core only, proofs by hand (structural recursion, rfl on constructors), no axioms.
-/

namespace Half

def hlf : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => hlf n + 1

theorem hlf_dbl : ∀ k : Nat, hlf (2 * k) = k
  | 0 => rfl
  | k + 1 => by
    show hlf (2 * k + 2) = k + 1
    rw [show hlf (2 * k + 2) = hlf (2 * k) + 1 from rfl, hlf_dbl k]

theorem hlf_dbl1 : ∀ k : Nat, hlf (2 * k + 1) = k
  | 0 => rfl
  | k + 1 => by
    show hlf (2 * k + 1 + 2) = k + 1
    rw [show hlf (2 * k + 1 + 2) = hlf (2 * k + 1) + 1 from rfl, hlf_dbl1 k]

def half : Int → Int
  | Int.ofNat n => Int.ofNat (hlf n)
  | Int.negSucc n => Int.negSucc (hlf n)

/-- **half (2w) = w.** -/
theorem half_dbl (w : Int) : half (2 * w) = w := by
  cases w with
  | ofNat k =>
    show half (Int.ofNat (2 * k)) = Int.ofNat k
    show Int.ofNat (hlf (2 * k)) = Int.ofNat k
    rw [hlf_dbl k]
  | negSucc k =>
    show half (Int.negSucc (2 * k + 1)) = Int.negSucc k
    show Int.negSucc (hlf (2 * k + 1)) = Int.negSucc k
    rw [hlf_dbl1 k]

/-- **if 2v = r then half r = v.** -/
theorem half_eq (v r : Int) (h : 2 * v = r) : half r = v := by
  rw [← h]; exact half_dbl v

theorem hlf_le : ∀ n : Nat, hlf n ≤ n
  | 0 => Nat.le_refl 0
  | 1 => Nat.zero_le 1
  | n + 2 => Nat.succ_le_succ (Nat.le_trans (hlf_le n) (Nat.le_succ n))

/-- **|half r| ≤ |r|.** -/
theorem half_abs (r : Int) : Int.natAbs (half r) ≤ Int.natAbs r := by
  cases r with
  | ofNat n => exact hlf_le n
  | negSucc n => exact Nat.succ_le_succ (hlf_le n)

end Half

#print axioms Half.hlf
#print axioms Half.hlf_dbl
#print axioms Half.hlf_dbl1
#print axioms Half.half
#print axioms Half.half_dbl
#print axioms Half.half_eq
#print axioms Half.hlf_le
#print axioms Half.half_abs
