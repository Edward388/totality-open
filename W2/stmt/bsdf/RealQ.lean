/-
  stmt/bsdf/RealQ.lean — rational helpers and real numbers as Cauchy sequences of rationals, for the fixed
  statements of the full conjectures (stmt/T39Full). A real number is a sequence Nat → Q that is Cauchy; every
  comparison is made in the limit. Also: series of reals, limits of sequences of reals, and log n as the limit of
  the rational partial sums 2 Σ_{j<K} z^{2j+1}/(2j+1), z = (n − 1)/(n + 1).
  Definitions only. Lean 4 core plus lib/RatField.
-/
import W2.lib.RatField

namespace Open.RQ
open LibRat

/-! ## Rationals -/

/-- An integer as a rational. -/
def qI (n : Int) : Q := normQ n 1 (Nat.succ_le_succ (Nat.zero_le 0))

/-- A natural number as a rational. -/
def qN (n : Nat) : Q := qI (Int.ofNat n)

def subQ (x y : Q) : Q := addQ x (negQ y)

def divQ (x y : Q) : Q := mulQ x (invQ y)

/-- x ≤ y. -/
def leQ (x y : Q) : Prop := x.num * Int.ofNat y.den ≤ y.num * Int.ofNat x.den

/-- x < y. -/
def ltQ (x y : Q) : Prop := x.num * Int.ofNat y.den < y.num * Int.ofNat x.den

/-- 0 < x. -/
def PosQ (x : Q) : Prop := 0 < x.num

/-- 0 ≤ x. -/
def NNQ (x : Q) : Prop := leQ zeroQ x

/-- |x|. -/
def absQ (x : Q) : Q :=
  match x.num with
  | .ofNat _ => x
  | .negSucc _ => negQ x

/-- xⁿ. -/
def powQ (x : Q) : Nat → Q
  | 0 => oneQ
  | n + 1 => mulQ (powQ x n) x

/-- x = 0, as a Boolean. -/
def isZeroQ (x : Q) : Bool := decide (x.num = 0)

/-- x = y, as a Boolean (rationals are stored in lowest terms). -/
def eqQB (x y : Q) : Bool := decide (x.num = y.num) && decide (x.den = y.den)

/-- Σ_{i < n} f i. -/
def sumQ (n : Nat) (f : Nat → Q) : Q := (List.range n).foldl (fun s i => addQ s (f i)) zeroQ

/-- n! -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- The binomial coefficient C(n, k). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- The i-th entry of a list, d if out of range. -/
def nthD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: l, i + 1, d => nthD l i d

/-- The last entry of a list, d if empty. -/
def lastD {α : Type} : List α → α → α
  | [], d => d
  | [a], _ => a
  | _ :: b :: l, d => lastD (b :: l) d

/-- The list without its i-th entry. -/
def eraseAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: l, 0 => l
  | a :: l, i + 1 => a :: eraseAt l i

/-- The first n entries. -/
def takeN {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: l => a :: takeN n l

/-- The list without its first n entries. -/
def dropN {α : Type} : Nat → List α → List α
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => dropN n l

/-! ## Real numbers -/

/-- A real number, given by rational approximations. -/
abbrev RQ := Nat → Q

/-- The approximations form a Cauchy sequence. -/
def CauchyQ (x : RQ) : Prop :=
  ∀ e, PosQ e → ∃ N, ∀ m n, N ≤ m → N ≤ n → leQ (absQ (subQ (x m) (x n))) e

/-- |lim x − lim y| ≤ e. -/
def DistLe (x y : RQ) (e : Q) : Prop :=
  ∀ η, PosQ η → ∃ N, ∀ n, N ≤ n → leQ (absQ (subQ (x n) (y n))) (addQ e η)

/-- lim x = lim y. -/
def EqR (x y : RQ) : Prop := DistLe x y zeroQ

/-- lim x ≤ lim y. -/
def LeR (x y : RQ) : Prop := ∀ η, PosQ η → ∃ N, ∀ n, N ≤ n → leQ (x n) (addQ (y n) η)

/-- lim x ≠ 0 (bounded away from 0). -/
def NeZeroR (x : RQ) : Prop := ∃ e, PosQ e ∧ ∃ N, ∀ n, N ≤ n → leQ e (absQ (x n))

/-- The constant real q. -/
def cR (q : Q) : RQ := fun _ => q

def zeroR : RQ := cR zeroQ

def addR (x y : RQ) : RQ := fun n => addQ (x n) (y n)
def subR (x y : RQ) : RQ := fun n => subQ (x n) (y n)
def mulR (x y : RQ) : RQ := fun n => mulQ (x n) (y n)
def scR (q : Q) (x : RQ) : RQ := fun n => mulQ q (x n)
def absR (x : RQ) : RQ := fun n => absQ (x n)

/-- Σ_{k < K} a k, as a real. -/
def partialR (a : Nat → RQ) (K : Nat) : RQ := fun n => sumQ K (fun k => a k n)

/-- The sequence of reals x converges to s. -/
def IsLim (x : Nat → RQ) (s : RQ) : Prop :=
  CauchyQ s ∧ (∀ K, CauchyQ (x K)) ∧ ∀ e, PosQ e → ∃ K0, ∀ K, K0 ≤ K → DistLe s (x K) e

/-- Σ_k a k = s (the partial sums converge to s). -/
def SeriesTo (a : Nat → RQ) (s : RQ) : Prop := IsLim (partialR a) s

/-- log n for n ≥ 1: partial sums of 2 Σ z^{2j+1}/(2j+1), z = (n − 1)/(n + 1). -/
def logR (n : Nat) : RQ := fun K =>
  let z := divQ (qI (Int.ofNat n - 1)) (qN (n + 1))
  mulQ (qN 2) (sumQ K (fun j => divQ (powQ z (2 * j + 1)) (qN (2 * j + 1))))

end Open.RQ

#print axioms Open.RQ.logR
#print axioms Open.RQ.SeriesTo
