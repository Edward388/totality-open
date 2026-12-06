/-
  lang/BianchiCusp — T21: **the cuspidal directions of the relation matrix of Γ₀(π)**, defined in the chain.
    rankQ         the rank over ℚ of an integer matrix (fraction-free elimination, rows divided by their gcd)
    parRows d π   the abelianised parabolic elements of Γ₀(π) (cusps ∞ and 0): t, u and
                  [[1, 0], [x, 1]] = a⁻¹ t^(−x₀) u^(−x₁) a for x = π, θπ, rewritten from the base coset (0 : 1)
    eD d          0 for d = 1, 2 for d = 2, 7, 11
    T21           for every prime element π of O_d (d = 1, 2, 7, 11) of prime norm:
                    rankQ (relMat d π ++ parRows d π) = rankQ (relMat d π) + eD d,
                  i.e. the relation matrix d = relMat d π loses rank only along the cuspidal directions and the eD d
                  Eisenstein directions (dim H¹ = dim H¹_cusp + eD d; on the complement det d ≠ 0)
    t21_5, t21_7  the statement at N(π) = 5 (d = 1) and N(θ) = 2 (d = 7) (evaluation)
  Lean 4 core only; definitions by structural recursion (fuel), evaluations by rfl, no axioms.
-/
import W1.lang.BianchiRS

namespace BianchiCusp

open BianchiRS

/-- Euclid's gcd with fuel f (f ≥ b suffices). -/
def gcdF : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f + 1, a, b => if b == 0 then a else gcdF f b (a % b)

/-- gcd of the entries. -/
def gcdL : List Int → Nat
  | [] => 0
  | x :: xs => gcdF (x.natAbs + gcdL xs + 1) x.natAbs (gcdL xs)

/-- divide a row by the gcd of its entries. -/
def nrm (r : List Int) : List Int := if gcdL r ≤ 1 then r else r.map (fun x => x / Int.ofNat (gcdL r))

def nthI : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthI xs n

def removeAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, n + 1 => x :: removeAt xs n

/-- the index of the first row with a nonzero entry at j (the length if none). -/
def pivIdx (j : Nat) : List (List Int) → Nat
  | [] => 0
  | r :: rs => if !isZ (nthI r j) then 0 else pivIdx j rs + 1

/-- p[j] r − r[j] p. -/
def elimRow (j : Nat) (p r : List Int) : List Int :=
  nrm ((r.zip p).map (fun xy => nthI p j * xy.1 - nthI r j * xy.2))

/-- the rank, eliminating columns j, j + 1, … (fuel f). -/
def rankF : Nat → Nat → List (List Int) → Nat
  | 0, _, _ => 0
  | f + 1, j, rows =>
    if (pivIdx j rows) < rows.length then
      1 + rankF f (j + 1)
        (((removeAt rows (pivIdx j rows)).map
          (elimRow j (nthL [] rows (pivIdx j rows)))).filter (fun r => r.any (fun x => !isZ x)))
    else rankF f (j + 1) rows

/-- the rank over ℚ of an integer matrix (rows of equal length). -/
def rankQ (rows : List (List Int)) : Nat := rankF (nthL [] rows 0).length 0 rows

/-- the letter code c repeated n times (−c if n < 0). -/
def pwW (c : Int) (n : Int) : List Int :=
  if isNeg n then (List.range n.natAbs).map (fun _ => -c) else (List.range n.natAbs).map (fun _ => c)

/-- the codes of t and u. -/
def tC (d : Nat) : Int := if d == 1 then 3 else 2
def uC (d : Nat) : Int := if d == 1 then 4 else 3

/-- a word for [[1, 0], [x, 1]] = a⁻¹ t^(−x₀) u^(−x₁) a. -/
def lowerW (d : Nat) (x : O) : List Int := [-1] ++ pwW (tC d) (-x.1) ++ pwW (uC d) (-x.2) ++ [1]

/-- the abelianised parabolic elements, from the base coset 1 = (0 : 1). -/
def parRows (d : Nat) (pi : O) : List (List Int) :=
  let q := (qr d pi).1
  let r := (qr d pi).2
  let T := actT d q r
  let I := actI d q r
  let C := cols d q r
  [[tC d], [uC d], lowerW d pi, lowerW d (omul d (0, 1) pi)].map (fun w => rewrite T I C w 1)

def eD (d : Nat) : Nat := if d == 1 then 0 else 2

/-- primality of a natural number by trial division. -/
def primeN (q : Nat) : Bool := 1 < q && (List.range q).all (fun k => k < 2 || q % k != 0)

/-- T21: at every prime of prime norm, d = relMat d π has rank #cols − dim H¹_cusp − eD d. -/
def T21 : Prop :=
  ∀ (d : Nat) (pi : O), (d = 1 ∨ d = 2 ∨ d = 7 ∨ d = 11) → primeN (norm d pi).toNat = true →
    rankQ (relMat d pi ++ parRows d pi) = rankQ (relMat d pi) + eD d

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t21_5 : rankQ (relMat 1 (2, 1) ++ parRows 1 (2, 1)) = rankQ (relMat 1 (2, 1)) + eD 1 := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t21_7 : rankQ (relMat 7 (0, 1) ++ parRows 7 (0, 1)) = rankQ (relMat 7 (0, 1)) + eD 7 := rfl

end BianchiCusp

#print axioms BianchiCusp.gcdF
#print axioms BianchiCusp.gcdL
#print axioms BianchiCusp.nrm
#print axioms BianchiCusp.nthI
#print axioms BianchiCusp.removeAt
#print axioms BianchiCusp.pivIdx
#print axioms BianchiCusp.elimRow
#print axioms BianchiCusp.rankF
#print axioms BianchiCusp.rankQ
#print axioms BianchiCusp.pwW
#print axioms BianchiCusp.tC
#print axioms BianchiCusp.uC
#print axioms BianchiCusp.lowerW
#print axioms BianchiCusp.parRows
#print axioms BianchiCusp.eD
#print axioms BianchiCusp.primeN
#print axioms BianchiCusp.T21
#print axioms BianchiCusp.t21_5
#print axioms BianchiCusp.t21_7
