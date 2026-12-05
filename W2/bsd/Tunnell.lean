/-
  bsd/Tunnell.lean — T39 cycle 75: Tunnell's counts agree with the computed analytic ranks for every
  squarefree n ≤ 200 (122 curves y² = x³ − n²x).

  Lean 4 core, rfl. For odd n: A = #{x² + 2y² + 8z² = n}, B = #{x² + 2y² + 32z² = n}; for even n = 2m:
  A = #{x² + 4y² + 8z² = m}, B = #{x² + 4y² + 32z² = m} (x, y, z ∈ ℤ). Tunnell (1983): A ≠ 2B ⇒ n is not
  congruent (unconditional, via Coates–Wiles); A = 2B ⇔ L(E_n, 1) = 0.
    rank0_tunnell   A ≠ 2B for the 49 n with computed analytic rank 0
    pos_tunnell     A = 2B for the 73 n with computed analytic rank ≥ 1
  (the analytic ranks from NUMERIC_BSD_CONGRUENT.jsonl agree with Tunnell's criterion for all 122).
-/
namespace Tunnell

def w (x : Nat) : Nat := if x = 0 then 1 else 2

def isqrt (n : Nat) : Nat := go n (n + 1)
where go (n : Nat) : Nat → Nat
  | 0 => 0
  | f + 1 => if (f + 1) * (f + 1) ≤ n then f + 1 else go n f

/-- #{(x, y, z) ∈ ℤ³ : x² + b y² + c z² = n} -/
def cnt (n b c : Nat) : Nat :=
  let r := isqrt n + 1
  (List.range r).foldl (fun s x => (List.range r).foldl (fun s y => (List.range r).foldl (fun s z =>
    if x * x + b * (y * y) + c * (z * z) = n then s + w x * w y * w z else s) s) s) 0

def tA (n : Nat) : Nat := if n % 2 = 1 then cnt n 2 8 else cnt (n / 2) 4 8
def tB (n : Nat) : Nat := if n % 2 = 1 then cnt n 2 32 else cnt (n / 2) 4 32

def rank0 : List Nat := [1, 2, 3, 10, 11, 17, 19, 26, 33, 35, 42, 43, 51, 57, 58, 59, 66, 67, 73, 74, 82, 83, 89, 91, 97, 105, 106, 107, 113, 114, 115, 122, 123, 129, 130, 131, 139, 146, 155, 163, 170, 177, 178, 179, 185, 186, 187, 193, 195]
def rankPos : List Nat := [5, 6, 7, 13, 14, 15, 21, 22, 23, 29, 30, 31, 34, 37, 38, 39, 41, 46, 47, 53, 55, 61, 62, 65, 69, 70, 71, 77, 78, 79, 85, 86, 87, 93, 94, 95, 101, 102, 103, 109, 110, 111, 118, 119, 127, 133, 134, 137, 138, 141, 142, 143, 145, 149, 151, 154, 157, 158, 159, 161, 165, 166, 167, 173, 174, 181, 182, 183, 190, 191, 194, 197, 199]

set_option maxRecDepth 100000 in
theorem rank0_tunnell : rank0.all (fun n => !(Nat.beq (tA n) (2 * tB n))) = true := rfl
set_option maxRecDepth 100000 in
theorem pos_tunnell : rankPos.all (fun n => Nat.beq (tA n) (2 * tB n)) = true := rfl

end Tunnell

#print axioms Tunnell.rank0_tunnell
#print axioms Tunnell.pos_tunnell
