/-
  lang/ColCert6 — T21, cycle 819: **integer combinations and dual-basis certificates** (exact order of H₁ = ℤ^cols / rows).
    vadd, vsc, lcomb   vector sum (padded), scalar multiple, the combination Σ c_j w_j
    dot_vadd, dot_vsc  dot f is additive and homogeneous;  dot_lcomb  dot f (Σ c_j w_j) = Σ c_j (dot f w_j)
    dot_unit           dot cs (e_i) = c_i
    surj               if (dot F w_j)_j = d·q + e_i, then dot F (Σ c_j w_j) = d·(cs · q) + c_i: so x ↦ (F_i · x mod d_i)_i
                       reaches every target (c_i mod d_i)_i when this holds for each i with the same w_j
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.ColCert2
import W1.lib.IntRing

namespace ColCert6

open ColCert2

/-- vector sum, the shorter list padded by zeros. -/
def vadd : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: vadd xs ys

/-- scalar multiple. -/
def vsc (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => c * x :: vsc c xs

/-- the integer combination Σ c_j w_j. -/
def lcomb : List Int → List (List Int) → List Int
  | [], _ => []
  | _ :: _, [] => []
  | c :: cs, w :: ws => vadd (vsc c w) (lcomb cs ws)

/-- the unit vector e_i. -/
def unitL : Nat → List Int
  | 0 => [1]
  | n + 1 => 0 :: unitL n

/-- the i-th entry (0 past the end). -/
def nth0 : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nth0 xs n

theorem dot_nil_right : ∀ f : List Int, dot f [] = 0
  | [] => rfl
  | _ :: _ => rfl

theorem dot_vadd : ∀ f x y : List Int, dot f (vadd x y) = dot f x + dot f y
  | [], _, _ => rfl
  | _ :: _, [], y => (LibInt.i_zero_add _).symm
  | a :: f, x :: xs, [] =>
    ((LibInt.i_add_comm (dot (a :: f) (x :: xs)) 0).trans (LibInt.i_zero_add _)).symm
  | a :: f, x :: xs, y :: ys => by
    show a * (x + y) + dot f (vadd xs ys) = (a * x + dot f xs) + (a * y + dot f ys)
    rw [dot_vadd f xs ys]
    lib_int

theorem dot_vsc (c : Int) : ∀ f x : List Int, dot f (vsc c x) = c * dot f x
  | [], _ => by
    show (0 : Int) = c * 0
    lib_int
  | _ :: _, [] => by
    show (0 : Int) = c * 0
    lib_int
  | a :: f, x :: xs => by
    show a * (c * x) + dot f (vsc c xs) = c * (a * x + dot f xs)
    rw [dot_vsc c f xs]
    lib_int

theorem dot_lcomb (f : List Int) : ∀ (cs : List Int) (ws : List (List Int)), dot f (lcomb cs ws) = dot cs (ws.map (dot f))
  | [], _ => dot_nil_right f
  | _ :: _, [] => dot_nil_right f
  | c :: cs, w :: ws => by
    show dot f (vadd (vsc c w) (lcomb cs ws)) = c * dot f w + dot cs (ws.map (dot f))
    rw [dot_vadd, dot_vsc, dot_lcomb f cs ws]

theorem dot_unit : ∀ (cs : List Int) (i : Nat), dot cs (unitL i) = nth0 cs i
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | c :: cs, 0 => by
    show c * 1 + dot cs [] = c
    rw [dot_nil_right]
    lib_int
  | c :: cs, n + 1 => by
    show c * 0 + dot cs (unitL n) = nth0 cs n
    rw [dot_unit cs n]
    lib_int

/-- **dual-basis surjectivity**: if dot F w_j = d·q_j + δ_ij for all j, then the combination x = Σ c_j w_j has
    dot F x = d·(cs · q) + c_i, i.e. F · x ≡ c_i (mod d). -/
theorem surj (F : List Int) (d : Int) (ws : List (List Int)) (qs : List Int) (i : Nat)
    (hP : ws.map (dot F) = vadd (vsc d qs) (unitL i)) (cs : List Int) :
    dot F (lcomb cs ws) = d * dot cs qs + nth0 cs i := by
  rw [dot_lcomb, hP, dot_vadd, dot_vsc, dot_unit]

end ColCert6

#print axioms ColCert6.dot_vadd
#print axioms ColCert6.dot_vsc
#print axioms ColCert6.dot_lcomb
#print axioms ColCert6.dot_unit
#print axioms ColCert6.surj
