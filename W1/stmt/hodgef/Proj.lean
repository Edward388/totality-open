/-
  stmt/hodgef/Proj.lean — layer H1 of the full Hodge statement (HodgeFull): complex numbers, homogeneous polynomials
  with complex coefficients, the points of a projective variety X ⊂ ℙᴺ(ℂ), and smoothness.
    CR                 a complex number: a Cauchy sequence of Gaussian rationals (pairs of rationals)
    CPoly              a polynomial with complex coefficients (monomials: coefficient, exponents)
    PtX N eqs z        z ∈ ℂᴺ⁺¹ ∖ 0 with f(z) = 0 for every f in eqs (a point of X, as a vector of its cone)
    SmoothProj N n eqs X ⊂ ℙᴺ is smooth projective of pure dimension n: the equations are homogeneous and at every
                       point of X their Jacobian matrix has rank N − n (some (N − n)-minor is nonzero and every
                       (N − n + 1)-minor vanishes); then the equations cut out X with its reduced structure, and
                       every smooth projective variety has such equations (all generators of its homogeneous ideal)
  Definitions only. Lean 4 core plus stmt/bsdf/RealQ.
-/
import W1.stmt.bsdf.RealQ

namespace Open.HodgeF
open LibRat Open.RQ

/-! ## Gaussian rationals and complex numbers -/

/-- A Gaussian rational a + bi. -/
abbrev GQ := Q × Q

def gadd (a b : GQ) : GQ := (addQ a.1 b.1, addQ a.2 b.2)
def gmul (a b : GQ) : GQ := (subQ (mulQ a.1 b.1) (mulQ a.2 b.2), addQ (mulQ a.1 b.2) (mulQ a.2 b.1))
def gneg (a : GQ) : GQ := (negQ a.1, negQ a.2)
def gsub (a b : GQ) : GQ := gadd a (gneg b)
def gzero : GQ := (zeroQ, zeroQ)
def gone : GQ := (oneQ, zeroQ)
def gnat (n : Nat) : GQ := (qN n, zeroQ)
/-- |a|². -/
def gnorm2 (a : GQ) : Q := addQ (mulQ a.1 a.1) (mulQ a.2 a.2)

/-- A complex number, given by Gaussian-rational approximations. -/
abbrev CR := Nat → GQ

def CauchyC (z : CR) : Prop :=
  ∀ e, PosQ e → ∃ N, ∀ m n, N ≤ m → N ≤ n → leQ (gnorm2 (gsub (z m) (z n))) (mulQ e e)

/-- |lim z − lim w| ≤ e. -/
def DistC (z w : CR) (e : Q) : Prop :=
  ∀ η, PosQ η → ∃ N, ∀ n, N ≤ n → leQ (gnorm2 (gsub (z n) (w n))) (mulQ (addQ e η) (addQ e η))

def EqC (z w : CR) : Prop := DistC z w zeroQ

def zeroC : CR := fun _ => gzero

/-- lim z ≠ 0. -/
def NeZeroC (z : CR) : Prop := ∃ e, PosQ e ∧ ∃ N, ∀ n, N ≤ n → leQ (mulQ e e) (gnorm2 (z n))

/-! ## Polynomials with complex coefficients -/

/-- A polynomial: monomials (coefficient, exponent of each variable in order). -/
abbrev CPoly := List (CR × List Nat)

def gpow (a : GQ) : Nat → GQ
  | 0 => gone
  | n + 1 => gmul (gpow a n) a

def gmono : List Nat → List GQ → GQ
  | e :: es, x :: xs => gmul (gpow x e) (gmono es xs)
  | [], _ => gone
  | _ :: _, [] => gone

/-- f(z), at approximation index n. -/
def evalC (f : CPoly) (z : List CR) : CR := fun n =>
  f.foldl (fun s m => gadd s (gmul (m.1 n) (gmono m.2 (z.map (fun c => c n))))) gzero

def sumN (l : List Nat) : Nat := l.foldl (· + ·) 0

/-- Homogeneous of degree d. -/
def HomogC (f : CPoly) (d : Nat) : Prop := ∀ m, m ∈ f → sumN m.2 = d

/-- ∂/∂zᵢ of a monomial exponent list: (coefficient factor eᵢ, new exponents). -/
def dExp : Nat → List Nat → Nat × List Nat
  | _, [] => (0, [])
  | 0, e :: es => (e, (e - 1) :: es)
  | i + 1, e :: es => let r := dExp i es; (r.1, e :: r.2)

/-- ∂f/∂zᵢ. -/
def dPoly (i : Nat) (f : CPoly) : CPoly :=
  f.map (fun m => let r := dExp i m.2; (fun n => gmul (gnat r.1) (m.1 n), r.2))

/-! ## Points and smoothness -/

/-- z is a nonzero vector of ℂᴺ⁺¹ on which every equation vanishes. -/
def PtX (N : Nat) (eqs : List CPoly) (z : List CR) : Prop :=
  z.length = N + 1 ∧ (∀ c, c ∈ z → CauchyC c) ∧ (∃ c, c ∈ z ∧ NeZeroC c) ∧
  ∀ f, f ∈ eqs → EqC (evalC f z) zeroC

/-- Determinant over the Gaussian rationals (expansion along the first row; n = size). -/
def gdet : Nat → List (List GQ) → GQ
  | 0, _ => gone
  | _ + 1, [] => gone
  | n + 1, row :: rest =>
    (List.range (n + 1)).foldl (fun s j =>
      let t := gmul (nthD row j gzero) (gdet n (rest.map (fun r => eraseAt r j)))
      gadd s (if j % 2 = 0 then t else gneg t)) gzero

/-- A strictly increasing list of indices below b. -/
def IdxSet (b : Nat) : List Nat → Prop
  | [] => True
  | [i] => i < b
  | i :: j :: l => i < j ∧ IdxSet b (j :: l)

/-- The minor of the Jacobian of eqs at z with the given rows (equations) and columns (variables). -/
def jacMinor (eqs : List CPoly) (z : List CR) (rows cols : List Nat) : CR := fun n =>
  gdet rows.length (rows.map (fun r => cols.map (fun c => evalC (dPoly c (nthD eqs r [])) z n)))

/-- X ⊂ ℙᴺ cut out by eqs is smooth projective of pure dimension n (n ≤ N). -/
def SmoothProj (N n : Nat) (eqs : List CPoly) : Prop :=
  n ≤ N ∧ (∀ f, f ∈ eqs → (∀ m, m ∈ f → CauchyC m.1) ∧ ∃ d, HomogC f d) ∧
  ∀ z, PtX N eqs z →
    (∃ rows cols, rows.length = N - n ∧ cols.length = N - n ∧ IdxSet eqs.length rows ∧ IdxSet (N + 1) cols ∧
      NeZeroC (jacMinor eqs z rows cols)) ∧
    (∀ rows cols, rows.length = N - n + 1 → cols.length = N - n + 1 → IdxSet eqs.length rows →
      IdxSet (N + 1) cols → EqC (jacMinor eqs z rows cols) zeroC)

end Open.HodgeF

#print axioms Open.HodgeF.PtX
#print axioms Open.HodgeF.SmoothProj
