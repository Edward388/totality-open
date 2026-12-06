/-
  stmt/bsdf/Sha.lean — the Tate–Shafarevich group Ш(E/ℚ) as locally trivial torsors, for stmt/T39Full.
  H¹(ℚ, E) is the set of principal homogeneous spaces (C, μ) of E over ℚ up to E-equivariant ℚ-isomorphism, and
  Ш(E/ℚ) is the subset of those with a point over ℚ_p for every p and over ℝ. Here:
    number fields    K = ℚ[t]/(g), g monic irreducible over ℚ (every number field has this form; together they see
                     every point over ℚ̄); elements are remainders mod g, stored canonically
    varieties        C ⊂ ℙⁿ cut out by homogeneous polynomials with integer coefficients; E ⊂ ℙ² by its
                     homogeneous Weierstrass cubic
    morphisms        a finite list of tuples of (bi)homogeneous polynomials: at every point over every K some tuple
                     is nonzero, and the nonzero ones are proportional to the image point
    torsor           C nonempty over some K; μ : E × C → C a morphism with μ(O, c) = c, μ(P + Q, c) = μ(P, μ(Q, c)),
                     and for all c, c′ ∈ C(K) exactly one P ∈ E(K) with μ(P, c) = c′ (over each K; the point P is
                     unique over ℚ̄, hence fixed by Galois, hence in E(K))
    isomorphism      a morphism φ : C → C′ over ℚ, bijective on K-points for every K, with φ(μ(P, c)) = μ′(P, φ(c))
    locally trivial  for each prime p and each k a primitive integer solution mod p^k (by compactness of ℙⁿ(ℤ_p)
                     this is C(ℚ_p) ≠ ∅), and for each ε > 0 a rational point with max |wᵢ| = 1 where every equation
                     is ≤ ε in absolute value (by compactness this is C(ℝ) ≠ ∅)
    ShaCount E s     Ш(E/ℚ) is finite with s elements
  Definitions only. Lean 4 core plus stmt/bsdf/Points.
-/
import W2.stmt.bsdf.Points

namespace Open.BSDF
open LibRat Open.RQ

/-! ## Polynomials with integer coefficients, evaluated in any ring -/

/-- A polynomial: a list of monomials (coefficient, exponent of each variable in order). -/
abbrev IPoly := List (Int × List Nat)

def powG {A : Type} (mul : A → A → A) (one : A) (a : A) : Nat → A
  | 0 => one
  | n + 1 => mul (powG mul one a n) a

def monoG {A : Type} (mul : A → A → A) (one : A) : List Nat → List A → A
  | e :: es, x :: xs => mul (powG mul one x e) (monoG mul one es xs)
  | [], _ => one
  | _ :: _, [] => one

def evalG {A : Type} (add mul : A → A → A) (zero one : A) (ofInt : Int → A) (p : IPoly) (xs : List A) : A :=
  p.foldl (fun s m => add s (mul (ofInt m.1) (monoG mul one m.2 xs))) zero

def sumN (l : List Nat) : Nat := l.foldl (· + ·) 0

/-- Homogeneous of degree d. -/
def Homog (p : IPoly) (d : Nat) : Prop := ∀ m, m ∈ p → sumN m.2 = d

/-- Bihomogeneous of degree (d₁, d₂) in the first a variables and the rest. -/
def BiHomog (a : Nat) (p : IPoly) (d1 d2 : Nat) : Prop :=
  ∀ m, m ∈ p → sumN (takeN a m.2) = d1 ∧ sumN (dropN a m.2) = d2

def evalInt (p : IPoly) (xs : List Int) : Int := evalG (· + ·) (· * ·) 0 1 id p xs

def evalQ (p : IPoly) (xs : List Q) : Q := evalG addQ mulQ zeroQ oneQ qI p xs

/-! ## Number fields ℚ[t]/(g) -/

/-- Polynomials in t with rational coefficients (lowest degree first). -/
abbrev QP := List Q

def padd : QP → QP → QP
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => addQ x y :: padd a b

def pscale (c : Q) (a : QP) : QP := a.map (mulQ c)

def pmul : QP → QP → QP
  | [], _ => []
  | x :: a, b => padd (pscale x b) (zeroQ :: pmul a b)

/-- Drop the zero leading coefficients. -/
def pnorm (a : QP) : QP := (a.reverse.dropWhile isZeroQ).reverse

def pshift (n : Nat) (a : QP) : QP := List.replicate n zeroQ ++ a

def pmodAux (g : QP) : Nat → QP → QP
  | 0, a => pnorm a
  | f + 1, a =>
    let a' := pnorm a
    if a'.length < g.length then a'
    else pmodAux g f (padd a' (pscale (negQ (lastD a' zeroQ)) (pshift (a'.length - g.length) g)))

/-- The remainder of a modulo the monic g. -/
def pmod (g a : QP) : QP := pmodAux g (a.length + 1) a

/-- g is monic, irreducible over ℚ, of degree ≥ 1 (so ℚ[t]/(g) is a number field). -/
def NF (g : QP) : Prop :=
  pnorm g = g ∧ 2 ≤ g.length ∧ lastD g zeroQ = oneQ ∧
  ∀ a b : QP, 2 ≤ (pnorm a).length → 2 ≤ (pnorm b).length → pnorm (pmul a b) ≠ g

/-- a is a canonical element of ℚ[t]/(g). -/
def KElt (g a : QP) : Prop := pmod g a = a

def kadd (g a b : QP) : QP := pmod g (padd a b)
def kmul (g a b : QP) : QP := pmod g (pmul a b)
def kneg (g a : QP) : QP := pmod g (pscale (negQ oneQ) a)
def kofInt (g : QP) (c : Int) : QP := pmod g [qI c]
def kone (g : QP) : QP := kofInt g 1

def evalK (g : QP) (p : IPoly) (xs : List QP) : QP := evalG (kadd g) (kmul g) [] (kone g) (kofInt g) p xs

/-! ## Projective points over K -/

/-- A nonzero vector of canonical elements of length n + 1. -/
def VecK (g : QP) (n : Nat) (v : List QP) : Prop :=
  v.length = n + 1 ∧ (∀ a, a ∈ v → KElt g a) ∧ ∃ a, a ∈ v ∧ a ≠ []

/-- v and w are proportional (the same projective point when both are nonzero). -/
def PropK (g : QP) (v w : List QP) : Prop :=
  ∀ i j, kmul g (nthD v i []) (nthD w j []) = kmul g (nthD v j []) (nthD w i [])

/-- v ∈ X(K) for X ⊂ ℙⁿ cut out by eqs. -/
def PtX (g : QP) (n : Nat) (eqs : List IPoly) (v : List QP) : Prop :=
  VecK g n v ∧ ∀ e, e ∈ eqs → evalK g e v = []

/-- The homogeneous Weierstrass cubic Y²Z + a₁XYZ + a₃YZ² − X³ − a₂X²Z − a₄XZ² − a₆Z³. -/
def eqE (E : WCurve) : IPoly :=
  [(1, [0, 2, 1]), (E.a1, [1, 1, 1]), (E.a3, [0, 1, 2]), (-1, [3, 0, 0]), (-E.a2, [2, 0, 1]),
   (-E.a4, [1, 0, 2]), (-E.a6, [0, 0, 3])]

/-- P ∈ E(K). -/
def PtE (g : QP) (E : WCurve) (P : List QP) : Prop := PtX g 2 [eqE E] P

/-- The point O = [0 : 1 : 0]. -/
def OK (g : QP) : List QP := [[], kone g, []]

/-- The affine sum (x₁, y₁) + (x₂, y₂) is the projective point R. -/
def AffAddK (g : QP) (E : WCurve) (x1 y1 x2 y2 : QP) (R : List QP) : Prop :=
  let c := kofInt g
  let s := kadd g (kadd g (kadd g y1 y2) (kmul g (c E.a1) x2)) (c E.a3)
  ((x1 = x2 ∧ s = []) → PropK g R (OK g)) ∧
  (¬ (x1 = x2 ∧ s = []) → ∃ lam : QP, KElt g lam ∧
    ((x1 ≠ x2 ∧ kmul g lam (kadd g x2 (kneg g x1)) = kadd g y2 (kneg g y1)) ∨
     (x1 = x2 ∧ kmul g lam (kadd g (kadd g (kmul g (c 2) y1) (kmul g (c E.a1) x1)) (c E.a3)) =
        kadd g (kadd g (kadd g (kmul g (c 3) (kmul g x1 x1)) (kmul g (c (2 * E.a2)) x1)) (c E.a4))
          (kneg g (kmul g (c E.a1) y1)))) ∧
    (let nu := kadd g y1 (kneg g (kmul g lam x1))
    let x3 := kadd g (kadd g (kadd g (kadd g (kmul g lam lam) (kmul g (c E.a1) lam)) (kneg g (c E.a2)))
      (kneg g x1)) (kneg g x2)
    let y3 := kadd g (kadd g (kneg g (kmul g (kadd g lam (c E.a1)) x3)) (kneg g nu)) (kneg g (c E.a3))
    PropK g R [x3, y3, kone g]))

/-- P + Q = R in E(K) (projective coordinates [X : Y : Z]; O is the point with Z = 0). -/
def AddRelK (g : QP) (E : WCurve) (P Q R : List QP) : Prop :=
  let zP := nthD P 2 []
  let zQ := nthD Q 2 []
  (zP = [] → PropK g R Q) ∧ (zQ = [] → PropK g R P) ∧
  (zP ≠ [] → zQ ≠ [] → ∀ x1 y1 x2 y2 : QP,
    nthD P 0 [] = kmul g x1 zP → nthD P 1 [] = kmul g y1 zP →
    nthD Q 0 [] = kmul g x2 zQ → nthD Q 1 [] = kmul g y2 zQ → AffAddK g E x1 y1 x2 y2 R)

/-! ## Morphisms given by covers of polynomial tuples -/

def valAt (g : QP) (tup : List IPoly) (xs : List QP) : List QP := tup.map (fun p => evalK g p xs)

def NzK (v : List QP) : Prop := ∃ a, a ∈ v ∧ a ≠ []

/-- The cover sends the point xs to the projective point w. -/
def MapsTo (g : QP) (cover : List (List IPoly)) (xs w : List QP) : Prop :=
  NzK w ∧ (∃ tup, tup ∈ cover ∧ NzK (valAt g tup xs)) ∧
  ∀ tup, tup ∈ cover → NzK (valAt g tup xs) → PropK g (valAt g tup xs) w

/-! ## Torsors -/

/-- A curve C ⊂ ℙⁿ with a map μ : E × C → C given in the variables X, Y, Z, W₀, …, Wₙ. -/
structure TorsorData where
  n : Nat
  eqs : List IPoly
  mu : List (List IPoly)

/-- (C, μ) is a principal homogeneous space of E over ℚ. -/
def IsTorsor (E : WCurve) (T : TorsorData) : Prop :=
  (∀ e, e ∈ T.eqs → ∃ d, Homog e d) ∧
  (∀ tup, tup ∈ T.mu → tup.length = T.n + 1 ∧ ∃ d1 d2, ∀ p, p ∈ tup → BiHomog 3 p d1 d2) ∧
  (∃ g, NF g ∧ ∃ c, PtX g T.n T.eqs c) ∧
  ∀ g, NF g →
    (∀ P c, PtE g E P → PtX g T.n T.eqs c → ∃ w, PtX g T.n T.eqs w ∧ MapsTo g T.mu (P ++ c) w) ∧
    (∀ c, PtX g T.n T.eqs c → MapsTo g T.mu (OK g ++ c) c) ∧
    (∀ P Q R c w1 w2, PtE g E P → PtE g E Q → PtE g E R → PtX g T.n T.eqs c → AddRelK g E P Q R →
      MapsTo g T.mu (Q ++ c) w1 → MapsTo g T.mu (P ++ w1) w2 → MapsTo g T.mu (R ++ c) w2) ∧
    (∀ c c', PtX g T.n T.eqs c → PtX g T.n T.eqs c' → ∃ P, PtE g E P ∧ MapsTo g T.mu (P ++ c) c') ∧
    (∀ c c' P P', PtE g E P → PtE g E P' → PtX g T.n T.eqs c →
      MapsTo g T.mu (P ++ c) c' → MapsTo g T.mu (P' ++ c) c' → PropK g P P')

/-- An E-equivariant isomorphism over ℚ between two torsors. -/
def IsoT (E : WCurve) (T T' : TorsorData) : Prop :=
  ∃ phi : List (List IPoly),
    (∀ tup, tup ∈ phi → tup.length = T'.n + 1 ∧ ∃ d, ∀ p, p ∈ tup → Homog p d) ∧
    ∀ g, NF g →
      (∀ c, PtX g T.n T.eqs c → ∃ w, PtX g T'.n T'.eqs w ∧ MapsTo g phi c w) ∧
      (∀ w, PtX g T'.n T'.eqs w → ∃ c, PtX g T.n T.eqs c ∧ MapsTo g phi c w) ∧
      (∀ c c' w, PtX g T.n T.eqs c → PtX g T.n T.eqs c' → MapsTo g phi c w → MapsTo g phi c' w → PropK g c c') ∧
      (∀ P c c1 w1 w2, PtE g E P → PtX g T.n T.eqs c → MapsTo g T.mu (P ++ c) c1 → MapsTo g phi c1 w1 →
        MapsTo g phi c w2 → MapsTo g T'.mu (P ++ w2) w1)

/-- C has a point over ℚ_p for every p and over ℝ. -/
def LocTriv (T : TorsorData) : Prop :=
  (∀ p k, Prime p → ∃ w : List Int, w.length = T.n + 1 ∧ (∃ a, a ∈ w ∧ ¬ (Int.ofNat p ∣ a)) ∧
      ∀ e, e ∈ T.eqs → ipow (Int.ofNat p) k ∣ evalInt e w) ∧
  (∀ ε, PosQ ε → ∃ w : List Q, w.length = T.n + 1 ∧ (∀ a, a ∈ w → leQ (absQ a) oneQ) ∧
      (∃ a, a ∈ w ∧ absQ a = oneQ) ∧ ∀ e, e ∈ T.eqs → leQ (absQ (evalQ e w)) ε)

/-- Ш(E/ℚ) is finite with s elements. -/
def ShaCount (E : WCurve) (s : Nat) : Prop :=
  ∃ Ts : List TorsorData, Ts.length = s ∧ (∀ T, T ∈ Ts → IsTorsor E T ∧ LocTriv T) ∧
    Ts.Pairwise (fun A B => ¬ IsoT E A B) ∧
    ∀ T, IsTorsor E T → LocTriv T → ∃ T', T' ∈ Ts ∧ IsoT E T T'

end Open.BSDF

#print axioms Open.BSDF.IsTorsor
#print axioms Open.BSDF.ShaCount
