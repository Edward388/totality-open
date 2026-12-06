/-
  stmt/bsdf/Curve.lean — elliptic curves over ℚ for the full Birch–Swinnerton-Dyer statement (stmt/T39Full).
    WCurve        an integral Weierstrass equation y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆
    disc          its discriminant Δ (b₂, b₄, b₆, b₈ as usual)
    Minimal       globally minimal: for no prime p and k ≥ 1 is there an integral change of variables
                  x = u²x′ + r, y = u³y′ + su²x′ + t with u = p^k giving integral coefficients
                  (every elliptic curve over ℚ has a global minimal model, so quantifying over these covers all)
    cntAff p k    #{(x, y) ∈ (ℤ/p^k)² : F(x, y) ≡ 0}, F = y² + a₁xy + a₃y − x³ − a₂x² − a₄x − a₆
    ap p          a_p = p + 1 − #Ẽ(F_p) = p − cntAff p 1, for every prime p (on the minimal model this is the trace
                  of Frobenius at good p, and 1, −1, 0 at split multiplicative, non-split multiplicative, additive p)
    an n          the Dirichlet coefficients of L(E, s) = Π_{p ∤ Δ} (1 − a_p p^{-s} + p^{1−2s})⁻¹ Π_{p ∣ Δ} (1 − a_p p^{-s})⁻¹
  Definitions only. Lean 4 core plus stmt/bsdf/RealQ.
-/
import W2.stmt.bsdf.RealQ

namespace Open.BSDF
open LibRat Open.RQ

/-- An integral Weierstrass equation. -/
structure WCurve where
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a6 : Int

/-- zⁿ for integers. -/
def ipow (z : Int) : Nat → Int
  | 0 => 1
  | n + 1 => ipow z n * z

def b2 (E : WCurve) : Int := E.a1 * E.a1 + 4 * E.a2
def b4 (E : WCurve) : Int := 2 * E.a4 + E.a1 * E.a3
def b6 (E : WCurve) : Int := E.a3 * E.a3 + 4 * E.a6
def b8 (E : WCurve) : Int :=
  E.a1 * E.a1 * E.a6 + 4 * E.a2 * E.a6 - E.a1 * E.a3 * E.a4 + E.a2 * E.a3 * E.a3 - E.a4 * E.a4

/-- The discriminant Δ = −b₂²b₈ − 8b₄³ − 27b₆² + 9b₂b₄b₆. -/
def disc (E : WCurve) : Int :=
  -(b2 E * b2 E * b8 E) - 8 * (b4 E * b4 E * b4 E) - 27 * (b6 E * b6 E) + 9 * (b2 E * b4 E * b6 E)

/-- p is prime. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- p is prime, as a Boolean. -/
def primeB (p : Nat) : Bool := decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || !(decide (p % d = 0)))

/-- The integral change of variables with u = p^k, (r, s, t) gives integral coefficients. -/
def LowerAt (E : WCurve) (p k : Nat) : Prop :=
  ∃ r s t : Int,
    let u := ipow (Int.ofNat p) k
    u ∣ E.a1 + 2 * s ∧
    u * u ∣ E.a2 - s * E.a1 + 3 * r - s * s ∧
    u * u * u ∣ E.a3 + r * E.a1 + 2 * t ∧
    u * u * u * u ∣ E.a4 - s * E.a3 + 2 * r * E.a2 - (t + r * s) * E.a1 + 3 * r * r - 2 * s * t ∧
    u * u * u * u * u * u ∣ E.a6 + r * E.a4 + r * r * E.a2 + r * r * r - t * E.a3 - t * t - r * t * E.a1

/-- A global minimal model: no prime admits an integral change of variables with u = p^k, k ≥ 1. -/
def Minimal (E : WCurve) : Prop := ∀ p k, Prime p → 1 ≤ k → ¬ LowerAt E p k

/-- F(x, y) = y² + a₁xy + a₃y − (x³ + a₂x² + a₄x + a₆). -/
def F (E : WCurve) (x y : Int) : Int :=
  y * y + E.a1 * x * y + E.a3 * y - (x * x * x + E.a2 * x * x + E.a4 * x + E.a6)

/-- ∂F/∂x = a₁y − 3x² − 2a₂x − a₄. -/
def Fx (E : WCurve) (x y : Int) : Int := E.a1 * y - (3 * x * x + 2 * E.a2 * x + E.a4)

/-- ∂F/∂y = 2y + a₁x + a₃. -/
def Fy (E : WCurve) (x y : Int) : Int := 2 * y + E.a1 * x + E.a3

/-- z ≡ 0 mod m, as a Boolean. -/
def dvdB (m : Nat) (z : Int) : Bool := decide (z % Int.ofNat m = 0)

/-- #{(x, y) ∈ [0, q)² : F(x, y) ≡ 0 mod q}. -/
def cntMod (E : WCurve) (q : Nat) : Nat :=
  (List.range q).foldl (fun s x => (List.range q).foldl (fun s' y =>
    if dvdB q (F E (Int.ofNat x) (Int.ofNat y)) then s' + 1 else s') s) 0

/-- N_k = #{(x, y) ∈ (ℤ/p^k)² : F ≡ 0 mod p^k}. -/
def cntAff (E : WCurve) (p k : Nat) : Nat := cntMod E (p ^ k)

/-- #Ẽ_ns(F_p): the point at infinity and the affine points of the reduction where the gradient is nonzero. -/
def cntNs (E : WCurve) (p : Nat) : Nat :=
  (List.range p).foldl (fun s x => (List.range p).foldl (fun s' y =>
    let xi := Int.ofNat x
    let yi := Int.ofNat y
    if dvdB p (F E xi yi) && !(dvdB p (Fx E xi yi) && dvdB p (Fy E xi yi)) then s' + 1 else s') s) 1

/-- a_p = p + 1 − #Ẽ(F_p), with #Ẽ(F_p) = 1 + #{affine points mod p}. -/
def ap (E : WCurve) (p : Nat) : Int := Int.ofNat p - Int.ofNat (cntAff E p 1)

/-- p ∤ Δ, as a Boolean. -/
def goodB (E : WCurve) (p : Nat) : Bool := !(dvdB p (disc E))

/-- (a_{p^k}, a_{p^{k−1}}) from the local Euler factor. -/
def apkPair (E : WCurve) (p : Nat) : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 =>
    let q := apkPair E p k
    (ap E p * q.1 - (if goodB E p then Int.ofNat p else 0) * q.2, q.1)

/-- The least divisor d ≥ 2 of n (search with fuel). -/
def minFacAux (n : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | f + 1, d => if n % d = 0 then d else minFacAux n f (d + 1)

def minFac (n : Nat) : Nat := minFacAux n n 2

/-- The exponent of p in n (with fuel). -/
def vpAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if 2 ≤ p ∧ 0 < n ∧ n % p = 0 then vpAux p f (n / p) + 1 else 0

def vp (p n : Nat) : Nat := vpAux p n n

/-- a_n, multiplicative in n (with fuel). -/
def anAux (E : WCurve) : Nat → Nat → Int
  | 0, _ => 1
  | f + 1, n =>
    if n ≤ 1 then 1 else
      let p := minFac n
      let k := vp p n
      (apkPair E p k).1 * anAux E f (n / p ^ k)

/-- The n-th Dirichlet coefficient a_n of L(E, s) (a_1 = 1). -/
def an (E : WCurve) (n : Nat) : Int := anAux E n n

end Open.BSDF

#print axioms Open.BSDF.an
#print axioms Open.BSDF.Minimal
