/-
  stmt/bsdf/Points.lean — the Mordell–Weil group E(ℚ), its rank, torsion and regulator, for stmt/T39Full.
    Pt               a point of E(ℚ): none is the point at infinity O, some (x, y) an affine point
    addPt            the chord–tangent group law (λ the slope, ν = y₁ − λx₁, x₃ = λ² + a₁λ − a₂ − x₁ − x₂,
                     y₃ = −(λ + a₁)x₃ − ν − a₃; P + Q = O when Q = −P = (x₁, −y₁ − a₁x₁ − a₃))
    Basis E Ps       Ps is a basis of E(ℚ) modulo torsion: independent modulo torsion, and every point is an integer
                     combination of Ps up to a torsion point; rank E(ℚ) = Ps.length
    TorsionCount     #E(ℚ)_tors = t
    hNaive           h(P) = log max(|num x|, den x) for P = (x, y), h(O) = 0
    Regulator        det(⟨Pᵢ, Pⱼ⟩) with ⟨P, P⟩ = lim_n h(2ⁿP)/4ⁿ and ⟨P, Q⟩ = (⟨P+Q, P+Q⟩ − ⟨P, P⟩ − ⟨Q, Q⟩)/2
                     (the pairing of the Birch–Swinnerton-Dyer formula); the matrix of the level-n approximations
                     has determinant converging to the regulator
  Definitions only. Lean 4 core plus stmt/bsdf/Curve.
-/
import W2.stmt.bsdf.Curve

namespace Open.BSDF
open LibRat Open.RQ

/-- A rational point: none = O. -/
abbrev Pt := Option (Q × Q)

/-- y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆ over ℚ. -/
def OnCurveQ (E : WCurve) (x y : Q) : Prop :=
  addQ (addQ (mulQ y y) (mulQ (qI E.a1) (mulQ x y))) (mulQ (qI E.a3) y) =
    addQ (addQ (addQ (mulQ x (mulQ x x)) (mulQ (qI E.a2) (mulQ x x))) (mulQ (qI E.a4) x)) (qI E.a6)

/-- P ∈ E(ℚ). -/
def OnCurve (E : WCurve) : Pt → Prop
  | none => True
  | some (x, y) => OnCurveQ E x y

/-- −P. -/
def negPt (E : WCurve) : Pt → Pt
  | none => none
  | some (x, y) => some (x, subQ (negQ y) (addQ (mulQ (qI E.a1) x) (qI E.a3)))

/-- The third point from the slope λ. -/
def chord (E : WCurve) (x1 y1 x2 lam : Q) : Pt :=
  let nu := subQ y1 (mulQ lam x1)
  let x3 := subQ (subQ (subQ (addQ (mulQ lam lam) (mulQ (qI E.a1) lam)) (qI E.a2)) x1) x2
  some (x3, subQ (subQ (negQ (mulQ (addQ lam (qI E.a1)) x3)) nu) (qI E.a3))

/-- The group law. -/
def addPt (E : WCurve) : Pt → Pt → Pt
  | none, none => none
  | none, some q => some q
  | some p, none => some p
  | some (x1, y1), some (x2, y2) =>
    if eqQB x1 x2 then
      if isZeroQ (addQ (addQ (addQ y1 y2) (mulQ (qI E.a1) x2)) (qI E.a3)) then none
      else
        chord E x1 y1 x2
          (divQ (subQ (addQ (mulQ (qI 3) (mulQ x1 x1)) (addQ (mulQ (qI (2 * E.a2)) x1) (qI E.a4)))
                  (mulQ (qI E.a1) y1))
                (addQ (addQ (mulQ (qI 2) y1) (mulQ (qI E.a1) x1)) (qI E.a3)))
    else chord E x1 y1 x2 (divQ (subQ y2 y1) (subQ x2 x1))

/-- nP. -/
def nsmul (E : WCurve) : Nat → Pt → Pt
  | 0, _ => none
  | n + 1, P => addPt E (nsmul E n P) P

/-- mP for m ∈ ℤ. -/
def zsmul (E : WCurve) (m : Int) (P : Pt) : Pt :=
  match m with
  | .ofNat n => nsmul E n P
  | .negSucc n => negPt E (nsmul E (n + 1) P)

/-- P is a torsion point. -/
def Torsion (E : WCurve) (P : Pt) : Prop := ∃ n, 0 < n ∧ nsmul E n P = none

/-- Σ mᵢ Pᵢ. -/
def lincomb (E : WCurve) : List Int → List Pt → Pt
  | m :: ms, P :: Ps => addPt E (zsmul E m P) (lincomb E ms Ps)
  | [], _ => none
  | _ :: _, [] => none

/-- Ps is a basis of E(ℚ) modulo torsion. -/
def Basis (E : WCurve) (Ps : List Pt) : Prop :=
  (∀ P, P ∈ Ps → OnCurve E P) ∧
  (∀ ms : List Int, ms.length = Ps.length → Torsion E (lincomb E ms Ps) → ∀ m, m ∈ ms → m = 0) ∧
  (∀ Q, OnCurve E Q → ∃ ms : List Int, ms.length = Ps.length ∧
      Torsion E (addPt E Q (negPt E (lincomb E ms Ps))))

/-- #E(ℚ)_tors = t. -/
def TorsionCount (E : WCurve) (t : Nat) : Prop :=
  ∃ T : List Pt, T.length = t ∧ T.Nodup ∧ (∀ P, P ∈ T → OnCurve E P ∧ Torsion E P) ∧
    ∀ P, OnCurve E P → Torsion E P → P ∈ T

/-- max(|num x|, den x) for P = (x, y); 1 for O. -/
def hx : Pt → Nat
  | none => 1
  | some (x, _) => Nat.max (absN x.num) x.den

/-- Level-n approximation of ⟨P, P⟩: h(2ⁿP)/4ⁿ (a real, through log). -/
def hn (E : WCurve) (n : Nat) (P : Pt) : RQ := fun K =>
  divQ (logR (hx (nsmul E (2 ^ n) P)) K) (qN (4 ^ n))

/-- Level-n approximation of ⟨P, Q⟩ = (⟨P+Q, P+Q⟩ − ⟨P, P⟩ − ⟨Q, Q⟩)/2. -/
def pairN (E : WCurve) (n : Nat) (P Q : Pt) : RQ := fun K =>
  divQ (subQ (subQ (hn E n (addPt E P Q) K) (hn E n P K)) (hn E n Q K)) (qN 2)

/-- Determinant by expansion along the first row (n = size). -/
def detQ : Nat → List (List Q) → Q
  | 0, _ => oneQ
  | _ + 1, [] => oneQ
  | n + 1, row :: rest =>
    sumQ (n + 1) (fun j =>
      let s := mulQ (nthD row j zeroQ) (detQ n (rest.map (fun r => eraseAt r j)))
      if j % 2 = 0 then s else negQ s)

/-- The regulator of the basis Ps is reg. -/
def Regulator (E : WCurve) (Ps : List Pt) (reg : RQ) : Prop :=
  IsLim (fun n => fun K => detQ Ps.length (Ps.map (fun P => Ps.map (fun Q => pairN E n P Q K)))) reg

end Open.BSDF

#print axioms Open.BSDF.Basis
#print axioms Open.BSDF.Regulator
