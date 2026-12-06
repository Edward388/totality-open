/-
  stmt/bsdf/Local.lean — the real period and the Tamagawa numbers, for stmt/T39Full.
    RealPeriod E Ω   Ω = ∫_{E(ℝ)} |ω| for the invariant differential ω = dx/(2y + a₁x + a₃) of the minimal model.
                     On E(ℝ), 2y + a₁x + a₃ = ±√f(x), f = 4x³ + b₂x² + 2b₄x + b₆, so Ω = 2 ∫_{f > 0} dx/√f(x); Ω is
                     the supremum of the lower sums 2 Σ vᵢ (βᵢ − αᵢ) over disjoint rational intervals [αᵢ, βᵢ] with
                     f > 0 and vᵢ² f ≤ 1 at every rational point of [αᵢ, βᵢ].
    TamagawaIs E p c c = [E(ℚ_p) : E₀(ℚ_p)]: ℚ_p is the completion of ℚ (p-adic Cauchy sequences of rationals),
                     E(ℚ_p) its points with the chord–tangent group law (a relation, the slope given in ℚ_p),
                     E₀(ℚ_p) the points with x, y ∉ ℤ_p (they reduce to O on the minimal model) or with x, y ∈ ℤ_p
                     and nonsingular reduction mod p; c is the number of cosets P + E₀(ℚ_p).
    TamProd E C      C = Π_{p ∣ Δ} c_p.
  Definitions only. Lean 4 core plus stmt/bsdf/Curve.
-/
import W2.stmt.bsdf.Curve

namespace Open.BSDF
open LibRat Open.RQ

/-- f(x) = 4x³ + b₂x² + 2b₄x + b₆. -/
def fcub (E : WCurve) (x : Q) : Q :=
  addQ (addQ (addQ (mulQ (qI 4) (mulQ x (mulQ x x))) (mulQ (qI (b2 E)) (mulQ x x)))
    (mulQ (qI (2 * b4 E)) x)) (qI (b6 E))

/-- Disjoint increasing rational intervals [α, β] with heights v: f > 0 and v² f ≤ 1 on the rationals of each. -/
def AdmL (E : WCurve) : List (Q × Q × Q) → Prop
  | [] => True
  | (α, β, v) :: rest =>
    ltQ α β ∧ NNQ v ∧
    (∀ x, leQ α x → leQ x β → PosQ (fcub E x) ∧ leQ (mulQ (mulQ v v) (fcub E x)) oneQ) ∧
    (match rest with
     | [] => True
     | (α', _, _) :: _ => leQ β α') ∧
    AdmL E rest

/-- The lower sum 2 Σ v (β − α). -/
def lowSum : List (Q × Q × Q) → Q
  | [] => zeroQ
  | (α, β, v) :: rest => addQ (mulQ (qI 2) (mulQ v (subQ β α))) (lowSum rest)

/-- Ω = ∫_{E(ℝ)} |ω| (the supremum of the admissible lower sums). -/
def RealPeriod (E : WCurve) (Om : RQ) : Prop :=
  CauchyQ Om ∧
  (∀ L, AdmL E L → LeR (cR (lowSum L)) Om) ∧
  (∀ e, PosQ e → ∃ L, AdmL E L ∧ LeR Om (cR (addQ (lowSum L) e)))

/-- v_p(x) ≥ k (x = 0 included). -/
def PDiv (p k : Nat) (x : Q) : Prop := Int.ofNat (p ^ k) ∣ x.num ∧ ¬ (p ∣ x.den)

/-- A p-adic number, given by rational approximations. -/
abbrev PQ := Nat → Q

/-- The approximations form a p-adic Cauchy sequence. -/
def PCauchy (p : Nat) (x : PQ) : Prop := ∀ k, ∃ N, ∀ m n, N ≤ m → N ≤ n → PDiv p k (subQ (x m) (x n))

/-- lim x = lim y in ℚ_p. -/
def PEq (p : Nat) (x y : PQ) : Prop := ∀ k, ∃ N, ∀ n, N ≤ n → PDiv p k (subQ (x n) (y n))

/-- lim x ∈ ℤ_p. -/
def PInt (p : Nat) (x : PQ) : Prop := ∃ N, ∀ n, N ≤ n → PDiv p 0 (x n)

def pc (q : Q) : PQ := fun _ => q
def qpadd (x y : PQ) : PQ := fun n => addQ (x n) (y n)
def qpsub (x y : PQ) : PQ := fun n => subQ (x n) (y n)
def qpmul (x y : PQ) : PQ := fun n => mulQ (x n) (y n)

/-- F(x, y) over ℚ. -/
def FQ (E : WCurve) (x y : Q) : Q :=
  subQ (addQ (addQ (mulQ y y) (mulQ (qI E.a1) (mulQ x y))) (mulQ (qI E.a3) y))
    (addQ (addQ (addQ (mulQ x (mulQ x x)) (mulQ (qI E.a2) (mulQ x x))) (mulQ (qI E.a4) x)) (qI E.a6))

/-- ∂F/∂x and ∂F/∂y over ℚ. -/
def FxQ (E : WCurve) (x y : Q) : Q :=
  subQ (mulQ (qI E.a1) y) (addQ (addQ (mulQ (qI 3) (mulQ x x)) (mulQ (qI (2 * E.a2)) x)) (qI E.a4))
def FyQ (E : WCurve) (x y : Q) : Q := addQ (addQ (mulQ (qI 2) y) (mulQ (qI E.a1) x)) (qI E.a3)

/-- A point of E(ℚ_p): none = O. -/
abbrev PPt := Option (PQ × PQ)

def OnCurveP (p : Nat) (E : WCurve) : PPt → Prop
  | none => True
  | some (x, y) => PCauchy p x ∧ PCauchy p y ∧ PEq p (fun n => FQ E (x n) (y n)) (pc zeroQ)

/-- Equality of points of E(ℚ_p). -/
def PtEqP (p : Nat) : PPt → PPt → Prop
  | none, none => True
  | none, some _ => False
  | some _, none => False
  | some (x, y), some (x', y') => PEq p x x' ∧ PEq p y y'

/-- P + Q = R in E(ℚ_p). -/
def AddRelP (p : Nat) (E : WCurve) : PPt → PPt → PPt → Prop
  | none, Q, R => PtEqP p Q R
  | some P, none, R => PtEqP p (some P) R
  | some (x1, y1), some (x2, y2), R =>
    let s := qpadd (qpadd (qpadd y1 y2) (qpmul (pc (qI E.a1)) x2)) (pc (qI E.a3))
    ((PEq p x1 x2 ∧ PEq p s (pc zeroQ)) → PtEqP p none R) ∧
    (¬ (PEq p x1 x2 ∧ PEq p s (pc zeroQ)) → ∃ lam : PQ, PCauchy p lam ∧
      ((¬ PEq p x1 x2 ∧ PEq p (qpmul lam (qpsub x2 x1)) (qpsub y2 y1)) ∨
       (PEq p x1 x2 ∧ PEq p (qpmul lam (fun n => FyQ E (x1 n) (y1 n))) (fun n => negQ (FxQ E (x1 n) (y1 n))))) ∧
      (let nu := qpsub y1 (qpmul lam x1)
       let x3 := qpsub (qpsub (qpsub (qpadd (qpmul lam lam) (qpmul (pc (qI E.a1)) lam)) (pc (qI E.a2))) x1) x2
       let y3 := qpsub (qpsub (fun n => negQ (mulQ (addQ (lam n) (qI E.a1)) (x3 n))) nu) (pc (qI E.a3))
       PtEqP p (some (x3, y3)) R))

/-- P ∈ E₀(ℚ_p): O, or x, y not both in ℤ_p, or x, y ∈ ℤ_p with nonsingular reduction. -/
def InE0 (p : Nat) (E : WCurve) : PPt → Prop
  | none => True
  | some (x, y) => ¬ (PInt p x ∧ PInt p y) ∨
      (PInt p x ∧ PInt p y ∧ ∃ N, ∀ n, N ≤ n →
        ¬ (PDiv p 1 (FxQ E (x n) (y n)) ∧ PDiv p 1 (FyQ E (x n) (y n))))

/-- Q ∈ P + E₀(ℚ_p). -/
def SameCoset (p : Nat) (E : WCurve) (P Q : PPt) : Prop :=
  ∃ R, OnCurveP p E R ∧ InE0 p E R ∧ AddRelP p E P R Q

/-- c_p = [E(ℚ_p) : E₀(ℚ_p)] = c: c coset representatives, pairwise in different cosets, covering E(ℚ_p). -/
def TamagawaIs (E : WCurve) (p c : Nat) : Prop :=
  ∃ Ps : List PPt, Ps.length = c ∧ (∀ P, P ∈ Ps → OnCurveP p E P) ∧
    Ps.Pairwise (fun P P' => ¬ SameCoset p E P P') ∧
    ∀ Q, OnCurveP p E Q → ∃ P, P ∈ Ps ∧ SameCoset p E P Q

/-- Π_{p ∣ Δ, p ≤ |Δ|} cp p. -/
def tamProd (E : WCurve) (cp : Nat → Nat) : Nat :=
  (List.range ((disc E).natAbs + 1)).foldl
    (fun s p => if primeB p && dvdB p (disc E) then s * cp p else s) 1

/-- C = Π_{p ∣ Δ} c_p. -/
def TamProd (E : WCurve) (C : Nat) : Prop :=
  ∃ cp : Nat → Nat, (∀ p, Prime p → (Int.ofNat p) ∣ disc E → TamagawaIs E p (cp p)) ∧ C = tamProd E cp

end Open.BSDF

#print axioms Open.BSDF.RealPeriod
#print axioms Open.BSDF.TamagawaIs
