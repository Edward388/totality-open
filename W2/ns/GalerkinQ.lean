/-
  ns/GalerkinQ.lean — T37: a concrete Galerkin scheme for the 3D Navier–Stokes equations on the torus T³ = (ℝ/2πℤ)³,
  over the rationals of the chain (lib/Rat: LibRat.Q), for the fixed open statement G795 (stmt/NS).
  A velocity field is given by its Fourier coefficients û_k ∈ ℚ(i)³ (Cx = pairs of rationals), k ∈ ℤ³.
    box R            the modes k ≠ 0 with |k₁|, |k₂|, |k₃| ≤ R (the truncation)
    proj k w         the Leray projection w − k (k·w)/|k|²
    nonlin R u k     −P_k Σ_{p + q = k, p, q ∈ box R} i (û_p · q) û_q          (the Fourier form of −(u·∇)u)
    step R ν h u     û_k ↦ (û_k + h·nonlin R u k) / (1 + hν|k|²) on box R, 0 outside
                     (implicit viscosity, explicit nonlinearity — the scheme of the measurements tools/ns_bad_a.py)
    run R ν h u₀ t   t steps from the truncation of u₀ to box R
    enstrophy R u    Σ_{k ∈ box R} |k|² |û_k|²
    leQ x y          x ≤ y for rationals (cross multiplication)
  Definitions only. Lean 4 core plus lib/RatField.
-/
import W2.lib.RatField

namespace GalerkinQ
open LibRat

/-- An integer as a rational. -/
def qI (n : Int) : Q := normQ n 1 (Nat.succ_le_succ (Nat.zero_le 0))

def subQ (x y : Q) : Q := addQ x (negQ y)

/-- x ≤ y for rationals. -/
def leQ (x y : Q) : Prop := x.num * Int.ofNat y.den ≤ y.num * Int.ofNat x.den

/-- Gaussian rationals. -/
structure Cx where
  re : Q
  im : Q

def cz : Cx := ⟨zeroQ, zeroQ⟩
def cadd (a b : Cx) : Cx := ⟨addQ a.re b.re, addQ a.im b.im⟩
def cmul (a b : Cx) : Cx := ⟨subQ (mulQ a.re b.re) (mulQ a.im b.im), addQ (mulQ a.re b.im) (mulQ a.im b.re)⟩
def csc (q : Q) (a : Cx) : Cx := ⟨mulQ q a.re, mulQ q a.im⟩
/-- multiplication by i -/
def cI (a : Cx) : Cx := ⟨negQ a.im, a.re⟩
def conj (a : Cx) : Cx := ⟨a.re, negQ a.im⟩
def cnorm2 (a : Cx) : Q := addQ (mulQ a.re a.re) (mulQ a.im a.im)

/-- Modes. -/
abbrev K3 := Int × Int × Int

/-- Vectors in ℚ(i)³. -/
structure V where
  x : Cx
  y : Cx
  z : Cx

def vz : V := ⟨cz, cz, cz⟩
def vadd (a b : V) : V := ⟨cadd a.x b.x, cadd a.y b.y, cadd a.z b.z⟩
def vsc (q : Q) (a : V) : V := ⟨csc q a.x, csc q a.y, csc q a.z⟩
def vcm (c : Cx) (a : V) : V := ⟨cmul c a.x, cmul c a.y, cmul c a.z⟩
def vneg (a : V) : V := vsc (negQ oneQ) a
def vconj (a : V) : V := ⟨conj a.x, conj a.y, conj a.z⟩
def vnorm2 (a : V) : Q := addQ (addQ (cnorm2 a.x) (cnorm2 a.y)) (cnorm2 a.z)

/-- k · v -/
def kdot (k : K3) (v : V) : Cx := cadd (cadd (csc (qI k.1) v.x) (csc (qI k.2.1) v.y)) (csc (qI k.2.2) v.z)
/-- c k -/
def kvec (k : K3) (c : Cx) : V := ⟨csc (qI k.1) c, csc (qI k.2.1) c, csc (qI k.2.2) c⟩
/-- |k|² -/
def k2 (k : K3) : Q := qI (k.1 * k.1 + k.2.1 * k.2.1 + k.2.2 * k.2.2)
def ksub (k p : K3) : K3 := (k.1 - p.1, k.2.1 - p.2.1, k.2.2 - p.2.2)
def kneg (k : K3) : K3 := (-k.1, -k.2.1, -k.2.2)

/-- Leray projection. -/
def proj (k : K3) (w : V) : V := vadd w (vneg (kvec k (csc (invQ (k2 k)) (kdot k w))))

/-- k ∈ box R: k ≠ 0 and |kᵢ| ≤ R. -/
def inBox (R : Nat) (k : K3) : Bool :=
  decide (k.1.natAbs ≤ R) && decide (k.2.1.natAbs ≤ R) && decide (k.2.2.natAbs ≤ R) &&
    (k.1.natAbs + k.2.1.natAbs + k.2.2.natAbs != 0)

def lbind {α β : Type} : List α → (α → List β) → List β
  | [], _ => []
  | x :: xs, f => f x ++ lbind xs f

def rangeI (R : Nat) : List Int := (List.range (2 * R + 1)).map (fun i => Int.ofNat i - Int.ofNat R)

/-- The modes of the truncation. -/
def box (R : Nat) : List K3 :=
  (lbind (rangeI R) (fun a => lbind (rangeI R) (fun b => (rangeI R).map (fun c => (a, b, c))))).filter (inBox R)

def vsum (l : List K3) (f : K3 → V) : V := l.foldl (fun s p => vadd s (f p)) vz
def qsum (l : List K3) (f : K3 → Q) : Q := l.foldl (fun s p => addQ s (f p)) zeroQ

/-- −P_k Σ_{p + q = k} i (û_p · q) û_q over the truncation. -/
def nonlin (R : Nat) (u : K3 → V) (k : K3) : V :=
  vneg (proj k (vsum (box R) (fun p =>
    if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (u (ksub k p)) else vz)))

/-- One step: implicit viscosity, explicit nonlinearity. -/
def step (R : Nat) (ν h : Q) (u : K3 → V) : K3 → V := fun k =>
  if inBox R k then vsc (invQ (addQ oneQ (mulQ h (mulQ ν (k2 k))))) (vadd (u k) (vsc h (nonlin R u k))) else vz

/-- The run of the scheme from u₀. -/
def run (R : Nat) (ν h : Q) (u0 : K3 → V) : Nat → K3 → V
  | 0 => fun k => if inBox R k then u0 k else vz
  | t + 1 => step R ν h (run R ν h u0 t)

/-- Enstrophy Σ |k|² |û_k|² over the truncation. -/
def enstrophy (R : Nat) (u : K3 → V) : Q := qsum (box R) (fun k => mulQ (k2 k) (vnorm2 (u k)))

/-- The field of a finite list of modes. -/
def fieldOf (L : List (K3 × V)) (k : K3) : V := L.foldl (fun s e => if e.1 = k then vadd s e.2 else s) vz

/-- Real field: û_{−k} = conj û_k. -/
def RealField (L : List (K3 × V)) : Prop := ∀ k, fieldOf L (kneg k) = vconj (fieldOf L k)

/-- Divergence free: k · û_k = 0. -/
def DivFree (L : List (K3 × V)) : Prop := ∀ k, kdot k (fieldOf L k) = cz

end GalerkinQ

#print axioms GalerkinQ.run
#print axioms GalerkinQ.enstrophy
