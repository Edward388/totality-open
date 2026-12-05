/-
  ns/GalerkinCN.lean — T37: the Crank–Nicolson step of the concrete Galerkin scheme (ns/GalerkinQ), as a relation
  (the implicit step need not be computable): a′ is a CN step from a, with truncation R, viscosity ν and step h, when
      a′_k = a_k + h·(nonlin R s k − ν|k|² s_k)   for k ∈ box R,   a′_k = 0 otherwise,     s = (a + a′)/2,
  i.e. the midpoint rule for û_t = −ν|k|²û + N(û). This is the scheme of the chain's CN results (CN3DDissip,
  CNEventual, CNPalin), here on concrete rational Fourier data. Definitions only.
  Lean 4 core plus ns/GalerkinQ.
-/
import W2.ns.GalerkinQ

namespace GalerkinCN
open LibRat GalerkinQ

/-- 1/2 -/
def halfQ : Q := invQ (qI 2)

/-- the midpoint (a + a′)/2 -/
def mid (a a' : K3 → V) : K3 → V := fun k => vsc halfQ (vadd (a k) (a' k))

/-- a′ is a Crank–Nicolson step from a. -/
def CNStep (R : Nat) (ν h : Q) (a a' : K3 → V) : Prop :=
  ∀ k : K3, a' k =
    (if inBox R k then
      vadd (a k) (vsc h (vadd (nonlin R (mid a a') k) (vneg (vsc (mulQ ν (k2 k)) (mid a a' k)))))
    else vz)

/-- the truncation of a datum to box R -/
def trunc (R : Nat) (u : K3 → V) : K3 → V := fun k => if inBox R k then u k else vz

end GalerkinCN

#print axioms GalerkinCN.CNStep
