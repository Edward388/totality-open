/-
  stmt/bsdf/ShaR2.lean — the Tate-Shafarevich group as locally trivial torsors, for stmt/T39FullR3; replaces the
  torsor part (IsTorsorR, IsoTR, ShaCountR) of stmt/bsdf/ShaR.lean.
  Why: in IsTorsorR clause 3 and IsoTR clause 4 an image list (w1, c1, w2) is fed back into a cover as an input
  point, but it is only asked to be a value (MapsToR), not a point of the torsor. A value may be a list of another
  length: [0, y] is proportional to [0 : y : 0], and the cover, which reads the missing third coordinate as 1
  (monoG), evaluates it at [0 : y : 1]. The standard axioms are stated for points of C: mu(P, mu(Q, c)) = mu(P + Q, c)
  for c in C, and the equivariance phi(mu(P, c)) = mu'(P, phi(c)) for c in C. Here every such fed-back list is a
  point of the torsor (PtX), which is what the standard axioms say since mu(Q, c) and phi(c) are points of C, C'.
    IsTorsorR2   IsTorsorR with w1 in C in clause 3
    IsoTR2       IsoTR with c1 in C and w2 in C' in the equivariance clause
    ShaCountR2   Sha(E/Q) is finite with s elements
  Definitions only. Lean 4 core plus stmt/bsdf/ShaR.
-/
import W2.stmt.bsdf.ShaR

namespace Open.BSDF
open LibRat Open.RQ

/-- (C, mu) is a principal homogeneous space of E over Q. -/
def IsTorsorR2 (E : WCurve) (T : TorsorData) : Prop :=
  (∀ e, e ∈ T.eqs → ∃ d, Homog e d) ∧
  (∀ tup, tup ∈ T.mu → tup.length = T.n + 1 ∧ ∃ d1 d2, ∀ p, p ∈ tup → BiHomog 3 p d1 d2) ∧
  (∃ g, NF g ∧ ∃ c, PtX g T.n T.eqs c) ∧
  ∀ g, NF g →
    (∀ P c, PtE g E P → PtX g T.n T.eqs c → ∃ w, PtX g T.n T.eqs w ∧ MapsToR g T.mu (P ++ c) w) ∧
    (∀ c, PtX g T.n T.eqs c → MapsToR g T.mu (OK g ++ c) c) ∧
    (∀ P Q R c w1 w2, PtE g E P → PtE g E Q → PtE g E R → PtX g T.n T.eqs c → PtX g T.n T.eqs w1 →
      AddRelK g E P Q R → MapsToR g T.mu (Q ++ c) w1 → MapsToR g T.mu (P ++ w1) w2 → MapsToR g T.mu (R ++ c) w2) ∧
    (∀ c c', PtX g T.n T.eqs c → PtX g T.n T.eqs c' → ∃ P, PtE g E P ∧ MapsToR g T.mu (P ++ c) c') ∧
    (∀ c c' P P', PtE g E P → PtE g E P' → PtX g T.n T.eqs c →
      MapsToR g T.mu (P ++ c) c' → MapsToR g T.mu (P' ++ c) c' → PropK g P P')

/-- An E-equivariant isomorphism over Q between two torsors. -/
def IsoTR2 (E : WCurve) (T T' : TorsorData) : Prop :=
  ∃ phi : List (List IPoly),
    (∀ tup, tup ∈ phi → tup.length = T'.n + 1 ∧ ∃ d, ∀ p, p ∈ tup → Homog p d) ∧
    ∀ g, NF g →
      (∀ c, PtX g T.n T.eqs c → ∃ w, PtX g T'.n T'.eqs w ∧ MapsToR g phi c w) ∧
      (∀ w, PtX g T'.n T'.eqs w → ∃ c, PtX g T.n T.eqs c ∧ MapsToR g phi c w) ∧
      (∀ c c' w, PtX g T.n T.eqs c → PtX g T.n T.eqs c' → MapsToR g phi c w → MapsToR g phi c' w → PropK g c c') ∧
      (∀ P c c1 w1 w2, PtE g E P → PtX g T.n T.eqs c → PtX g T.n T.eqs c1 → PtX g T'.n T'.eqs w2 →
        MapsToR g T.mu (P ++ c) c1 → MapsToR g phi c1 w1 → MapsToR g phi c w2 → MapsToR g T'.mu (P ++ w2) w1)

/-- Sha(E/Q) is finite with s elements. -/
def ShaCountR2 (E : WCurve) (s : Nat) : Prop :=
  ∃ Ts : List TorsorData, Ts.length = s ∧ (∀ T, T ∈ Ts → IsTorsorR2 E T ∧ LocTriv T) ∧
    Ts.Pairwise (fun A B => ¬ IsoTR2 E A B) ∧
    ∀ T, IsTorsorR2 E T → LocTriv T → ∃ T', T' ∈ Ts ∧ IsoTR2 E T T'

end Open.BSDF

#print axioms Open.BSDF.IsTorsorR2
#print axioms Open.BSDF.IsoTR2
#print axioms Open.BSDF.ShaCountR2
