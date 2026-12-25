/-
  stmt/bsdf/ShaR.lean — the Tate–Shafarevich group Ш(E/ℚ) as locally trivial torsors, for stmt/T39FullR2; replaces
  the torsor part (IsTorsor, IsoT, ShaCount) of stmt/bsdf/Sha.lean, which stays for its other definitions.
  Why: MapsTo g cover xs w (stmt/bsdf/Sha) asks only that some entry of w is a nonzero list. An entry such as [0]
  (or g itself) is a nonzero list that is zero in K = ℚ[t]/(g); with w = [[0], [0], [0]] every PropK against w holds
  (kmul g a [0] = [] for every a), so MapsTo g cover xs w holds for every xs at which some tuple is nonzero. Then
    IsTorsor clause 5 (μ(P, c) = c′ = μ(P′, c) ⇒ P ∝ P′) fails as soon as some E(K) has two points, and
    IsoT clauses 3 and 4 fail as soon as C(K) has two points,
  so no torsor datum satisfies IsTorsor, ShaCount E s forces s = 0, and T39fullR (which asks 0 < s) is false for
  every E whatever the truth of BSD. Here every image point is a canonical vector of K (MapsToR: entries are remainders
  mod g, KElt), so a nonzero entry is nonzero in K and PropK is equality of projective points.
    MapsToR      MapsTo with canonical image entries
    IsTorsorR    IsTorsor with MapsToR
    IsoTR        IsoT with MapsToR
    ShaCountR    Ш(E/ℚ) is finite with s elements
  Definitions only. Lean 4 core plus stmt/bsdf/Sha.
-/
import W2.stmt.bsdf.Sha

namespace Open.BSDF
open LibRat Open.RQ

/-- The cover sends xs to the projective point w, whose entries are canonical elements of K. -/
def MapsToR (g : QP) (cover : List (List IPoly)) (xs w : List QP) : Prop :=
  (∀ a, a ∈ w → KElt g a) ∧ MapsTo g cover xs w

/-- (C, μ) is a principal homogeneous space of E over ℚ. -/
def IsTorsorR (E : WCurve) (T : TorsorData) : Prop :=
  (∀ e, e ∈ T.eqs → ∃ d, Homog e d) ∧
  (∀ tup, tup ∈ T.mu → tup.length = T.n + 1 ∧ ∃ d1 d2, ∀ p, p ∈ tup → BiHomog 3 p d1 d2) ∧
  (∃ g, NF g ∧ ∃ c, PtX g T.n T.eqs c) ∧
  ∀ g, NF g →
    (∀ P c, PtE g E P → PtX g T.n T.eqs c → ∃ w, PtX g T.n T.eqs w ∧ MapsToR g T.mu (P ++ c) w) ∧
    (∀ c, PtX g T.n T.eqs c → MapsToR g T.mu (OK g ++ c) c) ∧
    (∀ P Q R c w1 w2, PtE g E P → PtE g E Q → PtE g E R → PtX g T.n T.eqs c → AddRelK g E P Q R →
      MapsToR g T.mu (Q ++ c) w1 → MapsToR g T.mu (P ++ w1) w2 → MapsToR g T.mu (R ++ c) w2) ∧
    (∀ c c', PtX g T.n T.eqs c → PtX g T.n T.eqs c' → ∃ P, PtE g E P ∧ MapsToR g T.mu (P ++ c) c') ∧
    (∀ c c' P P', PtE g E P → PtE g E P' → PtX g T.n T.eqs c →
      MapsToR g T.mu (P ++ c) c' → MapsToR g T.mu (P' ++ c) c' → PropK g P P')

/-- An E-equivariant isomorphism over ℚ between two torsors. -/
def IsoTR (E : WCurve) (T T' : TorsorData) : Prop :=
  ∃ phi : List (List IPoly),
    (∀ tup, tup ∈ phi → tup.length = T'.n + 1 ∧ ∃ d, ∀ p, p ∈ tup → Homog p d) ∧
    ∀ g, NF g →
      (∀ c, PtX g T.n T.eqs c → ∃ w, PtX g T'.n T'.eqs w ∧ MapsToR g phi c w) ∧
      (∀ w, PtX g T'.n T'.eqs w → ∃ c, PtX g T.n T.eqs c ∧ MapsToR g phi c w) ∧
      (∀ c c' w, PtX g T.n T.eqs c → PtX g T.n T.eqs c' → MapsToR g phi c w → MapsToR g phi c' w → PropK g c c') ∧
      (∀ P c c1 w1 w2, PtE g E P → PtX g T.n T.eqs c → MapsToR g T.mu (P ++ c) c1 → MapsToR g phi c1 w1 →
        MapsToR g phi c w2 → MapsToR g T'.mu (P ++ w2) w1)

/-- Ш(E/ℚ) is finite with s elements. -/
def ShaCountR (E : WCurve) (s : Nat) : Prop :=
  ∃ Ts : List TorsorData, Ts.length = s ∧ (∀ T, T ∈ Ts → IsTorsorR E T ∧ LocTriv T) ∧
    Ts.Pairwise (fun A B => ¬ IsoTR E A B) ∧
    ∀ T, IsTorsorR E T → LocTriv T → ∃ T', T' ∈ Ts ∧ IsoTR E T T'

end Open.BSDF

#print axioms Open.BSDF.MapsToR
#print axioms Open.BSDF.IsTorsorR
#print axioms Open.BSDF.IsoTR
#print axioms Open.BSDF.ShaCountR
