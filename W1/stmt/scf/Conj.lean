/-
  stmt/scf/Conj.lean — layer SC3 of the standard conjectures statement (SC_MAP ST-4): Grothendieck's standard
  conjectures B, C, D, I for a smooth projective complex variety X ⊂ ℙᴺ of dimension n, with Betti cohomology,
  classes compared through integrals of closed basic forms (stmt/scf/Cyc). X × X ⊂ ℙ^((N+1)²−1) by the Segre
  equations (stmt/scf/Prod.prodEqs); correspondences are ℚ-linear combinations of algebraic cycles on X × X.
  The Lefschetz operator L is the wedge with a Poincaré-dual form η_H of an algebraic hyperplane section H (a
  rational class, unlike i∂∂̄log|z|² = 2π ω_FS).
    wpow ω k                ω ∧ … ∧ ω (k times; wpow ω 0 = 1)
    HypSec N eqs n H        H = X ∩ {ℓ = 0} for a nonzero linear form ℓ, of pure dimension n − 1
    NNRe s v                s · Re v ≥ 0 (s = ±1)
    StdB                    B(X): for i ≤ n some correspondence Z of dimension 2n − i inverts L^(n−i):
                            ∫_Z p₁*(α ∧ η_H^(n−i)) ∧ p₂*β = ∫_X α ∧ β for closed α, β of degrees i, 2n − i
    StdC                    C(X): the Künneth projectors are algebraic: for i ≤ 2n some n-dimensional Z_i with
                            ∫_{Z_i} p₁*α ∧ p₂*β = ∫_X α ∧ β if deg α = i, and 0 otherwise
    StdD                    D(X): numerically trivial ⇒ homologically trivial
    Prim                    a cycle of codimension k is primitive: ∫_Z η_H^(n−2k+1) ∧ β = 0 for closed β
    StdI                    I(X): (−1)^k ∫_Z η_Z ∧ η_H^(n−2k) ≥ 0 for primitive Z of codimension k ≤ n/2, with
                            equality only for homologically trivial Z (stated without a case split on Z)
    StdConj                 every smooth projective X is not without a triangulation (¬¬∃), and B, C, D, I hold
                            for every triangulation X0 of X
  The hyperplane section, the Poincaré-dual forms and all integrals are asserted to exist inside
  the statement. Checklist: SC_MAP.md. Definitions only. Lean 4 core plus stmt/scf/Cyc.
-/
import W1.stmt.scf.Cyc

namespace Open.SCF
open LibRat Open.RQ Open.HodgeF

/-- the k-th wedge power. -/
def wpow (ω : Form) : Nat → Form
  | 0 => oneForm
  | k + 1 => wedge ω (wpow ω k)

/-- the Segre ambient dimension (N + 1)² − 1 of X × X. -/
def segN (N : Nat) : Nat := (N + 1) * (N + 1) - 1

/-- H = X ∩ {ℓ = 0} for a nonzero linear form ℓ, triangulated, of pure dimension n − 1, with coefficient 1. -/
def HypSec (N : Nat) (eqs : List CPoly) (n : Nat) (H : QCyc) : Prop :=
  ∃ ℓ : CPoly, ∃ Z : ZData, H = [(Z, oneQ)] ∧ HomogC ℓ 1 ∧ (∀ c, c ∈ ℓ → CauchyC c.1) ∧
    (∃ c, c ∈ ℓ ∧ NeZeroC c.1) ∧ ℓ ∈ Z.eqsZ ∧ (∀ f, f ∈ Z.eqsZ → f ∈ eqs ∨ f = ℓ) ∧ AlgCycle N eqs (n - 1) Z

/-- s · Re v ≥ 0 for s = +1 (pos = true) or −1. -/
def NNRe (pos : Bool) (v : CR) : Prop :=
  ∀ e, PosQ e → ∃ K, ∀ m, K ≤ m → leQ (negQ e) (if pos then (v m).1 else negQ (v m).1)

/-- the pairing ∫_Z p₁*α ∧ p₂*β over a correspondence Z equals the given value (both integrals exist). -/
def CorrPair (N : Nat) (Z : QCyc) (α β : Form) (X0 : ZData) (γ : Form) (zero : Bool) : Prop :=
  (∃ v, QCycInt Z (wedge (p1Pull N α) (p2Pull N β)) v) ∧ (∃ w, AlgInt X0 γ w) ∧
    ∀ v w, QCycInt Z (wedge (p1Pull N α) (p2Pull N β)) v → AlgInt X0 γ w → EqC v (if zero then zeroC else w)

/-- **B(X)**: L^(n−i) has an algebraic inverse. -/
def StdB (N n : Nat) (eqs : List CPoly) (X0 : ZData) : Prop :=
  ∃ H ηH, HypSec N eqs n H ∧ PDForm N eqs n X0 (n - 1) H ηH ∧
    ∀ i, i ≤ n → ∃ Z : QCyc, QAlgCycle (segN N) (prodEqs N eqs) (2 * n - i) Z ∧
      ∀ α β, TestForm N eqs i α → TestForm N eqs (2 * n - i) β →
        CorrPair N Z (wedge α (wpow ηH (n - i))) β X0 (wedge α β) false

/-- **C(X)**: the Künneth projectors are algebraic. -/
def StdC (N n : Nat) (eqs : List CPoly) (X0 : ZData) : Prop :=
  ∀ i, i ≤ 2 * n → ∃ Z : QCyc, QAlgCycle (segN N) (prodEqs N eqs) n Z ∧
    ∀ j, j ≤ 2 * n → ∀ α β, TestForm N eqs j α → TestForm N eqs (2 * n - j) β →
      CorrPair N Z α β X0 (wedge α β) (if j = i then false else true)

/-- **D(X)**: numerical equivalence implies homological equivalence. -/
def StdD (N n : Nat) (eqs : List CPoly) (X0 : ZData) : Prop :=
  ∀ m, m ≤ n → ∀ Zs : QCyc, QAlgCycle N eqs m Zs → NumZero N eqs n X0 m Zs → HomZero N eqs m Zs

/-- Zs (dimension n − k) is primitive: L^(n−2k+1)[Zs] = 0 (automatic for k = 0). -/
def Prim (N n : Nat) (eqs : List CPoly) (ηH : Form) : Nat → QCyc → Prop
  | 0, _ => True
  | k + 1, Zs => ∀ β, TestForm N eqs (2 * k) β →
      (∃ w, QCycInt Zs (wedge (wpow ηH (n - 2 * k - 1)) β) w) ∧
      ∀ w, QCycInt Zs (wedge (wpow ηH (n - 2 * k - 1)) β) w → EqC w zeroC

/-- **I(X)**: the Hodge index form is definite on primitive algebraic classes. -/
def StdI (N n : Nat) (eqs : List CPoly) (X0 : ZData) : Prop :=
  ∃ H ηH, HypSec N eqs n H ∧ PDForm N eqs n X0 (n - 1) H ηH ∧
    ∀ k, 2 * k ≤ n → ∀ Zs : QCyc, QAlgCycle N eqs (n - k) Zs → Prim N n eqs ηH k Zs →
      ∃ ηZ, PDForm N eqs n X0 (n - k) Zs ηZ ∧
        (∃ v, QCycInt Zs (wedge ηZ (wpow ηH (n - 2 * k))) v) ∧
        ∀ v, QCycInt Zs (wedge ηZ (wpow ηH (n - 2 * k))) v →
          NNRe (k % 2 == 0) v ∧ (EqC v zeroC → HomZero N eqs (n - k) Zs)

/-- **the standard conjectures** over ℂ (Betti cohomology): no smooth projective X is without a triangulation, and
    for every triangulation X0 of X the conjectures B, C, D, I hold. The existence of X0 is in double-negation form:
    "∃ X0" would decide whether X(ℂ) is empty (a triangulation has no simplex exactly when X(ℂ) is empty; window 2,
    hodge/TriangNil.nil_empty and Open/HodgeF.HodgeConjR2), i.e. it implies the weak limited principle of
    omniscience and has no proof without axioms. -/
def StdConj : Prop :=
  ∀ N n : Nat, ∀ eqs : List CPoly, SmoothProj N n eqs →
    ¬ ¬ (∃ X0 : ZData, FundX N eqs n X0) ∧
    ∀ X0 : ZData, FundX N eqs n X0 → StdB N n eqs X0 ∧ StdC N n eqs X0 ∧ StdD N n eqs X0 ∧ StdI N n eqs X0

end Open.SCF

#print axioms Open.SCF.wpow
#print axioms Open.SCF.HypSec
#print axioms Open.SCF.NNRe
#print axioms Open.SCF.CorrPair
#print axioms Open.SCF.StdB
#print axioms Open.SCF.StdC
#print axioms Open.SCF.StdD
#print axioms Open.SCF.Prim
#print axioms Open.SCF.StdI
#print axioms Open.SCF.StdConj
