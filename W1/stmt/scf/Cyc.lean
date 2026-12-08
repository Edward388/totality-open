/-
  stmt/scf/Cyc.lean — layer SC2 of the standard conjectures statement (SC_MAP ST-3): rational algebraic cycles,
  their integrals, Poincaré-dual forms and intersection numbers, on top of stmt/scf/Prod and window 2's
  stmt/hodgef. Classes are compared through integrals of closed basic forms (the existence form of HodgeConjR).
    DegK ω k                every term of ω has total degree k
    TestForm N eqs k ω      ω is a closed basic k-form on X (the forms against which classes are tested)
    QCyc, QAlgCycle         a ℚ-linear combination Σ q_i Z_i of algebraic cycles of pure dimension m on X
    QCycInt Zs ω v          v = Σ q_i ∫_{[Z_i]} ω (every integral exists)
    FundX N eqs n X0        X0 is X itself, triangulated, as an algebraic cycle of dimension n (∫_X = AlgInt X0)
    PDForm … Zs η           η is a closed basic form of degree 2(n − m) Poincaré dual to Zs: for every closed basic
                            2m-form ω both ∫_X η ∧ ω and ∫_Zs ω exist, and any values of them are equal
    InterNum … Zs Ws c      Zs · Ws = c: some Poincaré-dual form η of Zs has ∫_Ws η = c (independence of η is
                            a theorem on the proof side, not part of the definition)
    NumZero … Zs            Zs is numerically trivial: it has a Poincaré-dual form η and ∫_W η = 0 for every
                            algebraic cycle W of complementary dimension
    HomZero … Zs            Zs is homologically trivial: ∫_Zs ω = 0 for every closed basic 2m-form ω
  The existence of η and of the integrals is asserted inside the definitions (never assumed through a universal
  quantifier over an empty set): see the checklist in SC_MAP.md.
  Definitions only. Lean 4 core plus stmt/scf/Prod.
-/
import W1.stmt.scf.Prod

namespace Open.SCF
open LibRat Open.RQ Open.HodgeF

/-- every term of ω has total degree k. -/
def DegK (ω : Form) (k : Nat) : Prop := ∀ τ, τ ∈ ω → τ.I.length + τ.J.length = k

/-- ω is a closed basic k-form on X. -/
def TestForm (N : Nat) (eqs : List CPoly) (k : Nat) (ω : Form) : Prop :=
  BasicForm N ω ∧ DegK ω k ∧ ClosedOn N eqs k ω

/-- a ℚ-linear combination of triangulated algebraic subvarieties. -/
abbrev QCyc := List (ZData × Q)

/-- every component is an algebraic cycle of pure dimension m on X. -/
def QAlgCycle (N : Nat) (eqs : List CPoly) (m : Nat) (Zs : QCyc) : Prop :=
  ∀ e, e ∈ Zs → AlgCycle N eqs m e.1

/-- v = Σ q_i ∫_{[Z_i]} ω. -/
def QCycInt (Zs : QCyc) (ω : Form) (v : CR) : Prop :=
  ∃ vs : List CR, vs.length = Zs.length ∧
    (∀ p, p ∈ Zs.zip vs → AlgInt p.1.1 ω p.2) ∧
    EqC v (fun n => (Zs.zip vs).foldl (fun s p => gadd s (gmul (p.1.2, zeroQ) (p.2 n))) gzero)

/-- X0 is X itself (same equations), triangulated, as an algebraic cycle of dimension n. -/
def FundX (N : Nat) (eqs : List CPoly) (n : Nat) (X0 : ZData) : Prop :=
  AlgCycle N eqs n X0 ∧ ∀ f, f ∈ X0.eqsZ → f ∈ eqs

/-- η is a closed basic 2(n − m)-form Poincaré dual to the m-dimensional cycle Zs. -/
def PDForm (N : Nat) (eqs : List CPoly) (n : Nat) (X0 : ZData) (m : Nat) (Zs : QCyc) (η : Form) : Prop :=
  TestForm N eqs (2 * (n - m)) η ∧
  ∀ ω : Form, TestForm N eqs (2 * m) ω →
    (∃ v, AlgInt X0 (wedge η ω) v) ∧ (∃ w, QCycInt Zs ω w) ∧
    ∀ v w, AlgInt X0 (wedge η ω) v → QCycInt Zs ω w → EqC v w

/-- Zs · Ws = c (Zs of dimension m, Ws of dimension n − m). -/
def InterNum (N : Nat) (eqs : List CPoly) (n : Nat) (X0 : ZData) (m : Nat) (Zs Ws : QCyc) (c : CR) : Prop :=
  ∃ η, PDForm N eqs n X0 m Zs η ∧ QCycInt Ws η c

/-- Zs is numerically trivial. -/
def NumZero (N : Nat) (eqs : List CPoly) (n : Nat) (X0 : ZData) (m : Nat) (Zs : QCyc) : Prop :=
  ∃ η, PDForm N eqs n X0 m Zs η ∧
    ∀ Ws : QCyc, QAlgCycle N eqs (n - m) Ws →
      (∃ c, QCycInt Ws η c) ∧ ∀ c, QCycInt Ws η c → EqC c zeroC

/-- Zs is homologically trivial. -/
def HomZero (N : Nat) (eqs : List CPoly) (m : Nat) (Zs : QCyc) : Prop :=
  ∀ ω : Form, TestForm N eqs (2 * m) ω → (∃ w, QCycInt Zs ω w) ∧ ∀ w, QCycInt Zs ω w → EqC w zeroC

end Open.SCF

#print axioms Open.SCF.DegK
#print axioms Open.SCF.TestForm
#print axioms Open.SCF.QAlgCycle
#print axioms Open.SCF.QCycInt
#print axioms Open.SCF.FundX
#print axioms Open.SCF.PDForm
#print axioms Open.SCF.InterNum
#print axioms Open.SCF.NumZero
#print axioms Open.SCF.HomZero
