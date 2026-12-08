/-
  stmt/scf/Prod.lean — layer SC1 of the standard conjectures statement (SC_MAP ST-1, ST-2): the product X × X and the
  forms on it, on top of window 2's stmt/hodgef (lib_shared copy).
    segIdx N a b        the Segre coordinate w_ab = z_a z'_b of ℙᴺ × ℙᴺ ⊂ ℙ^((N+1)²−1)
    segreEqs N          the 2×2 minors w_ab w_cd − w_ad w_cb (a < c, b < d): the Segre variety
    colPoly, rowPoly    f(w_0b, …, w_Nb) and f(w_a0, …, w_aN): an equation of X on a column or a row
    prodEqs N eqs       equations of X × X ⊂ ℙ^((N+1)²−1): Segre minors and the equations of X on every column and row
    colG, rowG          the column b and the row a of a point w (the two projections on the cone)
    p1Pull, p2Pull      pullbacks of a form along the two projections: Σ_b (|w_·b|²/|w|²) α(w_·b) with dz_a ↦ dw_ab
                        (each column gives p₁*α where it is nonzero, as α is basic: homogeneous and horizontal; the
                        weights are a partition of unity on the Segre cone)
    wedge               ω ∧ η, term by term with the sign (−1)^(|J| |I'|) of dz_I dz̄_J dz_I' dz̄_J' = ± dz_(I I') dz̄_(J J')
    etaForm N           i ∂∂̄ log|z|² = i Σ h_jk dz_j ∧ dz̄_k (h = stmt/hodgef/Alg.hFS); equals 2π ω_FS, so it represents
                        2π times the hyperplane class
    etaPow N k          its k-th wedge power
  Definitions only. Lean 4 core plus stmt/hodgef/Alg.
-/
import W1.stmt.hodgef.Alg

namespace Open.SCF
open LibRat Open.RQ Open.HodgeF

/-- the Segre coordinate index of (a, b). -/
def segIdx (N a b : Nat) : Nat := a * (N + 1) + b

/-- the exponents of a monomial in the column b. -/
def colExp (N b : Nat) (e : List Nat) : List Nat :=
  (List.range ((N + 1) * (N + 1))).map (fun k => if k % (N + 1) = b then nthD e (k / (N + 1)) 0 else 0)

/-- the exponents of a monomial in the row a. -/
def rowExp (N a : Nat) (e : List Nat) : List Nat :=
  (List.range ((N + 1) * (N + 1))).map (fun k => if k / (N + 1) = a then nthD e (k % (N + 1)) 0 else 0)

def colPoly (N b : Nat) (f : CPoly) : CPoly := f.map (fun m => (m.1, colExp N b m.2))

def rowPoly (N a : Nat) (f : CPoly) : CPoly := f.map (fun m => (m.1, rowExp N a m.2))

/-- the exponent list of w_i w_j. -/
def expTwo (M i j : Nat) : List Nat :=
  (List.range M).map (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0))

/-- w_ab w_cd − w_ad w_cb. -/
def minor2 (N a c b d : Nat) : CPoly :=
  [(fun _ => gone, expTwo ((N + 1) * (N + 1)) (segIdx N a b) (segIdx N c d)),
   (fun _ => gneg gone, expTwo ((N + 1) * (N + 1)) (segIdx N a d) (segIdx N c b))]

/-- the Segre equations. -/
def segreEqs (N : Nat) : List CPoly :=
  (List.range (N + 1)).foldr (fun a acc => (List.range (N + 1)).foldr (fun c acc2 =>
    (List.range (N + 1)).foldr (fun b acc3 => (List.range (N + 1)).foldr (fun d acc4 =>
      (if a < c ∧ b < d then [minor2 N a c b d] else []) ++ acc4) acc3) acc2) acc) []

/-- the ambient dimension of ℙᴺ × ℙᴺ ⊂ ℙ^((N+1)²−1). -/
def prodN (N : Nat) : Nat := (N + 1) * (N + 1) - 1

/-- equations of X × X. -/
def prodEqs (N : Nat) (eqs : List CPoly) : List CPoly :=
  segreEqs N ++ (List.range (N + 1)).foldr (fun b acc => eqs.map (colPoly N b) ++ eqs.map (rowPoly N b) ++ acc) []

/-- the column b of w. -/
def colG (N b : Nat) (w : List GQ) : List GQ := (List.range (N + 1)).map (fun a => nthD w (segIdx N a b) gzero)

/-- the row a of w. -/
def rowG (N a : Nat) (w : List GQ) : List GQ := (List.range (N + 1)).map (fun b => nthD w (segIdx N a b) gzero)

/-- |z|². -/
def nrm2 (z : List GQ) : Q := sumQL (z.map gnorm2)

/-- the weight part/total as a Gaussian rational. -/
def wt (part total : Q) : GQ := (mulQ part (invQ total), zeroQ)

/-- p₁*α on the cone of X × X. -/
def p1Pull (N : Nat) (α : Form) : Form :=
  (List.range (N + 1)).foldr (fun b acc => α.map (fun τ =>
    ({ coef := fun w => gmul (wt (nrm2 (colG N b w)) (nrm2 w)) (τ.coef (colG N b w)),
       I := τ.I.map (fun a => segIdx N a b), J := τ.J.map (fun a => segIdx N a b) } : FTerm)) ++ acc) []

/-- p₂*β on the cone of X × X. -/
def p2Pull (N : Nat) (β : Form) : Form :=
  (List.range (N + 1)).foldr (fun a acc => β.map (fun τ =>
    ({ coef := fun w => gmul (wt (nrm2 (rowG N a w)) (nrm2 w)) (τ.coef (rowG N a w)),
       I := τ.I.map (fun b => segIdx N a b), J := τ.J.map (fun b => segIdx N a b) } : FTerm)) ++ acc) []

/-- ω ∧ η. -/
def wedge (ω η : Form) : Form :=
  ω.foldr (fun τ acc => η.map (fun σ =>
    ({ coef := fun z => let c := gmul (τ.coef z) (σ.coef z)
                        if (τ.J.length * σ.I.length) % 2 = 0 then c else gneg c,
       I := τ.I ++ σ.I, J := τ.J ++ σ.J } : FTerm)) ++ acc) []

/-- i ∂∂̄ log|z|² on ℂᴺ⁺¹. -/
def etaForm (N : Nat) : Form :=
  (List.range (N + 1)).foldr (fun j acc => (List.range (N + 1)).map (fun k =>
    ({ coef := fun z => gmul (zeroQ, oneQ) (hFS z j k), I := [j], J := [k] } : FTerm)) ++ acc) []

/-- the constant function 1 as a 0-form. -/
def oneForm : Form := [{ coef := fun _ => gone, I := [], J := [] }]

/-- η^k. -/
def etaPow (N : Nat) : Nat → Form
  | 0 => oneForm
  | k + 1 => wedge (etaPow N k) (etaForm N)

end Open.SCF

#print axioms Open.SCF.segreEqs
#print axioms Open.SCF.prodEqs
#print axioms Open.SCF.p1Pull
#print axioms Open.SCF.p2Pull
#print axioms Open.SCF.wedge
#print axioms Open.SCF.etaPow
