/-
  stmt/clay/YMClay — T45C, fixed statement (open, not proved): the Clay form of Yang--Mills, for every compact simple
  gauge group G.  Non-vacuity: SU(2) is a gauge group in this form (stmt/clay/SU2Rot.su2_witness) and its S3 moment
  functional is a Haar integral (stmt/clay/HaarOKSU2.haar_ok); T45 (ym/YMOpen) is the SU(2) action-density case.

  For every compact simple gauge group G (stmt/clay/GaugeGrp, IsGaugeGrp: one form for all families, connected,
  with the Lie algebra simple) there is a Haar integral h of G (HaarOK), couplings beta_k → ∞, volumes m_k ≥ k,
  renormalisation constants for every local gauge-invariant observable shape, and Schwinger functions S of the
  labelled fields (shape, point) such that
    (C)   the lattice correlations of the renormalised local observables converge to S;
    (OS0) temperedness and continuity as in T45, for every list of labels;
    (OS1) Euclidean covariance: translations act trivially on labels; every rational orthogonal R acts on the
          labels by a linear representation rho (supplied with S, rho(1) = id, rho(R R') = rho(R) rho(R'));
    (OS2) reflection positivity for every family of positive-time labelled configurations;
    (OS3) permutation symmetry;
    (NT)  non-triviality as in T45 (for the action density label);
    (ND)  every local shape that fluctuates on some lattice of the sequence has a non-zero renormalised field;
    (MG)  mass gap on the whole reflection-positive space orthogonal to the vacuum: for every finite family psi,
          <psi, e^{-tH} psi> - |<Omega, psi>|^2 ≤ r^t (<psi, psi> - |<Omega, psi>|^2), with one r < 1 for all psi.
  Area: Yang–Mills
  Lean 4 core only, definitions only, no axioms.
-/
import W3.stmt.clay.WilsonG

namespace Open.YangMillsC

open LibRat Open.YangMills

/-- a labelled point: a local observable shape and a point of R^4 (rational) -/
abbrev LPt := LocObs × Pt

/-- the plaquette action density shape (the T45 field), summed over the six planes at the origin -/
def actShape : LocObs :=
  ⟨(qN 6, []) :: planes.map (fun pl => (negQ (qdiv oneQ (qN 2)),
      [⟨fun _ => 0, [⟨pl.1, true⟩, ⟨pl.2, true⟩, ⟨pl.1, false⟩, ⟨pl.2, false⟩], false⟩]))⟩

def DistinctL (xs : List LPt) : Prop := Distinct (xs.map (·.2))

/-- the renormalised field of shape O at z: zr * (O(z) - cr) -/
def fieldG (G : GG) (H : Nat) (O : LocObs) (zr cr : Q) (z : Site) : MP :=
  mpScale zr [] (mpSub (obsAt G H O z) (mpC cr))

def corrG (G : GG) (H : Nat) (zr cr : LocObs → Q) : List (LocObs × Site) → MP
  | [] => mpC oneQ
  | (O, z) :: r => mpMul (fieldG G H O (zr O) (cr O) z) (corrG G H zr cr r)

def ApproxLL (k H : Nat) : List LPt → List (LocObs × Site) → Prop
  | [], [] => True
  | x :: xs, z :: zs => x.1 = z.1 ∧ ApproxPt k H x.2 z.2 ∧ ApproxLL k H xs zs
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- (C) convergence of the renormalised local observables -/
def ConvergesG (G : GG) (h : MP → Q) (β : Nat → Q) (m : Nat → Nat) (zr cr : Nat → LocObs → Q)
    (S : List LPt → RS) : Prop :=
  ∀ xs, DistinctL xs → (∀ x, x ∈ xs → x.1.ok) → RCauchy (S xs) ∧
    ∀ e, qpos e → ∃ K, ∀ k, K ≤ k → ∀ zs, ApproxLL k (Hk m k) xs zs →
      ∃ N0, ∀ N, N0 ≤ N → qclose e (latSeqG G h (Hk m k) (β k) (corrG G (Hk m k) (zr k) (cr k) zs) N) (S xs N)

/-- (OS0) for every fixed list of labels, the T45 bounds -/
def OS0G (S : List LPt → RS) : Prop :=
  ∀ ls : List LocObs, OS0 (fun xs => S (ls.zip xs))

/-- a linear action of the rational orthogonal group on labels: R maps a label to a combination of labels -/
abbrev RotAct := (Dir → Dir → Q) → LocObs → List (Q × LocObs)

/-- S evaluated multilinearly on a list of label combinations at given points (no overlapping patterns: the
    one-point case is the general case with Slin _ [] = S []) -/
def Slin (S : List LPt → RS) : List (List (Q × LocObs) × Pt) → RS
  | [] => S []
  | (c, x) :: r => fun n => c.foldr (fun u acc =>
      addQ (mulQ u.1 (Slin (fun ys => S ((u.2, x) :: ys)) r n)) acc) zeroQ

/-- rho is a representation on the label combinations seen by S (identity, products), and fixes the scalar action
    density (so rho cannot be chosen to make OS1 easy: on actShape, OS1G is the T45 invariance) -/
def RepOK (ρ : RotAct) (S : List LPt → RS) : Prop :=
  (∀ O x, REq (Slin S [(ρ (fun i j => if i.beq j then oneQ else zeroQ) O, x)]) (S [(O, x)])) ∧
  (∀ R R' O x, Orth R → Orth R' →
    REq (Slin S [(ρ (fun i j => dsum (fun c => mulQ (R i c) (R' c j))) O, x)])
        (Slin S [((ρ R' O).flatMap (fun u => (ρ R u.2).map (fun w => (mulQ u.1 w.1, w.2))), x)])) ∧
  (∀ R, Orth R → ρ R actShape = [(oneQ, actShape)])

/-! ## Lattice symmetries: on signed permutations of the axes, rho is the geometric rotation of loop shapes -/

/-- a signed permutation of the axes: e_d ↦ ± e_(π d) -/
structure HypC where
  π : Dir → Dir
  neg : Dir → Bool
  bij : ∀ a b, π a = π b → a = b

/-- its matrix: R (π d) d = ±1 -/
def HypC.mat (g : HypC) : Dir → Dir → Q :=
  fun i j => cond (Dir.beq i (g.π j)) (cond (g.neg j) (negQ oneQ) oneQ) zeroQ

/-- the image of a step -/
def HypC.step (g : HypC) (s : Step) : Step := ⟨g.π s.dir, cond (g.neg s.dir) (!s.fwd) s.fwd⟩

/-- the image of an offset vector -/
def HypC.off (g : HypC) (o : Dir → Int) : Dir → Int :=
  fun i => [Dir.d0, .d1, .d2, .d3].foldr (fun j acc =>
    cond (Dir.beq i (g.π j)) (cond (g.neg j) (-(o j)) (o j)) 0 + acc) 0

/-- the rotated loop shape -/
def HypC.shape (g : HypC) (O : LocObs) : LocObs :=
  ⟨O.terms.map (fun t => (t.1, t.2.map (fun L => ⟨g.off L.off, L.path.map g.step, L.im⟩)))⟩

/-- rho agrees with the geometric rotation on the hypercubic group (as label combinations seen by S) -/
def HypOK (ρ : RotAct) (S : List LPt → RS) : Prop :=
  ∀ (g : HypC) O x, REq (Slin S [(ρ g.mat O, x)]) (S [(g.shape O, x)])

/-- (OS1) Euclidean covariance -/
def OS1G (ρ : RotAct) (S : List LPt → RS) : Prop := RepOK ρ S ∧ HypOK ρ S ∧
  (∀ b xs, DistinctL xs → REq (S (xs.map (fun x => (x.1, euc (fun i j => if i.beq j then oneQ else zeroQ) b x.2)))) (S xs)) ∧
  (∀ R b xs, Orth R → DistinctL xs →
    REq (Slin S (xs.map (fun x => (ρ R x.1, euc R b x.2)))) (S xs))

def thetaL (x : LPt) : LPt := (x.1, theta x.2)

def rpSumG (S : List LPt → RS) (fam : List (Q × List LPt)) : RS := fun n =>
  fam.foldr (fun u acc => fam.foldr (fun v acc' =>
    addQ (mulQ (mulQ u.1 v.1) (S ((u.2.map thetaL) ++ v.2) n)) acc') acc) zeroQ

def PosFam (fam : List (Q × List LPt)) : Prop :=
  AllL (fun u => DistinctL u.2 ∧ AllL (fun x => x.1.ok ∧ qpos x.2.c0) u.2) fam

/-- (OS2) reflection positivity -/
def OS2G (S : List LPt → RS) : Prop := ∀ fam, PosFam fam → RNonneg (rpSumG S fam)

/-- (OS3) permutation symmetry -/
def OS3G (S : List LPt → RS) : Prop :=
  ∀ as bs x y, DistinctL (as ++ x :: y :: bs) → REq (S (as ++ x :: y :: bs)) (S (as ++ y :: x :: bs))

/-- (NT) non-triviality of the action density field (as in T45) -/
def NontrivialG (S : List LPt → RS) : Prop := Nontrivial (fun xs => S (xs.map (fun x => (actShape, x))))

def tshL (t : Nat) (x : LPt) : LPt := (x.1, tsh t x.2)

/-- <Omega, psi> = sum_i c_i S(xs_i) -/
def vacOv (S : List LPt → RS) (fam : List (Q × List LPt)) : RS := fun n =>
  fam.foldr (fun u acc => addQ (mulQ u.1 (S u.2 n)) acc) zeroQ

/-- <psi, e^{-tH} psi> = sum_{i,j} c_i c_j S(theta xs_i ++ (xs_j shifted by t)) -/
def rpSumT (S : List LPt → RS) (t : Nat) (fam : List (Q × List LPt)) : RS :=
  fun n =>
  fam.foldr (fun u acc => fam.foldr (fun v acc' =>
    addQ (mulQ (mulQ u.1 v.1) (S ((u.2.map thetaL) ++ v.2.map (tshL t)) n)) acc') acc) zeroQ

/-- (MG) mass gap on the orthogonal complement of the vacuum, uniform over all states -/
def MassGapG (S : List LPt → RS) : Prop :=
  ∃ r, qpos r ∧ qpos (qsub oneQ r) ∧ ∀ fam, PosFam fam → ∀ t : Nat,
    RNonneg (rSub (rScale (qpow r t) (rSub (rpSumG S fam) (rMul (vacOv S fam) (vacOv S fam))))
                  (rSub (rpSumT S t fam) (rMul (vacOv S fam) (vacOv S fam))))

/-- the lattice truncated two-point function of the bare shape O at the sites z, w -/
def lat2G (G : GG) (h : MP → Q) (H : Nat) (β : Q) (O : LocObs) (z w : Site) : RS :=
  rSub (latSeqG G h H β (mpMul (obsAt G H O z) (obsAt G H O w)))
    (rMul (latSeqG G h H β (obsAt G H O z)) (latSeqG G h H β (obsAt G H O w)))

/-- (ND) non-degeneracy of the renormalisation: every local shape that fluctuates on some lattice of the sequence
    gives a non-zero renormalised field (so zr cannot switch off the shapes other than the action density) -/
def NondegG (G : GG) (h : MP → Q) (β : Nat → Q) (m : Nat → Nat) (S : List LPt → RS) : Prop :=
  ∀ O : LocObs, O.ok → (∃ k z w, RApart (lat2G G h (Hk m k) (β k) O z w)) →
    ∃ x y, Distinct [x, y] ∧ RApart (trunc2 (fun xs => S (xs.map (fun p => (O, p)))) x y)

/-- **T45C (open).** Yang--Mills for every compact simple gauge group G (Clay form): there are a Haar integral of G,
  couplings beta_k → ∞, volumes m_k ≥ k, renormalisation constants for every local gauge-invariant observable shape and
  Schwinger functions S of the labelled fields such that the lattice Wilson correlations converge to S, S satisfies
  OS0--OS3 (with a linear action of the rotations on the labels, geometric on the hypercubic group), is non-trivial,
  non-degenerate on every fluctuating shape, and has a mass gap on the whole vacuum-orthogonal space. -/
def T45C : Prop :=
  ∀ G : GG, IsGaugeGrp G → ∃ h : MP → Q, HaarOK G h ∧
    ∃ (β : Nat → Q) (m : Nat → Nat) (zr cr : Nat → LocObs → Q) (S : List LPt → RS) (ρ : RotAct),
      (∀ k, k ≤ m k) ∧ (∀ B, ∃ K, ∀ k, K ≤ k → qle B (β k)) ∧
      ConvergesG G h β m zr cr S ∧ OS0G S ∧ OS1G ρ S ∧ OS2G S ∧ OS3G S ∧ NontrivialG S ∧ NondegG G h β m S ∧
      MassGapG S

end Open.YangMillsC

#print axioms Open.YangMillsC.T45C
