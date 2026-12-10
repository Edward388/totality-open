/-
  ym/YMOpen — T45, fixed statement (open, not proved): four-dimensional SU(2) Yang--Mills theory exists as the
  continuum limit of the lattice Wilson theory, satisfies the Osterwalder--Schrader axioms, is non-trivial, and has a
  mass gap Delta > 0.

  Everything is a concrete definition on the rationals of the chain (lib/RatField, lib/CauchySeq); the gauge group
  (SU(2)) and the dimension (4) are fixed, not parameters. No real analysis is cited:
    * SU(2) = unit quaternions; a link variable is (x0, x1, x2, x3) with x0^2 + x1^2 + x2^2 + x3^2 = 1.
      The Haar integral of a monomial in the link coordinates is the exact uniform moment on S^3:
        E[x0^(2k0) x1^(2k1) x2^(2k2) x3^(2k3)] = prod (2k_c - 1)!! / (4 * 6 * ... * (2K + 2)),  K = sum k_c,
      and 0 when some exponent is odd (momS3). Different links are independent.
    * Lattice: the periodic box {-H, ..., H - 1}^4 (H = 2^(m + k)), lattice spacing 2^(-k) (physical side 2^(m+1)).
      Plaquette variable Re tr(U_p)/2 = real part of the quaternion product U_{z,mu} U_{z+mu,nu} U_{z+nu,mu}^* U_{z,nu}^*.
      Wilson weight exp(beta * sum_p Re tr(U_p)/2), expanded in its Taylor series: the finite-volume expectation of a
      polynomial F is the limit over N of Z_N(F)/Z_N(1), Z_N(F) = sum_{j <= N} beta^j/j! * E_Haar[F * W^j] (latSeq).
    * Field: the renormalised action density phi_k(z) = zr_k * (sum_{mu<nu} (1 - Re tr U_{z,mu nu}/2) - cr_k), with
      renormalisation constants zr_k, cr_k chosen freely (the statement is existential in them).
    * Real numbers are rational Cauchy sequences (LibCauchy.Cauchy); the continuum Schwinger functions are
      S : List Pt -> (Nat -> Q), Pt = rational points of R^4.
  T45 says: there are couplings beta_k -> infinity, volumes m_k >= k, renormalisation constants and Schwinger functions S
  such that
    (C)   lattice correlations of phi_k at lattice points approximating distinct rational points converge to S;
    (OS0) temperedness with the linear growth condition, and local uniform continuity on separated configurations;
    (OS1) Euclidean invariance under every rational orthogonal matrix (dense in O(4)) and rational translation;
    (OS2) reflection positivity for the time reflection;
    (OS3) permutation symmetry;
    (NT)  non-triviality: a non-zero truncated two-point function and a non-zero fourth cumulant (not Gaussian);
    (MG)  mass gap: exponential clustering in time at a uniform rate r < 1 (Delta = -log r > 0).
  Lean 4 core only, definitions only, no axioms.
-/
import W3.lib.CauchySeq

namespace Open.YangMills

open LibRat

/-! ## Rationals and real numbers (rational Cauchy sequences) -/

def qN (n : Nat) : Q := normQ (Int.ofNat n) 1 (Nat.succ_pos 0)
def qI (z : Int) : Q := normQ z 1 (Nat.succ_pos 0)
def qsub (a b : Q) : Q := addQ a (negQ b)
def qdiv (a b : Q) : Q := mulQ a (invQ b)

def qpow (a : Q) : Nat → Q
  | 0 => oneQ
  | n + 1 => mulQ (qpow a n) a

/-- a ≤ b. -/
def qle (a b : Q) : Prop := LibGron.le ratR ratPos a b
/-- 0 < a. -/
def qpos (a : Q) : Prop := LibCauchy.PosE ratR ratPos a
/-- |a - b| ≤ e. -/
def qclose (e a b : Q) : Prop := LibCauchy.Close ratR ratPos e a b

def factN : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factN n

def sumTo (f : Nat → Q) : Nat → Q
  | 0 => zeroQ
  | n + 1 => addQ (sumTo f n) (f n)

/-- A real number given by a rational sequence (meaningful when the sequence is Cauchy). -/
abbrev RS := Nat → Q

def rSub (s t : RS) : RS := fun n => qsub (s n) (t n)
def rMul (s t : RS) : RS := fun n => mulQ (s n) (t n)
def rAdd (s t : RS) : RS := fun n => addQ (s n) (t n)
def rScale (c : Q) (s : RS) : RS := fun n => mulQ c (s n)

def RCauchy (s : RS) : Prop := LibCauchy.Cauchy ratR ratPos s
/-- Equal limits. -/
def REq (s t : RS) : Prop := LibCauchy.Eqv ratR ratPos s t
/-- The limit is ≥ 0. -/
def RNonneg (s : RS) : Prop := ∀ e, qpos e → ∃ N, ∀ n, N ≤ n → qle (negQ e) (s n)
/-- The limit has absolute value ≤ b. -/
def RAbsLe (s : RS) (b : Q) : Prop := ∀ e, qpos e → ∃ N, ∀ n, N ≤ n → qclose (addQ b e) (s n) zeroQ
/-- The limit is not 0 (apart from 0). -/
def RApart (s : RS) : Prop :=
  ∃ e, qpos e ∧ ∃ N, ∀ n, N ≤ n → (qle e (s n) ∨ qle e (negQ (s n)))

/-! ## Directions, points, sites -/

inductive Dir where
  | d0 | d1 | d2 | d3

def Dir.idx : Dir → Nat
  | .d0 => 0
  | .d1 => 1
  | .d2 => 2
  | .d3 => 3

def Dir.beq (a b : Dir) : Bool := Nat.beq a.idx b.idx

def dirs : List Dir := [.d0, .d1, .d2, .d3]

/-- The six coordinate planes mu < nu. -/
def planes : List (Dir × Dir) :=
  [(.d0, .d1), (.d0, .d2), (.d0, .d3), (.d1, .d2), (.d1, .d3), (.d2, .d3)]

def dsum (f : Dir → Q) : Q := addQ (addQ (f .d0) (f .d1)) (addQ (f .d2) (f .d3))

/-- A rational point of R^4; c0 is Euclidean time. -/
structure Pt where
  c0 : Q
  c1 : Q
  c2 : Q
  c3 : Q

def Pt.co (x : Pt) : Dir → Q
  | .d0 => x.c0
  | .d1 => x.c1
  | .d2 => x.c2
  | .d3 => x.c3

def Pt.ofFun (f : Dir → Q) : Pt := ⟨f .d0, f .d1, f .d2, f .d3⟩

/-- A lattice site. -/
structure Site where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int

def Site.co (z : Site) : Dir → Int
  | .d0 => z.c0
  | .d1 => z.c1
  | .d2 => z.c2
  | .d3 => z.c3

def Site.beq (a b : Site) : Bool :=
  decide (a.c0 = b.c0) && decide (a.c1 = b.c1) && decide (a.c2 = b.c2) && decide (a.c3 = b.c3)

/-- One step up in the periodic coordinate range {-H, ..., H - 1}. -/
def up (H : Nat) (a : Int) : Int := if a + 1 = Int.ofNat H then -Int.ofNat H else a + 1

def Site.sh (H : Nat) (z : Site) : Dir → Site
  | .d0 => ⟨up H z.c0, z.c1, z.c2, z.c3⟩
  | .d1 => ⟨z.c0, up H z.c1, z.c2, z.c3⟩
  | .d2 => ⟨z.c0, z.c1, up H z.c2, z.c3⟩
  | .d3 => ⟨z.c0, z.c1, z.c2, up H z.c3⟩

/-- The coordinates -H, ..., H - 1. -/
def coords (H : Nat) : List Int := (List.range (2 * H)).map (fun i => Int.ofNat i - Int.ofNat H)

/-- All sites of the periodic box {-H, ..., H - 1}^4. -/
def sites (H : Nat) : List Site :=
  (coords H).foldr (fun a acc => (coords H).foldr (fun b acc => (coords H).foldr (fun c acc =>
    (coords H).foldr (fun d acc => ⟨a, b, c, d⟩ :: acc) acc) acc) acc) []

/-! ## Polynomials in the link coordinates and the SU(2) Haar integral -/

/-- Coordinate `coord` of the unit quaternion on the link (site, dir). -/
structure Var where
  site : Site
  dir : Dir
  coord : Dir

/-- A polynomial: a list of (coefficient, monomial), a monomial being a list of variables. -/
abbrev Poly := List (Q × List Var)

def pConst (c : Q) : Poly := [(c, [])]
def pVar (v : Var) : Poly := [(oneQ, [v])]
def pAdd (p q : Poly) : Poly := p ++ q

def pScaleM (c : Q) (m : List Var) : Poly → Poly
  | [] => []
  | (d, n) :: r => (mulQ c d, m ++ n) :: pScaleM c m r

def pMul : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: r, q => pScaleM c m q ++ pMul r q

def pNeg (p : Poly) : Poly := pScaleM (negQ oneQ) [] p
def pSub (p q : Poly) : Poly := pAdd p (pNeg q)
def pSum (ps : List Poly) : Poly := ps.foldr pAdd []

def pPow (p : Poly) : Nat → Poly
  | 0 => pConst oneQ
  | n + 1 => pMul (pPow p n) p

/-- Number of occurrences of the variable (z, mu, c) in a monomial. -/
def cntV (z : Site) (μ c : Dir) : List Var → Nat
  | [] => 0
  | v :: r => (if z.beq v.site && μ.beq v.dir && c.beq v.coord then 1 else 0) + cntV z μ c r

def evenB : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => evenB n

def halfN : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halfN n + 1

/-- (2k - 1)!! -/
def oddF : Nat → Nat
  | 0 => 1
  | k + 1 => (2 * k + 1) * oddF k

/-- 4 * 6 * ... * (2K + 2) -/
def denF : Nat → Nat
  | 0 => 1
  | k + 1 => (2 * k + 4) * denF k

/-- The uniform (Haar) moment of x0^e0 x1^e1 x2^e2 x3^e3 on the unit sphere S^3 = SU(2). -/
def momS3 (e0 e1 e2 e3 : Nat) : Q :=
  if evenB e0 && evenB e1 && evenB e2 && evenB e3 then
    qdiv (qN (oddF (halfN e0) * oddF (halfN e1) * oddF (halfN e2) * oddF (halfN e3)))
      (qN (denF (halfN e0 + halfN e1 + halfN e2 + halfN e3)))
  else zeroQ

/-- Haar integral of a monomial over all links of the box (independent links). -/
def integMono (H : Nat) (m : List Var) : Q :=
  (sites H).foldr (fun z acc => dirs.foldr (fun μ acc =>
    mulQ (momS3 (cntV z μ .d0 m) (cntV z μ .d1 m) (cntV z μ .d2 m) (cntV z μ .d3 m)) acc) acc) oneQ

/-- Haar integral of a polynomial over SU(2)^(links of the box). -/
def integ (H : Nat) (p : Poly) : Q :=
  p.foldr (fun t acc => addQ (mulQ t.1 (integMono H t.2)) acc) zeroQ

/-! ## Quaternions with polynomial entries, plaquettes, the Wilson weight -/

structure QP where
  a : Poly
  b : Poly
  c : Poly
  d : Poly

/-- Hamilton product. -/
def qpMul (x y : QP) : QP :=
  ⟨pSub (pSub (pSub (pMul x.a y.a) (pMul x.b y.b)) (pMul x.c y.c)) (pMul x.d y.d),
   pSub (pAdd (pAdd (pMul x.a y.b) (pMul x.b y.a)) (pMul x.c y.d)) (pMul x.d y.c),
   pAdd (pAdd (pSub (pMul x.a y.c) (pMul x.b y.d)) (pMul x.c y.a)) (pMul x.d y.b),
   pAdd (pSub (pAdd (pMul x.a y.d) (pMul x.b y.c)) (pMul x.c y.b)) (pMul x.d y.a)⟩

/-- Conjugate (= inverse for a unit quaternion). -/
def qpConj (x : QP) : QP := ⟨x.a, pNeg x.b, pNeg x.c, pNeg x.d⟩

/-- The link variable U_{z,mu} in SU(2) as a unit quaternion of variables. -/
def link (z : Site) (μ : Dir) : QP :=
  ⟨pVar ⟨z, μ, .d0⟩, pVar ⟨z, μ, .d1⟩, pVar ⟨z, μ, .d2⟩, pVar ⟨z, μ, .d3⟩⟩

/-- Re tr(U_p)/2 for the plaquette at z in the plane (mu, nu) of the periodic box. -/
def plaqRe (H : Nat) (z : Site) (μ ν : Dir) : Poly :=
  (qpMul (qpMul (qpMul (link z μ) (link (z.sh H μ) ν)) (qpConj (link (z.sh H ν) μ))) (qpConj (link z ν))).a

/-- The exponent of the Wilson weight: sum over all plaquettes of Re tr(U_p)/2. -/
def wilsonSum (H : Nat) : Poly :=
  pSum ((sites H).map (fun z => pSum (planes.map (fun pl => plaqRe H z pl.1 pl.2))))

/-- Action density at z: sum over the six planes of 1 - Re tr(U_p)/2. -/
def actDens (H : Nat) (z : Site) : Poly :=
  pSum (planes.map (fun pl => pSub (pConst oneQ) (plaqRe H z pl.1 pl.2)))

/-- The renormalised field zr * (action density - cr). -/
def field (H : Nat) (zr cr : Q) (z : Site) : Poly := pScaleM zr [] (pSub (actDens H z) (pConst cr))

/-- The product of the field over a list of sites. -/
def corr (H : Nat) (zr cr : Q) (zs : List Site) : Poly :=
  zs.foldr (fun z acc => pMul (field H zr cr z) acc) (pConst oneQ)

/-- Z_N(F) = sum_{j ≤ N} beta^j/j! E_Haar[F * W^j]: the Taylor truncations of the Wilson weight exp(beta W). -/
def ZN (H : Nat) (β : Q) (F : Poly) (N : Nat) : Q :=
  sumTo (fun j => mulQ (qdiv (qpow β j) (qN (factN j))) (integ H (pMul F (pPow (wilsonSum H) j)))) (N + 1)

/-- The finite-volume Wilson expectation <F>_{H, beta} as a rational sequence (its limit over N). -/
def latSeq (H : Nat) (β : Q) (F : Poly) : RS := fun N => qdiv (ZN H β F N) (ZN H β (pConst oneQ) N)

/-! ## Configurations of points -/

def AllL {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => P x ∧ AllL P xs

/-- Pairwise distinct points. -/
def Distinct : List Pt → Prop
  | [] => True
  | x :: xs => AllL (fun y => x ≠ y) xs ∧ Distinct xs

/-- x and y differ by at least δ in some coordinate. -/
def Sep (δ : Q) (x y : Pt) : Prop :=
  ∃ d, qle δ (qsub (x.co d) (y.co d)) ∨ qle δ (qsub (y.co d) (x.co d))

def SepAll (δ : Q) : List Pt → Prop
  | [] => True
  | x :: xs => AllL (Sep δ x) xs ∧ SepAll δ xs

/-- Corresponding points of the two lists are within η in every coordinate. -/
def CloseL (η : Q) : List Pt → List Pt → Prop
  | [], [] => True
  | x :: xs, y :: ys => (∀ d, qclose η (x.co d) (y.co d)) ∧ CloseL η xs ys
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- Every coordinate in [-B, B]. -/
def Bounded (B : Q) (xs : List Pt) : Prop := AllL (fun x => ∀ d, qclose B (x.co d) zeroQ) xs

/-- The site z is within one lattice unit of 2^k x in every coordinate and lies in the box of half-side H. -/
def ApproxPt (k H : Nat) (x : Pt) (z : Site) : Prop :=
  ∀ d, qclose oneQ (qI (z.co d)) (mulQ (qN (2 ^ k)) (x.co d)) ∧
    -Int.ofNat H ≤ z.co d ∧ z.co d + 1 ≤ Int.ofNat H

def ApproxL (k H : Nat) : List Pt → List Site → Prop
  | [], [] => True
  | x :: xs, z :: zs => ApproxPt k H x z ∧ ApproxL k H xs zs
  | [], _ :: _ => False
  | _ :: _, [] => False

/-! ## The continuum limit and the axioms -/

/-- Half-side (in lattice units) of the box at level k: physical half-side 2^(m k), spacing 2^(-k). -/
def Hk (m : Nat → Nat) (k : Nat) : Nat := 2 ^ (m k + k)

/-- (C) The lattice Schwinger functions of the renormalised field converge to S at distinct rational points. -/
def Converges (β : Nat → Q) (m : Nat → Nat) (zr cr : Nat → Q) (S : List Pt → RS) : Prop :=
  ∀ xs, Distinct xs → RCauchy (S xs) ∧
    ∀ e, qpos e → ∃ K, ∀ k, K ≤ k → ∀ zs, ApproxL k (Hk m k) xs zs →
      ∃ N0, ∀ N, N0 ≤ N → qclose e (latSeq (Hk m k) (β k) (corr (Hk m k) (zr k) (cr k) zs) N) (S xs N)

/-- (OS0) Temperedness with the linear growth condition |S_n| ≤ C^n (n!)^α δ^(-p n) on δ-separated configurations
  (δ ≤ 1), and uniform continuity on bounded δ-separated configurations (so S extends continuously to all
  non-coinciding real points). -/
def OS0 (S : List Pt → RS) : Prop :=
  (∃ α p : Nat, ∃ C : Q, ∀ xs δ, qpos δ → qle δ oneQ → SepAll δ xs →
      RAbsLe (S xs) (mulQ (qpow C xs.length) (mulQ (qN (factN xs.length ^ α)) (qpow (invQ δ) (p * xs.length))))) ∧
  (∀ n : Nat, ∀ δ e B, qpos δ → qpos e → ∃ η, qpos η ∧ ∀ xs ys, xs.length = n → ys.length = n →
      Bounded B xs → Bounded B ys → SepAll δ xs → SepAll δ ys → CloseL η xs ys →
      RAbsLe (rSub (S xs) (S ys)) e)

/-- A rational 4 × 4 matrix R with R^T R = 1. -/
def Orth (R : Dir → Dir → Q) : Prop :=
  ∀ i j, dsum (fun c => mulQ (R c i) (R c j)) = (if i.beq j then oneQ else zeroQ)

/-- x ↦ R x + b. -/
def euc (R : Dir → Dir → Q) (b : Pt) (x : Pt) : Pt :=
  Pt.ofFun (fun i => addQ (dsum (fun j => mulQ (R i j) (x.co j))) (b.co i))

/-- (OS1) Euclidean invariance: rational orthogonal matrices (dense in O(4)) and rational translations. -/
def OS1 (S : List Pt → RS) : Prop :=
  ∀ R b xs, Orth R → Distinct xs → REq (S (xs.map (euc R b))) (S xs)

/-- Time reflection. -/
def theta (x : Pt) : Pt := ⟨negQ x.c0, x.c1, x.c2, x.c3⟩

/-- Σ_{i,j} c_i c_j S(θ xs_i ++ xs_j). -/
def rpSum (S : List Pt → RS) (fam : List (Q × List Pt)) : RS := fun n =>
  fam.foldr (fun u acc => fam.foldr (fun v acc' =>
    addQ (mulQ (mulQ u.1 v.1) (S ((u.2.map theta) ++ v.2) n)) acc') acc) zeroQ

/-- (OS2) Reflection positivity. -/
def OS2 (S : List Pt → RS) : Prop :=
  ∀ fam : List (Q × List Pt), AllL (fun u => Distinct u.2 ∧ AllL (fun x => qpos x.c0) u.2) fam →
    RNonneg (rpSum S fam)

/-- (OS3) Permutation symmetry (adjacent transpositions). -/
def OS3 (S : List Pt → RS) : Prop :=
  ∀ as bs x y, Distinct (as ++ x :: y :: bs) → REq (S (as ++ x :: y :: bs)) (S (as ++ y :: x :: bs))

/-- Truncated two-point function. -/
def trunc2 (S : List Pt → RS) (x y : Pt) : RS := rSub (S [x, y]) (rMul (S [x]) (S [y]))

/-- Fourth cumulant κ(1,2,3,4) = Σ_π (-1)^(|π|-1) (|π|-1)! Π_{B ∈ π} S(B). -/
def cum4 (S : List Pt → RS) (x1 x2 x3 x4 : Pt) : RS :=
  let m1 := S [x1]; let m2 := S [x2]; let m3 := S [x3]; let m4 := S [x4]
  let m12 := S [x1, x2]; let m13 := S [x1, x3]; let m14 := S [x1, x4]
  let m23 := S [x2, x3]; let m24 := S [x2, x4]; let m34 := S [x3, x4]
  let m123 := S [x1, x2, x3]; let m124 := S [x1, x2, x4]; let m134 := S [x1, x3, x4]; let m234 := S [x2, x3, x4]
  let p1 := rAdd (rAdd (rMul m1 m234) (rMul m2 m134)) (rAdd (rMul m3 m124) (rMul m4 m123))
  let p2 := rAdd (rAdd (rMul m12 m34) (rMul m13 m24)) (rMul m14 m23)
  let p3 := rAdd (rAdd (rAdd (rMul (rMul m1 m2) m34) (rMul (rMul m1 m3) m24)) (rMul (rMul m1 m4) m23))
              (rAdd (rAdd (rMul (rMul m2 m3) m14) (rMul (rMul m2 m4) m13)) (rMul (rMul m3 m4) m12))
  let p4 := rMul (rMul m1 m2) (rMul m3 m4)
  rSub (rAdd (rSub (rSub (S [x1, x2, x3, x4]) p1) p2) (rScale (qN 2) p3)) (rScale (qN 6) p4)

/-- (NT) Non-triviality: a non-zero truncated two-point function and a non-zero fourth cumulant (not Gaussian). -/
def Nontrivial (S : List Pt → RS) : Prop :=
  (∃ x y, Distinct [x, y] ∧ RApart (trunc2 S x y)) ∧
  (∃ x1 x2 x3 x4, Distinct [x1, x2, x3, x4] ∧ RApart (cum4 S x1 x2 x3 x4))

/-- Time translation by t. -/
def tsh (t : Nat) (x : Pt) : Pt := ⟨addQ x.c0 (qN t), x.c1, x.c2, x.c3⟩

/-- (MG) Mass gap: exponential clustering in Euclidean time at a uniform rate r < 1, i.e. Delta = -log r > 0. -/
def MassGap (S : List Pt → RS) : Prop :=
  ∃ r, qpos r ∧ qpos (qsub oneQ r) ∧ ∀ xs ys, ∃ C : Q, ∀ t : Nat, Distinct (xs ++ ys.map (tsh t)) →
    RAbsLe (rSub (S (xs ++ ys.map (tsh t))) (rMul (S xs) (S ys))) (mulQ C (qpow r t))

/-- **T45 (open).** Four-dimensional SU(2) Yang--Mills: along couplings beta_k → ∞ (lattice spacing 2^(-k), physical
  box side 2^(m_k + 1) with m_k ≥ k), the lattice Wilson theory has a continuum limit S of the renormalised
  action-density field which satisfies the Osterwalder--Schrader axioms, is non-trivial, and has a mass gap. -/
def T45 : Prop :=
  ∃ (β : Nat → Q) (m : Nat → Nat) (zr cr : Nat → Q) (S : List Pt → RS),
    (∀ k, k ≤ m k) ∧ (∀ B, ∃ K, ∀ k, K ≤ k → qle B (β k)) ∧
    Converges β m zr cr S ∧ OS0 S ∧ OS1 S ∧ OS2 S ∧ OS3 S ∧ Nontrivial S ∧ MassGap S

end Open.YangMills

#print axioms Open.YangMills.momS3
#print axioms Open.YangMills.latSeq
#print axioms Open.YangMills.Converges
#print axioms Open.YangMills.OS0
#print axioms Open.YangMills.OS1
#print axioms Open.YangMills.OS2
#print axioms Open.YangMills.MassGap
#print axioms Open.YangMills.T45
