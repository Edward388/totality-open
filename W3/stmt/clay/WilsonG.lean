/-
  stmt/clay/WilsonG — T45C-d: the lattice Wilson theory of a gauge group G (stmt/clay/GaugeGrp) on the periodic
  box of ym/YMOpen, and its gauge-invariant local observables.  Definitions only, Lean 4 core, no axioms.
    * Each link (z, mu) carries a matrix U_{z,mu} of G; its 2N^2 coordinates are the variables
      linkIdx(z, mu) * 2N^2 + (0 .. 2N^2 - 1).
    * Haar measure of the box: the product of h over the links (links independent): the integral of a monomial
      is the product over the links of h applied to the part of the monomial on that link, moved to block 0.
    * Wilson action with the trace of the fundamental representation: the weight is exp(beta * sum_p Re tr(U_p) / N)
      (the constant part of beta * sum_p (1 - Re tr(U_p)/N) cancels in expectations), expanded in its Taylor series
      as in T45 (latSeqG).
    * Gauge-invariant local observables: polynomials in Re tr and Im tr of Wilson loops (closed lattice paths);
      plaquette products are the loops around one plaquette.  A local observable shape is a polynomial in loops
      based at the origin; it is translated to any site.
-/
import W3.stmt.clay.GaugeGrp

namespace Open.YangMillsC

open LibRat Open.YangMills

/-- the index of the link (z, mu) in the box of half-side H -/
def linkIdx (H : Nat) (z : Site) (μ : Dir) : Nat :=
  let c := fun d => Int.toNat (z.co d + Int.ofNat H)
  (((c .d0 * (2 * H) + c .d1) * (2 * H) + c .d2) * (2 * H) + c .d3) * 4 + μ.idx

/-- the number of links of the box -/
def nLinks (H : Nat) : Nat := (2 * H) ^ 4 * 4

/-- the matrix of variables of the link (z, mu) -/
def linkM (G : GG) (H : Nat) (z : Site) (μ : Dir) : CM := cmVar G.N (linkIdx H z μ * (2 * G.N * G.N))

/-- the variables of the block b (link number b), moved to block 0 -/
def blockPart (B b : Nat) (m : List Nat) : List Nat :=
  (m.filter (fun v => Nat.ble (b * B) v && Nat.blt v ((b + 1) * B))).map (fun v => v - b * B)

/-- the Haar integral over all links of a monomial (product over the links of h) -/
def integMonoG (G : GG) (h : MP → Q) (H : Nat) (m : List Nat) : Q :=
  (List.range (nLinks H)).foldr (fun b acc => mulQ (h [(oneQ, blockPart (2 * G.N * G.N) b m)]) acc) oneQ

def integG (G : GG) (h : MP → Q) (H : Nat) : MP → Q
  | [] => zeroQ
  | (c, m) :: r => addQ (mulQ c (integMonoG G h H m)) (integG G h H r)

/-- real part of the trace -/
def reTr (N : Nat) (A : CM) : MP := sumR (fun i => (A i i).1) N
/-- imaginary part of the trace -/
def imTr (N : Nat) (A : CM) : MP := sumR (fun i => (A i i).2) N

/-- U_p = U_{z,mu} U_{z+mu,nu} U_{z+nu,mu}^* U_{z,nu}^* -/
def plaqM (G : GG) (H : Nat) (z : Site) (μ ν : Dir) : CM :=
  cmMul G.N (cmMul G.N (cmMul G.N (linkM G H z μ) (linkM G H (z.sh H μ) ν)) (cmStar (linkM G H (z.sh H ν) μ)))
    (cmStar (linkM G H z ν))

/-- the exponent of the Wilson weight: sum over the plaquettes of Re tr(U_p) / N -/
def wilsonSumG (G : GG) (H : Nat) : MP :=
  mpScale (qdiv oneQ (qN G.N)) []
    (mpSum ((sites H).map (fun z => mpSum (planes.map (fun pl => reTr G.N (plaqM G H z pl.1 pl.2))))))

def mpPow (p : MP) : Nat → MP
  | 0 => mpC oneQ
  | n + 1 => mpMul (mpPow p n) p

/-- Z_N(F) = sum_{j ≤ N} beta^j/j! E_Haar[F * W^j] -/
def ZNG (G : GG) (h : MP → Q) (H : Nat) (β : Q) (F : MP) (N : Nat) : Q :=
  sumTo (fun j => mulQ (qdiv (qpow β j) (qN (factN j))) (integG G h H (mpMul F (mpPow (wilsonSumG G H) j)))) (N + 1)

/-- the finite-volume Wilson expectation of F (its limit over N) -/
def latSeqG (G : GG) (h : MP → Q) (H : Nat) (β : Q) (F : MP) : RS :=
  fun N => qdiv (ZNG G h H β F N) (ZNG G h H β (mpC oneQ) N)

/-! ## Wilson loops and local observables -/

/-- a step of a lattice path: a direction and whether it is walked forwards -/
structure Step where
  dir : Dir
  fwd : Bool

/-- one step back from z in direction mu (the site z - mu of the periodic box) -/
def dn (H : Nat) (a : Int) : Int := cond (decide (a = -Int.ofNat H)) (Int.ofNat H - 1) (a - 1)

def siteDn (H : Nat) (z : Site) (μ : Dir) : Site :=
  ⟨cond (Dir.beq μ .d0) (dn H z.c0) z.c0, cond (Dir.beq μ .d1) (dn H z.c1) z.c1,
   cond (Dir.beq μ .d2) (dn H z.c2) z.c2, cond (Dir.beq μ .d3) (dn H z.c3) z.c3⟩

/-- the transporter along a path from z, and the end site -/
def pathM (G : GG) (H : Nat) : Site → List Step → CM × Site
  | z, [] => (cmOne, z)
  | z, s :: r =>
    cond s.fwd
      (let q := pathM G H (z.sh H s.dir) r; (cmMul G.N (linkM G H z s.dir) q.1, q.2))
      (let w := siteDn H z s.dir; let q := pathM G H w r; (cmMul G.N (cmStar (linkM G H w s.dir)) q.1, q.2))

/-- the net displacement of a path along a direction -/
def netD (μ : Dir) : List Step → Int
  | [] => 0
  | s :: r => cond (Dir.beq s.dir μ) (cond s.fwd 1 (-1)) 0 + netD μ r

/-- a closed path (a loop): net displacement zero in every direction -/
def Closed (l : List Step) : Prop := ∀ μ, netD μ l = 0

/-- a loop functional: Re tr or Im tr of the loop based at an offset site -/
structure LoopF where
  off : Dir → Int
  path : List Step
  im : Bool

/-- the base site of the loop when the observable sits at z (periodic box) -/
def offSite (H : Nat) (z : Site) (o : Dir → Int) : Site :=
  let w := fun d (a : Int) => ((a + o d + Int.ofNat H) % (2 * Int.ofNat H)) - Int.ofNat H
  ⟨w .d0 z.c0, w .d1 z.c1, w .d2 z.c2, w .d3 z.c3⟩

def loopP (G : GG) (H : Nat) (z : Site) (L : LoopF) : MP :=
  let M := (pathM G H (offSite H z L.off) L.path).1
  cond L.im (imTr G.N M) (reTr G.N M)

/-- a **local gauge-invariant observable shape**: a polynomial in loop functionals of closed loops near the origin -/
structure LocObs where
  terms : List (Q × List LoopF)

def LocObs.ok (O : LocObs) : Prop := ∀ t, t ∈ O.terms → ∀ L, L ∈ t.2 → Closed L.path

/-- the observable O placed at the site z -/
def obsAt (G : GG) (H : Nat) (O : LocObs) (z : Site) : MP :=
  mpSum (O.terms.map (fun t => mpScale t.1 [] (t.2.foldr (fun L acc => mpMul (loopP G H z L) acc) (mpC oneQ))))

end Open.YangMillsC
