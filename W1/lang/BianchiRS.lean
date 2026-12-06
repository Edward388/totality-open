/-
  lang/BianchiRS — T21: **the relation matrix of Γ₀(π) ⊂ PSL₂(O_d), defined in the chain** (prime norm N(π) = q).
  A port of work/numeric_bianchi.py (Gamma0, relation_matrix) for d = 1, 2, 7, 11 with the presentations there
  (Fine / Swan):
    red           O_d → 𝔽_q, θ ↦ r (r the least residue with π | θ − r)
    ngen, rels    generators (letter g ↦ g + 1, inverse ↦ −(g + 1)) and relators
    act, actI     the generators acting on P¹(𝔽_q) (point 0 = (1 : 0), point c + 1 = (c : 1)), and the inverse permutations
    bfs           the breadth-first spanning tree of the coset graph from (0 : 1) (Γ₀(π) is its stabiliser)
    cols          the Schreier generators: (coset, generator) pairs not in the tree
    rewrite       abelianised Reidemeister–Schreier rewriting of a relator read from a coset
    relMat d π    the rows (one per coset and relator, cosets outer) as dense integer lists:
                  H₁(Γ₀(π), ℤ) = ℤ^cols / (row span of relMat d π)
    relMat_37     relMat 1 (6, 1) = lang/BianchiT37.Mrows  (the certificate files are about this matrix)
  Lean 4 core only; definitions by structural recursion (fuel), one evaluation by rfl, no axioms.
-/
import W1.lang.BianchiT37

namespace BianchiRS

/-- sign tests on integers by their constructors. -/
def isZ : Int → Bool
  | .ofNat n => (match n with
    | 0 => true
    | _ + 1 => false)
  | .negSucc _ => false

def isPos : Int → Bool
  | .ofNat n => (match n with
    | 0 => false
    | _ + 1 => true)
  | .negSucc _ => false

def isNeg : Int → Bool
  | .ofNat _ => false
  | .negSucc _ => true

/-- elements x + yθ of O_d. -/
abbrev O := Int × Int

/-- θ² = c0 + c1 θ. -/
def cc (d : Nat) : Int × Int :=
  if d == 1 then (-1, 0) else if d == 2 then (-2, 0) else if d == 7 then (-2, 1) else if d == 11 then (-3, 1) else (-1, -1)

def omul (d : Nat) (a b : O) : O :=
  (a.1 * b.1 + a.2 * b.2 * (cc d).1, a.1 * b.2 + a.2 * b.1 + a.2 * b.2 * (cc d).2)

def conj (d : Nat) (a : O) : O :=
  if d == 1 || d == 2 then (a.1, -a.2) else if d == 7 || d == 11 then (a.1 + a.2, -a.2) else (a.1 - a.2, -a.2)

def norm (d : Nat) (a : O) : Int := (omul d a (conj d a)).1

/-- b ∣ a in O_d. -/
def dvd (d : Nat) (b a : O) : Bool :=
  isZ ((omul d a (conj d b)).1 % norm d b) && isZ ((omul d a (conj d b)).2 % norm d b)

/-- the least r < q with π ∣ θ − r (fuel k counts down from q). -/
def findR (d : Nat) (pi : O) (q : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if dvd d pi (-(Int.ofNat (q - (k + 1))), 1) then q - (k + 1) else findR d pi q k

/-- the residue field data: (q, r). -/
def qr (d : Nat) (pi : O) : Nat × Nat := ((norm d pi).toNat, findR d pi (norm d pi).toNat (norm d pi).toNat)

def red (q r : Nat) (z : O) : Nat := ((z.1 + z.2 * Int.ofNat r) % Int.ofNat q).toNat

/-- x^e mod q. -/
def powMod (q x : Nat) : Nat → Nat
  | 0 => 1 % q
  | e + 1 => (x * powMod q x e) % q

def finv (q x : Nat) : Nat := powMod q x (q - 2)

/-- 2 × 2 matrices over O_d. -/
abbrev Mat := (O × O) × (O × O)

/-- the generators in sorted letter order: d = 1: a, l, t, u; otherwise a, t, u. -/
def ngen (d : Nat) : Nat := if d == 1 then 4 else 3

def matA : Mat := (((0, 0), (-1, 0)), ((1, 0), (0, 0)))
def matT : Mat := (((1, 0), (1, 0)), ((0, 0), (1, 0)))
def matU : Mat := (((1, 0), (0, 1)), ((0, 0), (1, 0)))
def matL : Mat := (((0, -1), (0, 0)), ((0, 0), (0, 1)))

def genMat (d g : Nat) : Mat :=
  if d == 1 then (if g == 0 then matA else if g == 1 then matL else if g == 2 then matT else matU)
  else (if g == 0 then matA else if g == 1 then matT else matU)

/-- the relators, letter g as g + 1 and its inverse as −(g + 1):
    d = 1: a², l², (al)², (tl)², (ul)², (at)³, (ual)³, [t, u];  d = 2: a², (at)³, (u⁻¹aua)², [t, u];
    d = 7, 11: a², (at)³, [t, u], (atu⁻¹au)^k, k = 2, 3. -/
def rels (d : Nat) : List (List Int) :=
  if d == 1 then [[1, 1], [2, 2], [1, 2, 1, 2], [3, 2, 3, 2], [4, 2, 4, 2], [1, 3, 1, 3, 1, 3], [4, 1, 2, 4, 1, 2, 4, 1, 2], [3, 4, -3, -4]]
  else if d == 2 then [[1, 1], [1, 2, 1, 2, 1, 2], [-3, 1, 3, 1, -3, 1, 3, 1], [2, 3, -2, -3]]
  else if d == 7 then [[1, 1], [1, 2, 1, 2, 1, 2], [2, 3, -2, -3], [1, 2, -3, 1, 3, 1, 2, -3, 1, 3]]
  else [[1, 1], [1, 2, 1, 2, 1, 2], [2, 3, -2, -3], [1, 2, -3, 1, 3, 1, 2, -3, 1, 3, 1, 2, -3, 1, 3]]

/-- the point (c : d) of P¹(𝔽_q) as an index. -/
def pnorm (q c e : Nat) : Nat := if e % q == 0 then 0 else (c * finv q e) % q + 1

/-- point k as a row vector. -/
def pt (k : Nat) : Nat × Nat := if k == 0 then (1, 0) else (k - 1, 1)

/-- the row vector of point k times the matrix M (reduced mod π). -/
def act (q r : Nat) (M : Mat) (k : Nat) : Nat :=
  pnorm q ((pt k).1 * red q r M.1.1 + (pt k).2 * red q r M.2.1) ((pt k).1 * red q r M.1.2 + (pt k).2 * red q r M.2.2)

/-- entry i of a list (default 0). -/
def nthN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthN xs n

def nthL {α : Type} (z : α) : List α → Nat → α
  | [], _ => z
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthL z xs n

/-- the first c < n (scanning from n − k) with A c = t. -/
def preF (A : List Nat) (t n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if nthN A (n - (k + 1)) == t then n - (k + 1) else preF A t n k

/-- the action tables of all generators, and their inverses. -/
def actT (d q r : Nat) : List (List Nat) :=
  (List.range (ngen d)).map (fun g => (List.range (q + 1)).map (act q r (genMat d g)))

def actI (d q r : Nat) : List (List Nat) :=
  (actT d q r).map (fun A => (List.range (q + 1)).map (fun k => preF A k (q + 1) (q + 1)))

def bget : List Bool → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, n + 1 => bget xs n

def bset : List Bool → Nat → List Bool
  | [], _ => []
  | _ :: xs, 0 => true :: xs
  | x :: xs, n + 1 => x :: bset xs n

/-- BFS state: visited cosets, tree edges (coset, generator), next frontier. -/
abbrev St := List Bool × List (Nat × Nat) × List Nat

def visit (T I : List (List Nat)) (st : St) (c g : Nat) : St :=
  let c2 := nthN (nthL [] T g) c
  let s1 : St := if bget st.1 c2 then st else (bset st.1 c2, st.2.1 ++ [(c, g)], st.2.2 ++ [c2])
  let c3 := nthN (nthL [] I g) c
  if bget s1.1 c3 then s1 else (bset s1.1 c3, s1.2.1 ++ [(c3, g)], s1.2.2 ++ [c3])

def layer (T I : List (List Nat)) (ng : Nat) (st : St) : List Nat → St
  | [] => st
  | c :: cs => layer T I ng ((List.range ng).foldl (fun s g => visit T I s c g) st) cs

def bfs (T I : List (List Nat)) (ng : Nat) : Nat → List Bool → List (Nat × Nat) → List Nat → List (Nat × Nat)
  | 0, _, tree, _ => tree
  | f + 1, vis, tree, fr =>
    match fr with
    | [] => tree
    | c :: cs => bfs T I ng f (layer T I ng (vis, tree, []) (c :: cs)).1 (layer T I ng (vis, tree, []) (c :: cs)).2.1
        (layer T I ng (vis, tree, []) (c :: cs)).2.2

def pairEq (a b : Nat × Nat) : Bool := a.1 == b.1 && a.2 == b.2

def memP (x : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => false
  | y :: ys => pairEq x y || memP x ys

def idxP (x : Nat × Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | y :: ys => if pairEq x y then some 0 else (idxP x ys).map (· + 1)

/-- the spanning tree from the coset (0 : 1) = point 1. -/
def tree (d q r : Nat) : List (Nat × Nat) :=
  bfs (actT d q r) (actI d q r) (ngen d) (q + 2) (bset ((List.range (q + 1)).map (fun _ => false)) 1) [] [1]

def cat {α : Type} : List (List α) → List α
  | [] => []
  | l :: ls => l ++ cat ls

/-- the Schreier generators. -/
def cols (d q r : Nat) : List (Nat × Nat) :=
  cat ((List.range (q + 1)).map (fun c => ((List.range (ngen d)).filter (fun g => !memP (c, g) (tree d q r))).map (fun g => (c, g))))

/-- add e at position k. -/
def addAt (e : Int) : List Int → Nat → List Int
  | [], _ => []
  | x :: xs, 0 => (x + e) :: xs
  | x :: xs, n + 1 => x :: addAt e xs n

def bump (C : List (Nat × Nat)) (key : Nat × Nat) (e : Int) (v : List Int) : List Int :=
  match idxP key C with
  | none => v
  | some k => addAt e v k

/-- one letter of the rewriting. -/
def step (T I : List (List Nat)) (C : List (Nat × Nat)) (st : List Int × Nat) (x : Int) : List Int × Nat :=
  if isPos x then (bump C (st.2, x.natAbs - 1) 1 st.1, nthN (nthL [] T (x.natAbs - 1)) st.2)
  else (bump C (nthN (nthL [] I (x.natAbs - 1)) st.2, x.natAbs - 1) (-1) st.1, nthN (nthL [] I (x.natAbs - 1)) st.2)

def rewrite (T I : List (List Nat)) (C : List (Nat × Nat)) (w : List Int) (c : Nat) : List Int :=
  (w.foldl (step T I C) ((C.map (fun _ => (0 : Int))), c)).1

/-- **the relation matrix of Γ₀(π)** (rows: cosets outer, relators inner). -/
def relMat (d : Nat) (pi : O) : List (List Int) :=
  let q := (qr d pi).1
  let r := (qr d pi).2
  let T := actT d q r
  let I := actI d q r
  let C := cols d q r
  cat ((List.range (q + 1)).map (fun c => (rels d).map (fun w => rewrite T I C w c)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- the chain's matrix at π = 6 + i (N = 37) is this one. -/
theorem relMat_37 : relMat 1 (6, 1) = BianchiT37.Mrows := by rfl

end BianchiRS

#print axioms BianchiRS.isZ
#print axioms BianchiRS.isPos
#print axioms BianchiRS.isNeg
#print axioms BianchiRS.O
#print axioms BianchiRS.cc
#print axioms BianchiRS.omul
#print axioms BianchiRS.conj
#print axioms BianchiRS.norm
#print axioms BianchiRS.dvd
#print axioms BianchiRS.findR
#print axioms BianchiRS.qr
#print axioms BianchiRS.red
#print axioms BianchiRS.powMod
#print axioms BianchiRS.finv
#print axioms BianchiRS.Mat
#print axioms BianchiRS.ngen
#print axioms BianchiRS.matA
#print axioms BianchiRS.matT
#print axioms BianchiRS.matU
#print axioms BianchiRS.matL
#print axioms BianchiRS.genMat
#print axioms BianchiRS.rels
#print axioms BianchiRS.pnorm
#print axioms BianchiRS.pt
#print axioms BianchiRS.act
#print axioms BianchiRS.nthN
#print axioms BianchiRS.nthL
#print axioms BianchiRS.preF
#print axioms BianchiRS.actT
#print axioms BianchiRS.actI
#print axioms BianchiRS.bget
#print axioms BianchiRS.bset
#print axioms BianchiRS.St
#print axioms BianchiRS.visit
#print axioms BianchiRS.layer
#print axioms BianchiRS.bfs
#print axioms BianchiRS.pairEq
#print axioms BianchiRS.memP
#print axioms BianchiRS.idxP
#print axioms BianchiRS.tree
#print axioms BianchiRS.cat
#print axioms BianchiRS.cols
#print axioms BianchiRS.addAt
#print axioms BianchiRS.bump
#print axioms BianchiRS.step
#print axioms BianchiRS.rewrite
#print axioms BianchiRS.relMat
#print axioms BianchiRS.relMat_37
