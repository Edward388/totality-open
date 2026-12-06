/-
  lang/DetTri — T52 (tool for T21), cycle 801: **the determinant of a triangular matrix, every size n**.
  DetNChain.det is the Laplace expansion along row 0 of a list of columns. Here:
    Z0 cs          every column of cs vanishes in row 0
    lapS_z0        a Laplace walk over columns vanishing in row 0 is 0
    det_first      Z0 cs ⇒ det (n+1) (c :: cs) = c(0) · det n (cs with row 0 dropped)        (block step)
    Tri n, dg n    lower triangular of size n (Z0 of the later columns, then the same for the minor) and the diagonal product
    det_tri        Tri n cs, |cs| = n ⇒ det n cs = Π diagonal                                (induction on n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.DetNChain

namespace DetTri

open DetChain DetN

variable {R : Type} (K : CRing R)

/-- every column vanishes in row 0. -/
def Z0 : List (Nat → R) → Prop
  | [] => True
  | d :: ds => d 0 = K.zero ∧ Z0 ds

/-- lower triangular of size n (fuel n). -/
def Tri : Nat → List (Nat → R) → Prop
  | 0, _ => True
  | _ + 1, [] => True
  | n + 1, _ :: cs => Z0 K cs ∧ Tri n (cs.map shc)

/-- the diagonal product (fuel n). -/
def dg : Nat → List (Nat → R) → R
  | 0, _ => K.one
  | _ + 1, [] => K.one
  | n + 1, c :: cs => K.mul (c 0) (dg n (cs.map shc))

theorem lapS_z0 (D : List (Nat → R) → R) : ∀ (xs pre suf : List (Nat → R)), Z0 K xs → lapS K D pre xs suf = K.zero
  | [], _, _, _ => rfl
  | x :: xs, pre, suf, ⟨h0, h⟩ => by
    show K.add (sgn K pre.length (K.mul (x 0) (D ((pre ++ (xs ++ suf)).map shc)))) (lapS K D (pre ++ [x]) xs suf) = K.zero
    rw [h0, zero_mul' K, sgn_zero, lapS_z0 D xs (pre ++ [x]) suf h, K.zero_add]

/-- **Block step**: a first row (c(0), 0, …, 0) splits off. -/
theorem det_first (n : Nat) (c : Nat → R) (cs : List (Nat → R)) (h : Z0 K cs) :
    det K (n + 1) (c :: cs) = K.mul (c 0) (det K n (cs.map shc)) := by
  show K.add (K.mul (c 0) (det K n ((cs ++ []).map shc))) (lapS K (det K n) [c] cs []) = _
  rw [lapS_z0 K (det K n) cs [c] [] h, app_nil', add_zero' K]

/-- **Triangular determinant**: det = product of the diagonal, every size. -/
theorem det_tri : ∀ (n : Nat) (cs : List (Nat → R)), cs.length = n → Tri K n cs → det K n cs = dg K n cs
  | 0, _, _, _ => rfl
  | n + 1, [], hl, _ => Nat.noConfusion hl
  | n + 1, c :: cs, hl, ⟨h0, ht⟩ => by
    have hl' : (cs.map shc).length = n := (len_map' shc cs).trans (Nat.succ.inj hl)
    show det K (n + 1) (c :: cs) = K.mul (c 0) (dg K n (cs.map shc))
    rw [det_first K n c cs h0, det_tri n (cs.map shc) hl' ht]

end DetTri

#print axioms DetTri.lapS_z0
#print axioms DetTri.det_first
#print axioms DetTri.det_tri
