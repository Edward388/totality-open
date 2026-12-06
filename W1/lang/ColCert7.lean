/-
  lang/ColCert7 — T21, cycle 820: **lower bound for |H₁| = |ℤ^cols / row lattice|** without `%`.
    map_app, vsc_app, quot_app   gluing chunked quotient certificates (M.map (dot F) = d · QM, checked by rfl per chunk)
    lower   if F · w_j = d·q_j + δ_ij and F · r = d·(QM)_r for every row r of M, then two combinations Σ c_j w_j and
            Σ c'_j w_j that differ by an element Σ a_k r_k of the row lattice have c_i ≡ c'_i (mod d).
            With one such F_i for every invariant factor d_i, the vectors Σ c_j w_j (0 ≤ c_i < d_i) are pairwise
            inequivalent modulo the rows: H₁ has at least ∏ d_i elements.
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.ColCert6

namespace ColCert7

open ColCert2 ColCert6

theorem map_app (f : List Int → Int) : ∀ A B : List (List Int), (A ++ B).map f = A.map f ++ B.map f
  | [], _ => rfl
  | a :: A, B => congrArg (f a :: ·) (map_app f A B)

theorem vsc_app (d : Int) : ∀ A B : List Int, vsc d (A ++ B) = vsc d A ++ vsc d B
  | [], _ => rfl
  | a :: A, B => congrArg (d * a :: ·) (vsc_app d A B)

/-- gluing two chunks of a quotient certificate. -/
theorem quot_app (F : List Int) (d : Int) (A B : List (List Int)) (qa qb : List Int)
    (ha : A.map (dot F) = vsc d qa) (hb : B.map (dot F) = vsc d qb) :
    (A ++ B).map (dot F) = vsc d (qa ++ qb) := by
  rw [map_app, ha, hb, vsc_app]

/-- **inequivalent combinations**: Σ c_j w_j = Σ c'_j w_j + Σ a_k r_k forces c_i ≡ c'_i (mod d). -/
theorem lower (F : List Int) (d : Int) (Ws M : List (List Int)) (Q QM : List Int) (i : Nat)
    (hP : Ws.map (dot F) = vadd (vsc d Q) (unitL i)) (hM : M.map (dot F) = vsc d QM)
    (c c' a : List Int) (h : lcomb c Ws = vadd (lcomb c' Ws) (lcomb a M)) :
    ∃ k : Int, nth0 c i = nth0 c' i + d * k := by
  have h1 := congrArg (dot F) h
  rw [dot_vadd, surj F d Ws Q i hP c, surj F d Ws Q i hP c', dot_lcomb, hM, dot_vsc] at h1
  have h2 := congrArg (fun t => t - d * dot c Q) h1
  refine ⟨dot c' Q + dot a QM - dot c Q, ?_⟩
  calc nth0 c i = (d * dot c Q + nth0 c i) - d * dot c Q := by lib_int
    _ = (d * dot c' Q + nth0 c' i + d * dot a QM) - d * dot c Q := h2
    _ = nth0 c' i + d * (dot c' Q + dot a QM - dot c Q) := by lib_int

end ColCert7

#print axioms ColCert7.map_app
#print axioms ColCert7.vsc_app
#print axioms ColCert7.quot_app
#print axioms ColCert7.lower
