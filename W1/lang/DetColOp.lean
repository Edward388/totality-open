/-
  lang/DetColOp — T21 retry (T52 tool), cycle 805: **elementary column operations keep the determinant, every size n**.
  Adding c times another column v to the column u (clin 1 u c v = u + c·v) does not change det, whether v stands to the left or
  to the right of u (DetNChain.det_lin, det_eq_cols). With DetNChain.det_swap and DetTri.det_tri this turns an integer
  elimination certificate into a proof of det M = ± (product of pivots) ≠ 0 — the form needed for the Bianchi relation matrices of T21.
    colop_right   det (P ++ (u + c v) :: (Q₁ ++ v :: Q₂)) = det (P ++ u :: (Q₁ ++ v :: Q₂))
    colop_left    det ((P₁ ++ v :: P₂) ++ (u + c v) :: Q) = det ((P₁ ++ v :: P₂) ++ u :: Q)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.DetNChain
import W1.lib.RingTac

namespace DetColOp

open DetChain DetN

variable {R : Type} (K : CRing R)

theorem lin1 (a c : R) : K.add (K.mul K.one a) (K.mul c K.zero) = a := by lib_ring

theorem colop_right (n : Nat) (P Q1 Q2 : List (Nat → R)) (u v : Nat → R) (c : R)
    (hl : (P ++ u :: (Q1 ++ v :: Q2)).length = n) :
    det K n (P ++ clin K K.one u c v :: (Q1 ++ v :: Q2)) = det K n (P ++ u :: (Q1 ++ v :: Q2)) := by
  have hl' : (P ++ v :: (Q1 ++ v :: Q2)).length = n := by
    rw [len_app'] at hl ⊢
    exact hl
  rw [det_lin K n P (Q1 ++ v :: Q2) u v K.one c hl, det_eq_cols K n Q2 v Q1 P hl', lin1]

theorem colop_left (n : Nat) (P1 P2 Q : List (Nat → R)) (u v : Nat → R) (c : R)
    (hl : ((P1 ++ v :: P2) ++ u :: Q).length = n) :
    det K n ((P1 ++ v :: P2) ++ clin K K.one u c v :: Q) = det K n ((P1 ++ v :: P2) ++ u :: Q) := by
  have e : (P1 ++ v :: P2) ++ v :: Q = P1 ++ v :: (P2 ++ v :: Q) := app_assoc' P1 (v :: P2) (v :: Q)
  have hl' : (P1 ++ v :: (P2 ++ v :: Q)).length = n := by
    rw [← e, len_app']
    rw [len_app'] at hl
    exact hl
  rw [det_lin K n (P1 ++ v :: P2) Q u v K.one c hl, e, det_eq_cols K n Q v P2 P1 hl', lin1]

end DetColOp

#print axioms DetColOp.lin1
#print axioms DetColOp.colop_right
#print axioms DetColOp.colop_left
