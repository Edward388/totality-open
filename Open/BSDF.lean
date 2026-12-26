/-
  stmt/T39FullR3.lean — the full Birch and Swinnerton-Dyer conjecture (T39fullR3, and its rank part T39fullOrdR3) as
  fixed open statements for every elliptic curve over Q; replaces stmt/T39FullR2.lean (T39fullR2, T39fullOrdR2).
  Why it replaces it: T39fullR2 counts Sha with ShaCountR of stmt/bsdf/ShaR, whose associativity clause (IsTorsorR
  clause 3) and equivariance clause (IsoTR clause 4) feed an image list back into a cover without asking it to be a
  point of the torsor; a list of another length such as [0, y] is then read as [0 : y : 1]. The standard axioms are
  for points of C. Here Sha is counted with ShaCountR2 of stmt/bsdf/ShaR2 (fed-back lists are points of the torsor).
  The rank part does not involve Sha and is unchanged (T39fullOrdR3 is T39fullOrdR2).
    T39fullR3     for every E: a minimal model E' of E exists, L(E', s) is entire, E'(Q) has a basis modulo torsion of
                  length r, c_j = 0 for j < r, Sha(E'/Q) is finite with s >= 1 elements, and
                      c_r = Omega * Reg * #Sha * prod_p c_p / #E'(Q)_tors^2.
    T39fullOrdR3  the rank part: a minimal model E' exists, L(E', s) is entire and ord_{s=1} L(E', s) = rank E'(Q).
  Definitions only; both are left open. Lean 4 core plus stmt/T39FullR2, stmt/bsdf/ShaR2.
  Area: Birch-Swinnerton-Dyer
-/
import W2.stmt.T39FullR2
import W2.stmt.bsdf.ShaR2

namespace Open.BSDF
open LibRat Open.RQ

/-- T39fullOrdR3: the rank part (the same statement as T39fullOrdR2). -/
def T39fullOrdR3 : Prop := T39fullOrdR2

/-- T39fullR3: the Birch and Swinnerton-Dyer conjecture with the leading-coefficient formula, for a minimal model E'
    of every elliptic curve E over Q, with #Sha >= 1 counted by ShaCountR2. -/
def T39fullR3 : Prop :=
  ∀ E : WCurve, disc E ≠ 0 →
    ∃ E' : WCurve, Minimal E' ∧ IsoZ E' E ∧
    ∃ b c : Nat → RQ, Entire E' b ∧ AtOne b c ∧
    ∃ Ps : List Pt, Basis E' Ps ∧ (∀ j, j < Ps.length → EqR (c j) zeroR) ∧
    ∃ (t s C : Nat) (Om reg : RQ), 0 < t ∧ 0 < s ∧ TorsionCount E' t ∧ ShaCountR2 E' s ∧ TamProd E' C ∧
      RealPeriod E' Om ∧ Regulator E' Ps reg ∧
      EqR (c Ps.length) (fun K => mulQ (mulQ (Om K) (reg K)) (divQ (qN (s * C)) (qN (t * t))))

end Open.BSDF

#print axioms Open.BSDF.T39fullOrdR3
#print axioms Open.BSDF.T39fullR3
