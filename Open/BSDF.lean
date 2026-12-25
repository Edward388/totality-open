/-
  stmt/T39FullR2.lean — the full Birch and Swinnerton-Dyer conjecture (T39fullR2, and its rank part T39fullOrdR2) as
  fixed open statements for every elliptic curve over ℚ; replaces stmt/T39FullR.lean (T39fullR, T39fullOrdR).
  Why it replaces it: T39fullR counts Ш with ShaCount of stmt/bsdf/Sha, whose image points may have entries that are
  nonzero lists but zero in K (for example [0]); then no torsor datum satisfies IsTorsor (clause 5 fails as soon as
  some E(K) has two points), ShaCount E′ s forces s = 0, and T39fullR, which asks 0 < s, is false for every E. Here Ш
  is counted with ShaCountR of stmt/bsdf/ShaR (image entries are canonical elements of K). The rank part does not
  involve Ш and is unchanged (T39fullOrdR2 is T39fullOrdR).
    T39fullR2     for every E: a minimal model E′ of E exists, L(E′, s) is entire, E′(ℚ) has a basis modulo torsion of
                  length r, c_j = 0 for j < r, Ш(E′/ℚ) is finite with s ≥ 1 elements, and
                      c_r = Ω · Reg · #Ш · Π_p c_p / #E′(ℚ)_tors².
    T39fullOrdR2  the rank part: a minimal model E′ exists, L(E′, s) is entire and ord_{s=1} L(E′, s) = rank E′(ℚ).
  Definitions only; both are left open. Lean 4 core plus stmt/T39FullR, stmt/bsdf/ShaR.
  Area: Birch–Swinnerton-Dyer
  Main text: https://yoonsulee.org/v1se80.html (Section 80)
-/
import W2.stmt.T39FullR
import W2.stmt.bsdf.ShaR

namespace Open.BSDF
open LibRat Open.RQ

/-- T39fullOrdR2: every elliptic curve over ℚ has a minimal model E′, L(E′, s) is entire and
    ord_{s=1} L(E′, s) = rank E′(ℚ) (the same statement as T39fullOrdR). -/
def T39fullOrdR2 : Prop := T39fullOrdR

/-- T39fullR2: the Birch and Swinnerton-Dyer conjecture with the leading-coefficient formula, for a minimal model E′
    of every elliptic curve E over ℚ, with #Ш ≥ 1 counted by ShaCountR. -/
def T39fullR2 : Prop :=
  ∀ E : WCurve, disc E ≠ 0 →
    ∃ E' : WCurve, Minimal E' ∧ IsoZ E' E ∧
    ∃ b c : Nat → RQ, Entire E' b ∧ AtOne b c ∧
    ∃ Ps : List Pt, Basis E' Ps ∧ (∀ j, j < Ps.length → EqR (c j) zeroR) ∧
    ∃ (t s C : Nat) (Om reg : RQ), 0 < t ∧ 0 < s ∧ TorsionCount E' t ∧ ShaCountR E' s ∧ TamProd E' C ∧
      RealPeriod E' Om ∧ Regulator E' Ps reg ∧
      EqR (c Ps.length) (fun K => mulQ (mulQ (Om K) (reg K)) (divQ (qN (s * C)) (qN (t * t))))

end Open.BSDF

#print axioms Open.BSDF.T39fullOrdR2
#print axioms Open.BSDF.T39fullR2
