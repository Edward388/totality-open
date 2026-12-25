/-
  stmt/T39FullR.lean — the full Birch and Swinnerton-Dyer conjecture (T39fullR, and its rank part T39fullOrdR) as
  fixed open statements for every elliptic curve over ℚ; replaces stmt/T39Full.lean (T39full, T39fullOrd).
  Why it replaces it:
    (1) T39full and T39fullOrd assumed "Minimal E" (stmt/bsdf/Curve). No curve is proved minimal in the chain, so
        both could hold vacuously. Here the hypothesis is only that E is an integral Weierstrass equation with
        Δ ≠ 0, and the minimal model is part of the conclusion: there is E′ with Minimal E′ and an integral change
        of variables (u, r, s, t), u ≠ 0, from E′ to E (IsoZ), and the statement is made for E′.
    (2) In T39full, if no torsor datum satisfied IsTorsor (stmt/bsdf/Sha), ShaCount forced #Ш = 0. Ш always
        contains the trivial class, so T39fullR asks for #Ш = s with s ≥ 1.
  The L-series, its continuation and the Taylor coefficients at s = 1 are those of stmt/T39Full (Entire, AtOne).
    T39fullR     for every E: a minimal model E′ of E exists, L(E′, s) is entire, E′(ℚ) has a basis modulo torsion of
                 length r, c_j = 0 for j < r, Ш(E′/ℚ) is finite with s ≥ 1 elements, and
                     c_r = Ω · Reg · #Ш · Π_p c_p / #E′(ℚ)_tors².
    T39fullOrdR  the rank part: a minimal model E′ exists, L(E′, s) is entire and ord_{s=1} L(E′, s) = rank E′(ℚ).
  Definitions only; both are left open. Lean 4 core plus stmt/T39Full (stmt/bsdf/).
  Area: Birch–Swinnerton-Dyer
  Main text: https://yoonsulee.org/v1se80.html (Section 80)
-/
import W2.stmt.T39Full

namespace Open.BSDF
open LibRat Open.RQ

/-- E′ is carried to E by the integral change of variables x = u²x′ + r, y = u³y′ + su²x′ + t (u ≠ 0). -/
def IsoZ (E' E : WCurve) : Prop :=
  ∃ u r s t : Int, u ≠ 0 ∧
    u * E'.a1 = E.a1 + 2 * s ∧
    u * u * E'.a2 = E.a2 - s * E.a1 + 3 * r - s * s ∧
    u * u * u * E'.a3 = E.a3 + r * E.a1 + 2 * t ∧
    u * u * u * u * E'.a4 = E.a4 - s * E.a3 + 2 * r * E.a2 - (t + r * s) * E.a1 + 3 * r * r - 2 * s * t ∧
    u * u * u * u * u * u * E'.a6 =
      E.a6 + r * E.a4 + r * r * E.a2 + r * r * r - t * E.a3 - t * t - r * t * E.a1

/-- T39fullOrdR: every elliptic curve over ℚ has a minimal model E′, L(E′, s) is entire and
    ord_{s=1} L(E′, s) = rank E′(ℚ). -/
def T39fullOrdR : Prop :=
  ∀ E : WCurve, disc E ≠ 0 →
    ∃ E' : WCurve, Minimal E' ∧ IsoZ E' E ∧
    ∃ b c : Nat → RQ, Entire E' b ∧ AtOne b c ∧
    ∃ Ps : List Pt, Basis E' Ps ∧ (∀ j, j < Ps.length → EqR (c j) zeroR) ∧ NeZeroR (c Ps.length)

/-- T39fullR: the Birch and Swinnerton-Dyer conjecture with the leading-coefficient formula, for a minimal model E′
    of every elliptic curve E over ℚ, with #Ш ≥ 1. -/
def T39fullR : Prop :=
  ∀ E : WCurve, disc E ≠ 0 →
    ∃ E' : WCurve, Minimal E' ∧ IsoZ E' E ∧
    ∃ b c : Nat → RQ, Entire E' b ∧ AtOne b c ∧
    ∃ Ps : List Pt, Basis E' Ps ∧ (∀ j, j < Ps.length → EqR (c j) zeroR) ∧
    ∃ (t s C : Nat) (Om reg : RQ), 0 < t ∧ 0 < s ∧ TorsionCount E' t ∧ ShaCount E' s ∧ TamProd E' C ∧
      RealPeriod E' Om ∧ Regulator E' Ps reg ∧
      EqR (c Ps.length) (fun K => mulQ (mulQ (Om K) (reg K)) (divQ (qN (s * C)) (qN (t * t))))

end Open.BSDF

#print axioms Open.BSDF.IsoZ
#print axioms Open.BSDF.T39fullOrdR
#print axioms Open.BSDF.T39fullR
