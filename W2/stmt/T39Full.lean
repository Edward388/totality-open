/-
  stmt/T39Full.lean — the full Birch and Swinnerton-Dyer conjecture (T39full) as a fixed open statement, for every
  elliptic curve over ℚ (given by a global minimal integral Weierstrass equation, which every E/ℚ has).
  The congruent-number form of T39 (Tunnell's criterion and its converse) is stmt/T39.lean and stays as it is.

  L(E, s) = Σ a_n n^{-s} (stmt/bsdf/Curve), absolutely convergent for Re s > 3/2. Its continuation and its behaviour
  at s = 1 are read through Taylor coefficients:
    at s = 2      b_k = (1/k!) Σ_{n ≥ 1} a_n (−log n)^k / n²   (the k-th derivative of the series at 2, over k!)
    entire        Σ_k |b_k| R^k < ∞ for every R > 0: the Taylor series at 2 has infinite radius, i.e. L(E, s)
                  continues to an entire function (it is then this series)
    at s = 1      c_j = Σ_{k ≥ j} C(k, j) (−1)^{k−j} b_k, the Taylor coefficients of the continuation at s = 1
  ord_{s=1} L(E, s) = r means c_0 = … = c_{r−1} = 0 ≠ c_r, and c_r = L^{(r)}(E, 1)/r!.

  The statement:
    T39full   for every E: L(E, s) is entire; E(ℚ) has a basis modulo torsion of some length r (rank E(ℚ) = r);
              c_j = 0 for j < r; Ш(E/ℚ) is finite; and
                  c_r = Ω_E · Reg(E) · #Ш(E/ℚ) · Π_p c_p / #E(ℚ)_tors²
              (Ω_E = ∫_{E(ℝ)} |ω|, Reg the regulator of the basis, c_p the Tamagawa numbers; stmt/bsdf/Points,
              stmt/bsdf/Local, stmt/bsdf/Sha).
    T39fullOrd  the rank part: L(E, s) entire and ord_{s=1} L(E, s) = rank E(ℚ) (c_r ≠ 0).
  Definitions only; both are left open. Lean 4 core plus stmt/bsdf/{RealQ, Curve, Points, Local, Sha}.
  Area: Birch–Swinnerton-Dyer
  Main text: https://yoonsulee.org/v1se80.html (Section 80)
-/
import W2.stmt.bsdf.Local
import W2.stmt.bsdf.Sha

namespace Open.BSDF
open LibRat Open.RQ

/-- The term a_n (−log n)^k / (n² k!) of b_k (index i = n − 1). -/
def taylor2Term (E : WCurve) (k i : Nat) : RQ := fun K =>
  divQ (mulQ (qI (an E (i + 1))) (powQ (negQ (logR (i + 1) K)) k)) (qN ((i + 1) * (i + 1) * fact k))

/-- b is the sequence of Taylor coefficients of L(E, s) at s = 2, and the Taylor series has infinite radius. -/
def Entire (E : WCurve) (b : Nat → RQ) : Prop :=
  (∀ k, SeriesTo (taylor2Term E k) (b k)) ∧
  ∀ R : Q, PosQ R → ∃ B : Q, ∀ K, LeR (partialR (fun k => scR (powQ R k) (absR (b k))) K) (cR B)

/-- The term C(k, j) (−1)^{k−j} b_k of c_j (zero for k < j). -/
def shift1Term (b : Nat → RQ) (j k : Nat) : RQ :=
  if j ≤ k then scR (if (k - j) % 2 = 0 then qN (choose k j) else negQ (qN (choose k j))) (b k) else zeroR

/-- c is the sequence of Taylor coefficients at s = 1 of the series with coefficients b at s = 2. -/
def AtOne (b c : Nat → RQ) : Prop := ∀ j, SeriesTo (shift1Term b j) (c j)

/-- T39fullOrd: L(E, s) is entire and ord_{s=1} L(E, s) = rank E(ℚ), for every elliptic curve E over ℚ. -/
def T39fullOrd : Prop :=
  ∀ E : WCurve, disc E ≠ 0 → Minimal E →
    ∃ b c : Nat → RQ, Entire E b ∧ AtOne b c ∧
    ∃ Ps : List Pt, Basis E Ps ∧ (∀ j, j < Ps.length → EqR (c j) zeroR) ∧ NeZeroR (c Ps.length)

/-- T39full: the Birch and Swinnerton-Dyer conjecture with the leading-coefficient formula, for every
    elliptic curve E over ℚ:
      L(E, s) is entire, ord_{s=1} L(E, s) = r = rank E(ℚ), Ш(E/ℚ) is finite, and
      L^{(r)}(E, 1)/r! = Ω_E · Reg(E) · #Ш(E/ℚ) · Π_p c_p / #E(ℚ)_tors². -/
def T39full : Prop :=
  ∀ E : WCurve, disc E ≠ 0 → Minimal E →
    ∃ b c : Nat → RQ, Entire E b ∧ AtOne b c ∧
    ∃ Ps : List Pt, Basis E Ps ∧ (∀ j, j < Ps.length → EqR (c j) zeroR) ∧
    ∃ (t s C : Nat) (Om reg : RQ), 0 < t ∧ TorsionCount E t ∧ ShaCount E s ∧ TamProd E C ∧
      RealPeriod E Om ∧ Regulator E Ps reg ∧
      EqR (c Ps.length) (fun K => mulQ (mulQ (Om K) (reg K)) (divQ (qN (s * C)) (qN (t * t))))

end Open.BSDF

#print axioms Open.BSDF.detQ
#print axioms Open.BSDF.hn
#print axioms Open.BSDF.pairN
#print axioms Open.BSDF.pmod
#print axioms Open.BSDF.NF
#print axioms Open.BSDF.PropK
#print axioms Open.BSDF.AddRelK
#print axioms Open.BSDF.MapsTo
#print axioms Open.BSDF.IsTorsor
#print axioms Open.BSDF.IsoT
#print axioms Open.BSDF.LocTriv
#print axioms Open.BSDF.Entire
#print axioms Open.BSDF.Basis
#print axioms Open.BSDF.ShaCount
#print axioms Open.BSDF.TamProd
#print axioms Open.BSDF.RealPeriod
#print axioms Open.BSDF.Regulator
#print axioms Open.BSDF.T39fullOrd
#print axioms Open.BSDF.T39full
