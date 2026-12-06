/-
  lang/OpenLang — open statements of the Langlands part, fixed on concrete definitions of the chain (for the open annex).
    L11a.cntP     #{(x, y) ∈ 𝔽_p² : y² + y = x³ − x²}  (affine points of 11a3 mod p, counted on 0 ≤ x, y < p)
    L11a.ap       a_p = p − cntP p  (p ≠ 11),  a_11 = 1   (= p + 1 − #E(𝔽_p) with the point at infinity)
    L11a.ppow     (b(p^k), b(p^(k+1))) from b(p^(k+2)) = a_p b(p^(k+1)) − w(p) b(p^k), w(p) = p (p ≠ 11), w(11) = 0
    L11a.coef     the L-series coefficients b(n) of 11a: b(1) = 1, b(p^k m) = b(p^k) b(m) (p the least prime factor of n,
                  p ∤ m); structural recursion with fuel n
    coef_small    b(1), …, b(12) = 1, −2, −1, 2, 1, 2, −2, 0, −2, −2, 1, −2 (evaluation)
    G4b2          **the L-series of 11a is the q-expansion of η(z)²η(11z)²**: for every n ≥ 1, [qⁿ] η(z)²η(11z)² = b(n),
                  with [qⁿ] η(z)²η(11z)² = lang/Iso11T2z.a n (truncated power-series product of the chain)
  Lean 4 core only; definitions and one evaluation by rfl, no axioms.
-/
import W1.lang.Iso11T2z

namespace OpenLang

namespace L11a

/-- the number of y < p with y² + y + x² ≡ x³ (mod p). -/
def cntY (p x : Nat) : Nat :=
  ((List.range p).filter (fun y => (y * y + y + x * x) % p == (x * x * x) % p)).length

/-- #{(x, y) ∈ 𝔽_p² : y² + y = x³ − x²}. -/
def cntP (p : Nat) : Nat := ((List.range p).map (cntY p)).foldl (· + ·) 0

/-- a_p of 11a (p + 1 − #E(𝔽_p); split multiplicative reduction at 11). -/
def ap (p : Nat) : Int := if p == 11 then 1 else (p : Int) - (cntP p : Int)

/-- the weight in the Euler factor 1 − a_p p^(−s) + w(p) p^(1−2s). -/
def w (p : Nat) : Int := if p == 11 then 0 else (p : Int)

/-- (b(p^k), b(p^(k+1))). -/
def ppow (p : Nat) : Nat → Int × Int
  | 0 => (1, ap p)
  | k + 1 => ((ppow p k).2, ap p * (ppow p k).2 - w p * (ppow p k).1)

/-- the least divisor ≥ d of n (fuel f). -/
def lpfF : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | f + 1, d, n => if n % d == 0 then d else lpfF f (d + 1) n

/-- the least prime factor of n ≥ 2. -/
def lpf (n : Nat) : Nat := lpfF n 2 n

/-- (k, m) with n = p^k m, p ∤ m (fuel f). -/
def valF : Nat → Nat → Nat → Nat × Nat
  | 0, _, n => (0, n)
  | f + 1, p, n => if n % p == 0 && 0 < n then ((valF f p (n / p)).1 + 1, (valF f p (n / p)).2) else (0, n)

/-- b(n) with fuel f. -/
def coefF : Nat → Nat → Int
  | 0, _ => 1
  | f + 1, n => if n ≤ 1 then 1 else (ppow (lpf n) (valF n (lpf n) n).1).1 * coefF f (valF n (lpf n) n).2

/-- **the L-series coefficients of 11a.** -/
def coef (n : Nat) : Int := coefF n n

theorem coef_small : (List.range 12).map (fun n => coef (n + 1)) = [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2] := rfl

end L11a

/-- G4b2: for every n ≥ 1 the n-th coefficient of η(z)²η(11z)² equals the n-th L-series coefficient of 11a. -/
def G4b2 : Prop := ∀ n : Nat, Iso11T2z.a (n + 1) = L11a.coef (n + 1)

end OpenLang

#print axioms OpenLang.L11a.cntY
#print axioms OpenLang.L11a.cntP
#print axioms OpenLang.L11a.ap
#print axioms OpenLang.L11a.w
#print axioms OpenLang.L11a.ppow
#print axioms OpenLang.L11a.lpfF
#print axioms OpenLang.L11a.lpf
#print axioms OpenLang.L11a.valF
#print axioms OpenLang.L11a.coefF
#print axioms OpenLang.L11a.coef
#print axioms OpenLang.L11a.coef_small
#print axioms OpenLang.G4b2
