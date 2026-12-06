/-
  lang/Fp2 — T43, cycle 68: 𝔽_{p²} = 𝔽_p[i] for p ≡ 3 (mod 4) — the element list, its count, inverses.

  p = J + 2 with −1 a non-residue ((−1)^m = −1, p = 2m + 1), F = quad K (−1).
    pairs, comp_pairs    the p² pairs (a, b), each once (Complete over ℤ)
    card_pairs           Σ 1 = p²
    nozd2                no zero divisors (QuadFrob.quad_inv)
    iv2, iv2_mul, iv2_zero, iv2_hom    x⁻¹ = x̄ · N(x)⁻¹
  Part of the FF instance for 𝔽_{p²} (next: Euler's criterion through the norm).

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.QuadFrob
import W1.lang.FinField

namespace Fp2

open FTAChain ZMod YMChain FiniteRecChain Quad QuadFrob

variable (J : Nat)

abbrev Z := LibInt.intR

def row (a : Zp (J + 1)) : List (Zp (J + 1) × Zp (J + 1)) := (CMInert.allZ (J + 1) (J + 1 + 1)).map (fun b => (a, b))

def pairsL : List (Zp (J + 1)) → List (Zp (J + 1) × Zp (J + 1))
  | [] => []
  | a :: l => row J a ++ pairsL l

def pairs : List (Zp (J + 1) × Zp (J + 1)) := pairsL J (CMInert.allZ (J + 1) (J + 1 + 1))

theorem sumK_map {A B : Type} (f : B → Int) (g : A → B) : ∀ l : List A, sumK Z f (l.map g) = sumK Z (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by show f (g a) + sumK Z f (l.map g) = _; rw [sumK_map f g l]; rfl

theorem sum_pairsL (F : Zp (J + 1) × Zp (J + 1) → Int) : ∀ l : List (Zp (J + 1)),
    sumK Z F (pairsL J l) = sumK Z (fun a => sumK Z (fun b => F (a, b)) (CMInert.allZ (J + 1) (J + 1 + 1))) l
  | [] => rfl
  | a :: l => by
    show sumK Z F (row J a ++ pairsL J l) = _
    rw [CMInert.sumK_app', sum_pairsL F l, row, sumK_map]
    rfl

theorem delta_pair (y z : Zp (J + 1) × Zp (J + 1)) : delta Z y z = delta Z y.1 z.1 * delta Z y.2 z.2 := by
  unfold delta
  by_cases h1 : y.1 = z.1
  · by_cases h2 : y.2 = z.2
    · rw [ite_pos' _ _ (Prod.ext h1 h2), ite_pos' _ _ h1, ite_pos' _ _ h2]; rfl
    · rw [ite_neg' _ _ (fun e => h2 (congrArg Prod.snd e)), ite_pos' _ _ h1, ite_neg' _ _ h2]; rfl
  · rw [ite_neg' _ _ (fun e => h1 (congrArg Prod.fst e)), ite_neg' _ _ h1]; exact (DetChain.zero_mul' Z _).symm

theorem comp_pairs : Complete Z (pairs J) := fun z => by
  show sumK Z (fun y => delta Z y z) (pairsL J _) = 1
  rw [sum_pairsL]
  have pt : ∀ a, sumK Z (fun b => delta Z (a, b) z) (CMInert.allZ (J + 1) (J + 1 + 1)) = delta Z a z.1 := fun a => by
    rw [sumK_ext Z _ (fun b => Z.mul (delta Z a z.1) (delta Z b z.2)) (fun b => delta_pair J (a, b) z), ← mul_sumK,
      show sumK Z (fun b => delta Z b z.2) (CMInert.allZ (J + 1) (J + 1 + 1)) = 1 from CMInert.complete_allZ (J + 1) Z z.2]
    show delta Z a z.1 * 1 = _; lib_int
  rw [sumK_ext Z _ _ pt]
  exact CMInert.complete_allZ (J + 1) Z z.1

theorem sum_one_n : ∀ n, sumK Z (fun _ => (1 : Int)) (CMInert.allZ (J + 1) n) = Int.ofNat n
  | 0 => rfl
  | n + 1 => by
    show sumK Z _ (CMInert.allZ (J + 1) n ++ [mk _ n]) = _
    rw [CMInert.sumK_app', sum_one_n n]
    rfl

theorem card_pairs : sumK Z (fun _ => (1 : Int)) (pairs J) = Int.ofNat (J + 1 + 1) * Int.ofNat (J + 1 + 1) := by
  show sumK Z _ (pairsL J _) = _
  rw [sum_pairsL]
  have h1 := sum_one_n J (J + 1 + 1)
  rw [sumK_ext Z _ (fun _ => Int.ofNat (J + 1 + 1)) (fun _ => h1)]
  rw [show sumK Z (fun _ => Int.ofNat (J + 1 + 1)) (CMInert.allZ (J + 1) (J + 1 + 1))
      = Z.mul (Int.ofNat (J + 1 + 1)) (sumK Z (fun _ => (1 : Int)) (CMInert.allZ (J + 1) (J + 1 + 1))) by
        rw [mul_sumK]; exact sumK_ext Z _ _ (fun _ => by show _ = Int.ofNat (J + 1 + 1) * 1; lib_int) _, h1]
  rfl

variable (m : Nat)

abbrev F2 : DetChain.CRing (Zp (J + 1) × Zp (J + 1)) := quad (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one)

def iv2 (x : Zp (J + 1) × Zp (J + 1)) : Zp (J + 1) × Zp (J + 1) :=
  (F2 J).mul (qconj (ring (J + 1)) x) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) x) J, (ring (J + 1)).zero)

theorem embed_mul (a b : Zp (J + 1)) : (F2 J).mul (a, (ring (J + 1)).zero) (b, (ring (J + 1)).zero) = ((ring (J + 1)).mul a b, (ring (J + 1)).zero) := by
  apply Prod.ext
  · show (ring (J + 1)).add ((ring (J + 1)).mul a b) ((ring (J + 1)).mul ((ring (J + 1)).neg (ring (J + 1)).one) ((ring (J + 1)).mul (ring (J + 1)).zero (ring (J + 1)).zero)) = (ring (J + 1)).mul a b
    lib_ring
  · show (ring (J + 1)).add ((ring (J + 1)).mul a (ring (J + 1)).zero) ((ring (J + 1)).mul (ring (J + 1)).zero b) = (ring (J + 1)).zero
    lib_ring

theorem iv2_zero : iv2 J (F2 J).zero = (F2 J).zero := by
  apply Prod.ext
  · show (ring (J + 1)).add ((ring (J + 1)).mul (ring (J + 1)).zero (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) ((ring (J + 1)).zero, (ring (J + 1)).zero)) J))
      ((ring (J + 1)).mul ((ring (J + 1)).neg (ring (J + 1)).one) ((ring (J + 1)).mul ((ring (J + 1)).neg (ring (J + 1)).zero) (ring (J + 1)).zero)) = (ring (J + 1)).zero
    lib_ring
  · show (ring (J + 1)).add ((ring (J + 1)).mul (ring (J + 1)).zero (ring (J + 1)).zero) ((ring (J + 1)).mul ((ring (J + 1)).neg (ring (J + 1)).zero) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) ((ring (J + 1)).zero, (ring (J + 1)).zero)) J)) = (ring (J + 1)).zero
    lib_ring

theorem iv2_mul (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 = 2 * m) (h1 : 1 ≤ J)
    (hn : Frobenius.pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) m = (ring (J + 1)).neg (ring (J + 1)).one) (x : Zp (J + 1) × Zp (J + 1)) (hx : x ≠ (F2 J).zero) :
    (F2 J).mul (iv2 J x) x = (F2 J).one := by
  rw [(F2 J).mul_comm]
  exact quad_inv J ((ring (J + 1)).neg (ring (J + 1)).one) hpr m hJ h1 hn x hx

theorem iv2_hom (x y : Zp (J + 1) × Zp (J + 1)) : iv2 J ((F2 J).mul x y) = (F2 J).mul (iv2 J x) (iv2 J y) := by
  unfold iv2
  rw [Quad.conj_mul, Quad.norm_mul, Frobenius.pw_mul, ← embed_mul]
  show qmul (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) (qmul (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) (qconj (ring (J + 1)) x) (qconj (ring (J + 1)) y))
      (qmul (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) x) J, (ring (J + 1)).zero) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) y) J, (ring (J + 1)).zero))
    = qmul (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) (qmul (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) (qconj (ring (J + 1)) x) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) x) J, (ring (J + 1)).zero))
      (qmul (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) (qconj (ring (J + 1)) y) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) y) J, (ring (J + 1)).zero))
  rw [qmul_assoc, ← qmul_assoc (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) (qconj (ring (J + 1)) y), qmul_comm (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) (qconj (ring (J + 1)) y),
    qmul_assoc, ← qmul_assoc]

theorem nozd2 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 = 2 * m) (h1 : 1 ≤ J)
    (hn : Frobenius.pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) m = (ring (J + 1)).neg (ring (J + 1)).one) : DetChain.NoZD (F2 J) := fun x y e => by
  by_cases hx : x = (F2 J).zero
  · exact Or.inl hx
  · right
    have hi := iv2_mul J m hpr hJ h1 hn x hx
    calc y = (F2 J).mul (F2 J).one y := ((F2 J).one_mul y).symm
      _ = (F2 J).mul (F2 J).one y := rfl
      _ = (F2 J).mul ((F2 J).mul (iv2 J x) x) y := by rw [hi]
      _ = (F2 J).mul (iv2 J x) ((F2 J).mul x y) := (F2 J).mul_assoc _ _ _
      _ = (F2 J).zero := by rw [e]; exact DetChain.mul_zero (F2 J) _

end Fp2

#print axioms Fp2.sumK_map
#print axioms Fp2.sum_pairsL
#print axioms Fp2.delta_pair
#print axioms Fp2.comp_pairs
#print axioms Fp2.sum_one_n
#print axioms Fp2.card_pairs
#print axioms Fp2.embed_mul
#print axioms Fp2.iv2_zero
#print axioms Fp2.iv2_mul
#print axioms Fp2.iv2_hom
#print axioms Fp2.nozd2
