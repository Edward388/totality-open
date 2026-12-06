/-
  lang/JacobiPrimary — G2 (T43): the cubic Jacobi sum is primary, J ≡ −1 (mod 3).

  Reduce ℤ[ω][C_p] mod 3: φ = castZ componentwise, ℤ[ω] → 𝔽₃[ω] (a ring map), and on the group ring (map_mul). In 𝔽₃[ω][C_p]
  (characteristic 3) the Frobenius gives g³ = Σ_a χ(a)³ ζ^{3a} = Σ_{a≠0} ζ^{3a}, whose ζ¹ coefficient is 1 (3 is a unit mod p);
  in ℤ[ω][C_p], g³ = g² g = J ḡ g = J (pζ⁰ − N), whose ζ¹ coefficient is −J. Hence φ(J)·(−1) = 1:
      jacobi_primary   J = a + bω with a ≡ −1, b ≡ 0 (mod 3)       (as castZ a = −1, castZ b = 0 in 𝔽₃)
  With JacobiNorm: J is the primary prime of ℤ[ω] above p (norm p, J ≡ −1 mod 3).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.JacobiNorm
import W1.lang.Eisen
import W1.lang.IntCast
import W1.lang.HasseDavenport

namespace JacobiPrimary

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar JacobiSum JacobiNorm GroupRing GroupRingFrob
open LibRing (castZ castN)

variable (n : Nat)

def phi (z : Int × Int) : Zp 2 × Zp 2 := (castZ (ring 2) z.1, castZ (ring 2) z.2)

theorem phi_add (x y : Int × Int) : phi ((Cyclo3.cyc3 LibInt.intR).add x y) = (Cyclo3.cyc3 (ring 2)).add (phi x) (phi y) := by
  apply Prod.ext
  · exact IntCast.castZ_add (ring 2) x.1 y.1
  · exact IntCast.castZ_add (ring 2) x.2 y.2

theorem phi_mul (x y : Int × Int) : phi ((Cyclo3.cyc3 LibInt.intR).mul x y) = (Cyclo3.cyc3 (ring 2)).mul (phi x) (phi y) := by
  apply Prod.ext
  · show castZ (ring 2) (x.1 * y.1 + -(x.2 * y.2)) = (ring 2).add ((ring 2).mul (castZ (ring 2) x.1) (castZ (ring 2) y.1)) ((ring 2).neg ((ring 2).mul (castZ (ring 2) x.2) (castZ (ring 2) y.2)))
    rw [IntCast.castZ_add, HasseDavenport.castZ_neg, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul]
  · show castZ (ring 2) (x.1 * y.2 + x.2 * y.1 + -(x.2 * y.2)) = (ring 2).add ((ring 2).add ((ring 2).mul (castZ (ring 2) x.1) (castZ (ring 2) y.2)) ((ring 2).mul (castZ (ring 2) x.2) (castZ (ring 2) y.1))) ((ring 2).neg ((ring 2).mul (castZ (ring 2) x.2) (castZ (ring 2) y.2)))
    rw [IntCast.castZ_add, IntCast.castZ_add, HasseDavenport.castZ_neg, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul]

theorem phi_sum {A : Type} (f : A → Int × Int) : ∀ l : List A, phi (sumK (Cyclo3.cyc3 LibInt.intR) f l) = sumK (Cyclo3.cyc3 (ring 2)) (fun a => phi (f a)) l
  | [] => rfl
  | a :: l => by
    show phi ((Cyclo3.cyc3 LibInt.intR).add (f a) (sumK (Cyclo3.cyc3 LibInt.intR) f l)) = (Cyclo3.cyc3 (ring 2)).add (phi (f a)) (sumK (Cyclo3.cyc3 (ring 2)) (fun a => phi (f a)) l)
    rw [phi_add, phi_sum f l]

theorem phi_neg (x : Int × Int) : phi ((Cyclo3.cyc3 LibInt.intR).neg x) = (Cyclo3.cyc3 (ring 2)).neg (phi x) := by
  apply Prod.ext
  · exact HasseDavenport.castZ_neg (ring 2) x.1
  · exact HasseDavenport.castZ_neg (ring 2) x.2

theorem phi_one : phi (Cyclo3.cyc3 LibInt.intR).one = (Cyclo3.cyc3 (ring 2)).one := by
  apply Prod.ext
  · show castN (ring 2) 1 = (ring 2).one
    exact add_zero' (ring 2) _
  · rfl

def map (u : V (Int × Int) ((6 * n + 5 + 1) + 1)) : V (Zp 2 × Zp 2) ((6 * n + 5 + 1) + 1) := tb (6 * n + 5 + 1) (fun a => phi (gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) u a))

theorem map_mul (u v : V (Int × Int) ((6 * n + 5 + 1) + 1)) : gmul (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1) (map n u) (map n v) = map n (gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) u v) :=
  ext (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1) _ _ (fun c => by
    unfold map
    rw [gt_tb, gt_mul, gt_mul, phi_sum]
    exact sumK_ext (Cyclo3.cyc3 (ring 2)) _ _ (fun a => by rw [gt_tb, gt_tb, phi_mul]) _)

theorem char3 : nsm (Cyclo3.cyc3 (ring 2)) 3 (Cyclo3.cyc3 (ring 2)).one = (Cyclo3.cyc3 (ring 2)).zero := rfl

/-- reindexing by a unit Q of 𝔽_p, with values in 𝔽₃[ω]. -/
theorem coef3 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (Q : Zp (6 * n + 5 + 1)) (hQ : Q ≠ (ring (6 * n + 5 + 1)).zero) (s : Zp (6 * n + 5 + 1) → Zp 2 × Zp 2) (c : Zp (6 * n + 5 + 1)) :
    sumK (Cyclo3.cyc3 (ring 2)) (fun a => (Cyclo3.cyc3 (ring 2)).mul (s a) (delta (Cyclo3.cyc3 (ring 2)) c ((ring (6 * n + 5 + 1)).mul Q a))) (GroupRing.L (6 * n + 5 + 1)) = s ((ring (6 * n + 5 + 1)).mul (iv n Q) c) := by
  have hQQ := iv_mul n hpr Q hQ
  have e := reindex (Cyclo3.cyc3 (ring 2)) _ (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 (ring 2))) (fun a => (ring (6 * n + 5 + 1)).mul Q a) (fun b => (ring (6 * n + 5 + 1)).mul (iv n Q) b)
    (fun x => by rw [show (ring (6 * n + 5 + 1)).mul (iv n Q) ((ring (6 * n + 5 + 1)).mul Q x) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (iv n Q) Q) x by lib_ring, hQQ]; lib_ring)
    (fun y => by rw [show (ring (6 * n + 5 + 1)).mul Q ((ring (6 * n + 5 + 1)).mul (iv n Q) y) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (iv n Q) Q) y by lib_ring, hQQ]; lib_ring)
    (fun b => (Cyclo3.cyc3 (ring 2)).mul (delta (Cyclo3.cyc3 (ring 2)) b c) (s ((ring (6 * n + 5 + 1)).mul (iv n Q) b)))
  have e2 : sumK (Cyclo3.cyc3 (ring 2)) (fun a => (Cyclo3.cyc3 (ring 2)).mul (s a) (delta (Cyclo3.cyc3 (ring 2)) c ((ring (6 * n + 5 + 1)).mul Q a))) (GroupRing.L (6 * n + 5 + 1))
      = sumK (Cyclo3.cyc3 (ring 2)) (fun a => (fun b => (Cyclo3.cyc3 (ring 2)).mul (delta (Cyclo3.cyc3 (ring 2)) b c) (s ((ring (6 * n + 5 + 1)).mul (iv n Q) b))) ((ring (6 * n + 5 + 1)).mul Q a)) (GroupRing.L (6 * n + 5 + 1)) :=
    sumK_ext (Cyclo3.cyc3 (ring 2)) _ _ (fun a => by
      show _ = (Cyclo3.cyc3 (ring 2)).mul (delta (Cyclo3.cyc3 (ring 2)) ((ring (6 * n + 5 + 1)).mul Q a) c) (s ((ring (6 * n + 5 + 1)).mul (iv n Q) ((ring (6 * n + 5 + 1)).mul Q a)))
      rw [show (ring (6 * n + 5 + 1)).mul (iv n Q) ((ring (6 * n + 5 + 1)).mul Q a) = a by rw [show (ring (6 * n + 5 + 1)).mul (iv n Q) ((ring (6 * n + 5 + 1)).mul Q a) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (iv n Q) Q) a by lib_ring, hQQ]; lib_ring,
        delta_symm, (Cyclo3.cyc3 (ring 2)).mul_comm]) _
  rw [e2]
  exact e.trans (pick (Cyclo3.cyc3 (ring 2)) _ (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 (ring 2))) _ c)

theorem cube1 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (a : Zp (6 * n + 5 + 1)) (ha : a ≠ (ring (6 * n + 5 + 1)).zero) : pw (Cyclo3.cyc3 (ring 2)) (phi (chi3 n w a)) 3 = (Cyclo3.cyc3 (ring 2)).one := by
  match exists_i n hpr w hw1 hw3 a ha with
  | ⟨i, hi, ei⟩ =>
    rw [val_of n hpr w hw1 hw3 a ha i hi ei]
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | k + 3, hk => exact absurd hk (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 k) h))

theorem Q3_ne : nsm (ring (6 * n + 5 + 1)) 3 (ring (6 * n + 5 + 1)).one ≠ (ring (6 * n + 5 + 1)).zero := fun e => by
  apply Eisen.three_ne_zero (6 * n + 5) (by rw [show 6 * n + 5 = (6 * n + 3) + 2 by lib_nat]; exact Nat.le_add_left 2 _)
  rw [← e]
  show (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one (ring (6 * n + 5 + 1)).one) = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero (ring (6 * n + 5 + 1)).one) (ring (6 * n + 5 + 1)).one) (ring (6 * n + 5 + 1)).one
  lib_ring

/-- **J ≡ −1 (mod 3)**: φ(J) = −1 in 𝔽₃[ω]. -/
theorem jacobi_primary (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : castZ (ring 2) (J n w).1 = (ring 2).neg (ring 2).one ∧ castZ (ring 2) (J n w).2 = (ring 2).zero := by
  have Q0 := Q3_ne n
  -- Frobenius side
  have hF : gt (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1) (pw (gring (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1)) (map n (G1 n w)) 3) (ring (6 * n + 5 + 1)).one = (Cyclo3.cyc3 (ring 2)).one := by
    have hd := decomp (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1) (map n (G1 n w))
    have e1 := congrArg (fun u => gt (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1) (pw (gring (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1)) u (1 + 1 + 1)) (ring (6 * n + 5 + 1)).one) hd
    refine e1.trans ?_
    show gt (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1) (pw (gring (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1)) (sumK (gring (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1)) _ (GroupRing.L (6 * n + 5 + 1))) (1 + 1 + 1)) (ring (6 * n + 5 + 1)).one = (Cyclo3.cyc3 (ring 2)).one
    rw [frob_sum (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1) 1 (fun d h => Eisen.prime3 d h) char3, gt_sum]
    have e2 : sumK (Cyclo3.cyc3 (ring 2)) (fun a => gt (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1) (pw (gring (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1)) (mono (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1) a (gt (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1) (map n (G1 n w)) a)) (1 + 1 + 1)) (ring (6 * n + 5 + 1)).one) (GroupRing.L (6 * n + 5 + 1))
        = sumK (Cyclo3.cyc3 (ring 2)) (fun a => (Cyclo3.cyc3 (ring 2)).mul (pw (Cyclo3.cyc3 (ring 2)) (phi (chi3 n w a)) 3) (delta (Cyclo3.cyc3 (ring 2)) (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).mul (nsm (ring (6 * n + 5 + 1)) 3 (ring (6 * n + 5 + 1)).one) a))) (GroupRing.L (6 * n + 5 + 1)) :=
      sumK_ext (Cyclo3.cyc3 (ring 2)) _ _ (fun a => by
        rw [mono_pow, gt_mono, nsm_eq_mul]
        unfold map G1; rw [gt_tb, gt_tb]) _
    rw [e2, coef3 n hpr _ Q0 (fun a => pw (Cyclo3.cyc3 (ring 2)) (phi (chi3 n w a)) 3) (ring (6 * n + 5 + 1)).one]
    apply cube1 n hpr w hw1 hw3
    intro e0
    have := congrArg ((ring (6 * n + 5 + 1)).mul (nsm (ring (6 * n + 5 + 1)) 3 (ring (6 * n + 5 + 1)).one)) e0
    rw [← (ring (6 * n + 5 + 1)).mul_assoc, (ring (6 * n + 5 + 1)).mul_comm (nsm (ring (6 * n + 5 + 1)) 3 (ring (6 * n + 5 + 1)).one), iv_mul n hpr _ Q0, (ring (6 * n + 5 + 1)).one_mul, mul_zero] at this
    exact one_ne_zero'' n this
  -- integral side
  have hI : pw (gring (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1)) (map n (G1 n w)) 3 = map n (gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n w)) (Xv n)) := by
    show gmul (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1) (gmul (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1) (gmul (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1) (gone (Cyclo3.cyc3 (ring 2)) (6 * n + 5 + 1)) (map n (G1 n w))) (map n (G1 n w))) (map n (G1 n w)) = _
    rw [gm_one, map_mul, map_mul, sq1 n hpr w hw1 hw3]
    rw [show gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n w)) (G1 n ((ring (6 * n + 5 + 1)).mul w w))) (G1 n w)
        = gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n w)) (gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (G1 n w) (G1 n ((ring (6 * n + 5 + 1)).mul w w))) by
          rw [gm_assoc, gm_comm (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (G1 n ((ring (6 * n + 5 + 1)).mul w w))], gg n hpr w hw1 hw3]
  rw [hI] at hF
  unfold map at hF
  rw [gt_tb, mono0_mulg] at hF
  have hX1 : gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (Xv n) (ring (6 * n + 5 + 1)).one = (Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one := by
    unfold Xv gadd gneg Nv
    rw [gt_tb, gt_mono, gt_tb, gt_tb]
    unfold delta; rw [ite_neg' _ _ (one_ne_zero'' n)]
    lib_ring
  rw [hX1, phi_mul] at hF
  have hJ : phi (J n w) = (Cyclo3.cyc3 (ring 2)).neg (Cyclo3.cyc3 (ring 2)).one := by
    calc phi (J n w) = (Cyclo3.cyc3 (ring 2)).mul ((Cyclo3.cyc3 (ring 2)).mul (phi (J n w)) (phi ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one))) ((Cyclo3.cyc3 (ring 2)).neg (Cyclo3.cyc3 (ring 2)).one) := by
          rw [phi_neg, phi_one]; lib_ring
      _ = (Cyclo3.cyc3 (ring 2)).neg (Cyclo3.cyc3 (ring 2)).one := by rw [hF]; lib_ring
  exact ⟨congrArg Prod.fst hJ, congrArg Prod.snd hJ⟩

end JacobiPrimary

#print axioms JacobiPrimary.phi_add
#print axioms JacobiPrimary.phi_mul
#print axioms JacobiPrimary.phi_sum
#print axioms JacobiPrimary.phi_neg
#print axioms JacobiPrimary.phi_one
#print axioms JacobiPrimary.map_mul
#print axioms JacobiPrimary.char3
#print axioms JacobiPrimary.coef3
#print axioms JacobiPrimary.cube1
#print axioms JacobiPrimary.Q3_ne
#print axioms JacobiPrimary.jacobi_primary
