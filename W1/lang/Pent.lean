/-
  lang/Pent — T47, cycle 571: **Euler's pentagonal theorem at every degree**: in every commutative ring with t^M = 0,
    Σ_{m ≤ 4M} (−1)^m t^(2·Ta(2M, m) + Tb(2M, m)) = (t; t)_M,
  where for j = m − 2M the exponent 2Ta + Tb = j(j+1) + j(j−1)/2 = (3j² + j)/2, i.e. ∏(1 − tⁿ) = Σ_j (−1)^j t^(j(3j+1)/2).

    pq3, od3, pp_split3     (t; t)_(3T) = (t³; t³)_T · ∏_{k<T} (1 − t·t^(3k))(1 − t²·t^(3k))
    pr_od                   the x = −1 product of PentL with Q = t³, a = t², b = t
    pent
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.PentL
import W1.lang.JacobiP

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R) (t : R)

theorem pq3 (T : Nat) : Frobenius.pw K (K.mul (K.mul t t) t) T = Frobenius.pw K t (3 * T) := by
  rw [Frobenius.pw_mul, Frobenius.pw_mul, pw_sum K t T T (T + T) rfl, pw_sum K t (T + T) T (3 * T) (by lib_nat)]

def od3 : Nat → R
  | 0 => K.one
  | T + 1 => K.mul (od3 T) (K.mul (K.add K.one (K.neg (K.mul t (Frobenius.pw K (K.mul (K.mul t t) t) T))))
      (K.add K.one (K.neg (K.mul (K.mul t t) (Frobenius.pw K (K.mul (K.mul t t) t) T)))))

theorem pp_split3 : ∀ T, pp K t (3 * T) = K.mul (pp K (K.mul (K.mul t t) t) T) (od3 K t T)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | T + 1 => by
    rw [show 3 * (T + 1) = 3 * T + 1 + 1 + 1 by lib_nat]
    show K.mul (K.mul (K.mul (pp K t (3 * T)) (K.add K.one (K.neg (Frobenius.pw K t (3 * T + 1)))))
        (K.add K.one (K.neg (Frobenius.pw K t (3 * T + 1 + 1))))) (K.add K.one (K.neg (Frobenius.pw K t (3 * T + 1 + 1 + 1)))) =
      K.mul (K.mul (pp K (K.mul (K.mul t t) t) T) (K.add K.one (K.neg (Frobenius.pw K (K.mul (K.mul t t) t) (T + 1)))))
        (K.mul (od3 K t T) (K.mul (K.add K.one (K.neg (K.mul t (Frobenius.pw K (K.mul (K.mul t t) t) T))))
          (K.add K.one (K.neg (K.mul (K.mul t t) (Frobenius.pw K (K.mul (K.mul t t) t) T))))))
    rw [pp_split3 T, show Frobenius.pw K (K.mul (K.mul t t) t) (T + 1) = K.mul (Frobenius.pw K (K.mul (K.mul t t) t) T) (K.mul (K.mul t t) t) from rfl,
      show Frobenius.pw K t (3 * T + 1 + 1 + 1) = K.mul (K.mul (K.mul (Frobenius.pw K t (3 * T)) t) t) t from rfl,
      show Frobenius.pw K t (3 * T + 1 + 1) = K.mul (K.mul (Frobenius.pw K t (3 * T)) t) t from rfl,
      show Frobenius.pw K t (3 * T + 1) = K.mul (Frobenius.pw K t (3 * T)) t from rfl, ← pq3]
    generalize Frobenius.pw K (K.mul (K.mul t t) t) T = P
    lib_ring

theorem pr_od : ∀ N, pr K (K.mul t t) t (K.mul (K.mul t t) t) N = K.mul (Frobenius.pw K (K.neg K.one) N) (od3 K t N)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | N + 1 => by
    show K.mul (pr K (K.mul t t) t (K.mul (K.mul t t) t) N) _ = K.mul (K.mul (Frobenius.pw K (K.neg K.one) N) (K.neg K.one)) (K.mul (od3 K t N) _)
    rw [pr_od N]
    generalize Frobenius.pw K (K.mul (K.mul t t) t) N = P
    lib_ring

/-- **Euler's pentagonal theorem mod t^M.** -/
theorem pent (M : Nat) (ht : Frobenius.pw K t M = K.zero) :
    es K (fun m => Frobenius.pw K t (2 * Ta (2 * M) m + Tb (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1) = pp K t M := by
  have ha : Frobenius.pw K (K.mul t t) M = K.zero := by
    rw [pwQ]; exact pw_zero_of_le K t M _ ht (Nat.le_trans (Nat.le_add_left M M) (Nat.le_of_eq (by lib_nat)))
  have hg := pent_gen K (K.mul t t) t (K.mul (K.mul t t) t) rfl M ha ht
  have hc := es_congr K (fun m => K.mul (Frobenius.pw K (K.mul t t) (Ta (2 * M) m)) (Frobenius.pw K t (Tb (2 * M) m)))
    (fun m => Frobenius.pw K t (2 * Ta (2 * M) m + Tb (2 * M) m)) (K.neg K.one) (fun m => by rw [pwQ, pw_sum K t _ _ _ rfl]) (2 * (2 * M) + 1)
  rw [← hc, hg, pr_od, pm_even]
  have hQ : Frobenius.pw K (K.mul (K.mul t t) t) M = K.zero := by
    rw [pq3]; exact pw_zero_of_le K t M _ ht (Nat.le_trans (Nat.le_add_left M (2 * M)) (Nat.le_of_eq (by lib_nat)))
  have s1 := pp_split3 K t (2 * M)
  rw [show pp K (K.mul (K.mul t t) t) (2 * M) = pp K (K.mul (K.mul t t) t) M by
      rw [show 2 * M = M + M by lib_nat, pp_stable K _ M hQ M],
    show pp K t (3 * (2 * M)) = pp K t M by rw [show 3 * (2 * M) = M + 5 * M by lib_nat, pp_stable K t M ht]] at s1
  rw [s1]; lib_ring

end QBinom

#print axioms QBinom.pq3
#print axioms QBinom.pp_split3
#print axioms QBinom.pr_od
#print axioms QBinom.pent
